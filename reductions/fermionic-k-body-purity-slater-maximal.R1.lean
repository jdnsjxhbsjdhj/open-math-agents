import OMAStatements.S_fermionic_k_body_purity_slater_maximal
import Mathlib

/-! Physical contraction and large-complement inequality following Wren Aquila, hexagon:2612.05730v1, Sections 8–9. All cuts through 9, total size at most 28 outside the modular small-cut hypothesis, and the large-complement regime are discharged. The exact certificates for cuts 10–12 have been separately checked, but their data exceed the parent reduction's 512 KiB cap; H1 isolates that arithmetic lemma for modular proof. Higher moderate cuts retain the actual physical constraint, split into balanced and strictly unbalanced cases. The universal linear certificate conjecture for all cuts is not assumed: the abstract relaxation has an exact obstruction at k=14,a=15, not a counterexample to the physical purity conjecture. Credit: @mrjohnson27. -/


/-! Development module FermionComplement. -/
section

open BigOperators Matrix
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace FermionComplement

private noncomputable def rowPur {I J : Type*} [Fintype I] [Fintype J] (M : I → J → ℂ) : ℝ :=
  ∑ i, ∑ j, ‖∑ l, M i l * star (M j l)‖ ^ 2
private noncomputable def colPur {I J : Type*} [Fintype I] [Fintype J] (M : I → J → ℂ) : ℝ :=
  ∑ l, ∑ m, ‖∑ i, M i l * star (M i m)‖ ^ 2

lemma normSq_complex (z : ℂ) : ((‖z‖^2:ℝ):ℂ)=z*star z := by
  push_cast
  exact (Complex.mul_conj' z).symm

/- The two Gram matrices of a rectangular amplitude array have the same purity. -/
theorem gram_purity_symm {I J : Type*} [Fintype I] [Fintype J] (M : I → J → ℂ) :
    rowPur M=colPur M := by
  apply Complex.ofReal_injective
  unfold rowPur colPur
  simp only [Complex.ofReal_sum,normSq_complex,star_sum,star_mul,star_star]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  calc
    _ = ∑ i : I, ∑ l : J, ∑ j : I, ∑ m : J,
      (M i l * star (M j l))*(M j m * star (M i m)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ l : J, ∑ i : I, ∑ j : I, ∑ m : J,
      (M i l * star (M j l))*(M j m * star (M i m)) := by rw [Finset.sum_comm]
    _ = ∑ l : J, ∑ i : I, ∑ m : J, ∑ j : I,
      (M i l * star (M j l))*(M j m * star (M i m)) := by
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
    _ = ∑ l : J, ∑ m : J, ∑ i : I, ∑ j : I,
      (M i l * star (M j l))*(M j m * star (M i m)) := by
      apply Finset.sum_congr rfl; intro l _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring

private def cutFlip (k R : ℕ) : Fin (k+R) ≃ Fin (R+k) :=
  (finSumFinEquiv (m:=k) (n:=R)).symm.trans
    ((Equiv.sumComm (Fin k) (Fin R)).trans (finSumFinEquiv (m:=R) (n:=k)))

lemma flip_left (k R : ℕ) (i : Fin k) :
    cutFlip k R (Fin.castAdd R i)=Fin.natAdd R i := by
  simp [cutFlip]
lemma flip_right (k R : ℕ) (i : Fin R) :
    cutFlip k R (Fin.natAdd k i)=Fin.castAdd k i := by
  simp [cutFlip]

private def cutSwap {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ) :
    (Fin (R+k) → Fin d) → ℂ := fun f=>Ψ (f ∘ cutFlip k R)

lemma cutSwap_append {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ)
    (I : Fin k → Fin d) (J : Fin R → Fin d) :
    cutSwap Ψ (Fin.append J I)=Ψ (Fin.append I J) := by
  unfold cutSwap
  congr 1
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp [Function.comp_apply,flip_left,Fin.append_left,Fin.append_right]
  · simp [Function.comp_apply,flip_right,Fin.append_left,Fin.append_right]

lemma cutSwap_antisym {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ)
    (h : Antisymmetric Ψ) : Antisymmetric (cutSwap Ψ) := by
  intro σ f
  unfold cutSwap
  let e := cutFlip k R
  let τ := (e.trans σ).trans e.symm
  have he : (f ∘ σ) ∘ e = (f ∘ e) ∘ τ := by
    funext i
    simp [τ,Function.comp_apply]
  rw [he,h τ (f ∘ e)]
  have hs : Equiv.Perm.sign τ=Equiv.Perm.sign σ := by
    exact Equiv.Perm.sign_trans_trans_symm σ e
  rw [hs]

private def functionPullback {k R d : ℕ} : (Fin (R+k) → Fin d) ≃ (Fin (k+R) → Fin d) where
  toFun f := f ∘ cutFlip k R
  invFun f := f ∘ (cutFlip k R).symm
  left_inv f := by funext i; simp [Function.comp_apply]
  right_inv f := by funext i; simp [Function.comp_apply]

lemma cutSwap_norm {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ) :
    ∑ f, ‖cutSwap Ψ f‖^2=∑ f, ‖Ψ f‖^2 :=
  Equiv.sum_comp functionPullback (fun f=>‖Ψ f‖^2)

theorem purity_complement {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ) :
    purity Ψ=purity (cutSwap Ψ) := by
  let M := fun (I : Fin k → Fin d) (J : Fin R → Fin d)=>Ψ (Fin.append I J)
  change rowPur M=_
  rw [gram_purity_symm]
  unfold colPur purity rdm
  simp [M,cutSwap_append]

end FermionComplement
end


/-! Development module FermionPauliCore. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace FermionPauli

lemma normSq_complex_core (z : ℂ) : ((‖z‖^2:ℝ):ℂ)=z*star z := by
  push_cast
  exact (Complex.mul_conj' z).symm


private abbrev Twin (N d : ℕ) := (Fin N  →  Fin d) × (Fin N  →  Fin d)

private def cross {N d : ℕ} (i j : Fin N) (p : Twin N d) : Twin N d :=
  (fun a => if a=i then p.2 j else p.1 a,
   fun a => if a=j then p.1 i else p.2 a)

lemma cross_twice {N d : ℕ} (i j : Fin N) (p : Twin N d) :
    cross i j (cross i j p)=p := by
  apply Prod.ext
  · funext a; by_cases h:a=i <;> simp [cross,h]
  · funext a; by_cases h:a=j <;> simp [cross,h]

private def crossEquiv {N d : ℕ} (i j : Fin N) : Twin N d ≃ Twin N d where
  toFun := cross i j
  invFun := cross i j
  left_inv := cross_twice i j
  right_inv := cross_twice i j

private def leftSwap {N d : ℕ} (i l : Fin N) (p : Twin N d) : Twin N d :=
  (p.1 ∘ Equiv.swap i l,p.2)

lemma leftSwap_twice {N d : ℕ} (i l : Fin N) (p : Twin N d) :
    leftSwap i l (leftSwap i l p)=p := by
  apply Prod.ext
  · funext a; simp [leftSwap,Function.comp_apply]
  · rfl

private def leftSwapEquiv {N d : ℕ} (i l : Fin N) : Twin N d ≃ Twin N d where
  toFun := leftSwap i l
  invFun := leftSwap i l
  left_inv := leftSwap_twice i l
  right_inv := leftSwap_twice i l

/- A product of two different cross-copy swaps equals the second cross-swap
    followed by the exchange of two slots in the first copy. -/
lemma double_cross {N d : ℕ} {i l : Fin N} (h : i ≠ l)
    (j : Fin N) (p : Twin N d) :
    cross l j (cross i j p)=leftSwap i l (cross l j p) := by
  apply Prod.ext
  · funext a
    by_cases ha:a=i
    · subst a; simp [cross,leftSwap,Function.comp_apply,h]
    by_cases hb:a=l
    · subst a; simp [cross,leftSwap,Function.comp_apply,h,h.symm]
    · simp [cross,leftSwap,Function.comp_apply,ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]
  · funext a; by_cases ha:a=j <;> simp [cross,leftSwap,ha,h,h.symm]

lemma cross_leftSwap {N d : ℕ} {i l : Fin N} (h : i ≠ l)
    (j : Fin N) (p : Twin N d) :
    cross i j (leftSwap i l p)=leftSwap i l (cross l j p) := by
  apply Prod.ext
  · funext a
    by_cases ha:a=i
    · subst a; simp [cross,leftSwap,Function.comp_apply,h]
    by_cases hb:a=l
    · subst a; simp [cross,leftSwap,Function.comp_apply,h,h.symm]
    · simp [cross,leftSwap,Function.comp_apply,ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]
  · funext a; by_cases ha:a=j <;> simp [cross,leftSwap,ha,h,h.symm,Function.comp_apply]

private def twoCopy {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (p : Twin N d) : ℂ :=
  Ψ p.1 * Ψ p.2

lemma twoCopy_leftSwap {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    {i l : Fin N} (h : i ≠ l) (p : Twin N d) :
    twoCopy Ψ (leftSwap i l p)= -twoCopy Ψ p := by
  unfold twoCopy leftSwap
  rw [ha (Equiv.swap i l) p.1,Equiv.Perm.sign_swap h]
  norm_num

private noncomputable def rInner {A : Type*} [Fintype A] (f g : A → ℂ) : ℝ :=
  ∑ a, (star (f a)*g a).re

lemma rInner_symm {A : Type*} [Fintype A] (f g : A → ℂ) :
    rInner f g=rInner g f := by
  unfold rInner
  apply Finset.sum_congr rfl
  intro a _
  simp [Complex.mul_re]; ring

lemma rInner_self {A : Type*} [Fintype A] (f : A → ℂ) :
    rInner f f=∑ a, ‖f a‖^2 := by
  unfold rInner
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm,← normSq_complex_core,Complex.ofReal_re]

lemma rInner_nonneg {A : Type*} [Fintype A] (f : A → ℂ) : 0 ≤ rInner f f := by
  rw [rInner_self]; positivity

lemma rInner_reindex {A : Type*} [Fintype A] (e : A≃A) (f g : A → ℂ) :
    rInner (f ∘ e) (g ∘ e)=rInner f g :=
  Equiv.sum_comp e (fun a=>(star (f a)*g a).re)

lemma rInner_neg_right {A : Type*} [Fintype A] (f g : A → ℂ) :
    rInner f (-g)= -rInner f g := by
  simp only [rInner,Pi.neg_apply,mul_neg,Complex.neg_re,Finset.sum_neg_distrib]

lemma rInner_sub_right {A : Type*} [Fintype A] (f g h : A → ℂ) :
    rInner f (g-h)=rInner f g-rInner f h := by
  simp [rInner,mul_sub,Complex.sub_re,Finset.sum_sub_distrib]

lemma rInner_sub_left {A : Type*} [Fintype A] (f g h : A → ℂ) :
    rInner (f-g) h=rInner f h-rInner g h := by
  rw [rInner_symm,rInner_sub_right,rInner_symm h f,rInner_symm h g]

lemma rInner_sum_right {A B : Type*} [Fintype A] [Fintype B] (f : A → ℂ) (g : B → A → ℂ) :
    rInner f (∑ b,g b)=∑ b,rInner f (g b) := by
  simp only [rInner,Finset.sum_apply,Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]

lemma rInner_sum_left {A B : Type*} [Fintype A] [Fintype B] (f : A → ℂ) (g : B → A → ℂ) :
    rInner (∑ b,g b) f=∑ b,rInner (g b) f := by
  rw [rInner_symm,rInner_sum_right]
  apply Finset.sum_congr rfl
  intro b _
  exact rInner_symm _ _

lemma twoCopy_norm {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ)
    (hn : ∑ f, ‖Ψ f‖^2=1) : rInner (twoCopy Ψ) (twoCopy Ψ)=1 := by
  rw [rInner_self,Fintype.sum_prod_type]
  simp only [twoCopy,norm_mul,mul_pow,← Finset.mul_sum,← Finset.sum_mul,hn,one_mul,mul_one]

lemma inner_cross_diagonal {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ)
    (hn : ∑ f, ‖Ψ f‖^2=1) (i j : Fin N) :
    rInner (twoCopy Ψ ∘ cross i j) (twoCopy Ψ ∘ cross i j)=1 := by
  rw [show cross i j = ⇑(crossEquiv (d:=d) i j) by rfl,rInner_reindex,twoCopy_norm Ψ hn]

lemma inner_cross_off {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    {i l : Fin N} (h : i ≠ l) (j : Fin N) :
    rInner (twoCopy Ψ ∘ cross i j) (twoCopy Ψ ∘ cross l j) =
      -rInner (twoCopy Ψ) (twoCopy Ψ ∘ cross l j) := by
  rw [← rInner_reindex (crossEquiv i j)]
  have he : (twoCopy Ψ ∘ cross i j) ∘ crossEquiv i j=twoCopy Ψ := by
    funext p; simp only [Function.comp_apply]; rw [show crossEquiv i j p=cross i j p by rfl,cross_twice]
  have hh : (twoCopy Ψ ∘ cross l j) ∘ crossEquiv i j= -(twoCopy Ψ ∘ cross l j) := by
    funext p
    simp only [Function.comp_apply,Pi.neg_apply]
    rw [show crossEquiv i j p=cross i j p by rfl,double_cross h, twoCopy_leftSwap Ψ ha h]
  rw [he,hh,rInner_neg_right]

lemma cross_equal_expectation {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (i l j : Fin N) :
    rInner (twoCopy Ψ) (twoCopy Ψ ∘ cross i j)=
      rInner (twoCopy Ψ) (twoCopy Ψ ∘ cross l j) := by
  by_cases h:i=l
  · subst i; rfl
  · rw [← rInner_reindex (leftSwapEquiv i l)]
    have h1 : twoCopy Ψ ∘ leftSwapEquiv i l= -twoCopy Ψ := by
      funext p; exact twoCopy_leftSwap Ψ ha h p
    have h2 : (twoCopy Ψ ∘ cross i j) ∘ leftSwapEquiv i l= -(twoCopy Ψ ∘ cross l j) := by
      funext p
      simp only [Function.comp_apply,Pi.neg_apply]
      rw [show leftSwapEquiv i l p=leftSwap i l p by rfl,cross_leftSwap h,twoCopy_leftSwap Ψ ha h]
    rw [h1,h2]
    simp [rInner]

/- Positivity of the (N+1)-slot antisymmetrizer, expressed as a sum of swaps.
    It gives N times the one-slot purity at most one. -/
theorem cross_expectation_bound {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (hn : ∑ f, ‖Ψ f‖^2=1) (i₀ j : Fin N) :
    (N:ℝ)*rInner (twoCopy Ψ) (twoCopy Ψ ∘ cross i₀ j) ≤ 1 := by
  classical
  let F := twoCopy Ψ
  let G := fun i : Fin N => F ∘ cross i j
  let p := rInner F (G i₀)
  have hself : rInner F F=1 := twoCopy_norm Ψ hn
  have hcross (i : Fin N) : rInner F (G i)=p := cross_equal_expectation Ψ ha i i₀ j
  have hgg (i l : Fin N) : rInner (G i) (G l)=if i=l then 1 else -p := by
    by_cases h:i=l
    · subst l; rw [if_pos rfl]; exact inner_cross_diagonal Ψ hn i j
    · rw [if_neg h]
      change rInner (twoCopy Ψ ∘ cross i j) (twoCopy Ψ ∘ cross l j)= -p
      rw [inner_cross_off Ψ ha h]
      exact congrArg Neg.neg (hcross l)
  have hfg : rInner F (∑ i,G i)=(N:ℝ)*p := by
    rw [rInner_sum_right]
    simp_rw [hcross]
    simp
  have hgf : rInner (∑ i,G i) F=(N:ℝ)*p := by rw [rInner_symm,hfg]
  have hsum (i : Fin N) : (∑ l : Fin N, rInner (G i) (G l))=1-((N:ℝ)-1)*p := by
    simp_rw [hgg]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hother : ∑ l ∈ (Finset.univ.erase i), (if i=l then 1 else -p) =
        ∑ _l ∈ (Finset.univ.erase i), -p := by
      apply Finset.sum_congr rfl
      intro l hl
      exact if_neg (Ne.symm (Finset.ne_of_mem_erase hl))
    rw [hother,if_pos rfl,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i)]
    have hN : 1 ≤ N := by have := i₀.isLt; omega
    simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub hN,Nat.cast_one]
    ring
  have hggsum : rInner (∑ i,G i) (∑ i,G i)=(N:ℝ)*(1-((N:ℝ)-1)*p) := by
    rw [rInner_sum_left]
    simp_rw [rInner_sum_right,hsum]
    simp <;> ring
  have H := rInner_nonneg (F-∑ i,G i)
  rw [rInner_sub_left,rInner_sub_right,rInner_sub_right,hself,hfg,hgf,hggsum] at H
  have he : 0 ≤ ((N:ℝ)+1)*(1-(N:ℝ)*p) := by nlinarith only [H]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (by positivity))

end FermionPauli
end


/-! Development module FermionPauli. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionComplement
namespace FermionPauli

lemma rowPur_expansion {I J : Type*} [Fintype I] [Fintype J]
    (M : I→J→ℂ) :
    rowPur M = ∑ i, ∑ j, ∑ l, ∑ m,
      (star (M i l * star (M j l)) * (M i m * star (M j m))).re := by
  unfold rowPur
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := congrArg Complex.re (normSq_complex (∑ l, M i l * star (M j l)))
  rw [Complex.ofReal_re,mul_comm,star_sum,Finset.sum_mul] at h
  simp_rw [Finset.mul_sum,Complex.re_sum] at h
  exact h

private def zeroIndex (R : ℕ) : Fin (1+R) := Fin.castAdd R (0:Fin 1)

lemma cross_append {R d : ℕ} (I J : Fin 1→Fin d) (K L : Fin R→Fin d) :
    cross (zeroIndex R) (zeroIndex R) (Fin.append I K,Fin.append J L) =
      (Fin.append J K,Fin.append I L) := by
  have hne (a : Fin R) : Fin.natAdd 1 a≠zeroIndex R := by
    intro h
    have hh := congrArg Fin.val h
    simp [zeroIndex] at hh
  apply Prod.ext
  · funext a
    refine Fin.addCases (fun i=>?_) (fun i=>?_) a
    · have hi : i=0 := Subsingleton.elim _ _
      subst i
      simp [cross,zeroIndex,Fin.append_left]
    · simp [cross,hne i,Fin.append_right]
  · funext a
    refine Fin.addCases (fun i=>?_) (fun i=>?_) a
    · have hi : i=0 := Subsingleton.elim _ _
      subst i
      simp [cross,zeroIndex,Fin.append_left]
    · simp [cross,hne i,Fin.append_right]

/- The expectation of swapping one particle between the two copies is exactly
    the one-particle purity, with the site's trace-one normalization. -/
theorem cross_expectation_purity {R d : ℕ} (Ψ : (Fin (1+R)→Fin d)→ℂ) :
    rInner (twoCopy Ψ) (twoCopy Ψ ∘ cross (zeroIndex R) (zeroIndex R))=purity Ψ := by
  let M := fun (I : Fin 1→Fin d) (K : Fin R→Fin d)=>Ψ (Fin.append I K)
  change _=rowPur M
  rw [rowPur_expansion]
  unfold rInner
  let e := Equiv.prodCongr (Fin.appendEquiv (α:=Fin d) 1 R) (Fin.appendEquiv (α:=Fin d) 1 R)
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type,Equiv.prodCongr_apply,Fin.appendEquiv,Equiv.coe_fn_mk,
    Function.comp_apply,cross_append,twoCopy]
  apply Finset.sum_congr rfl
  intro I _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  apply Finset.sum_congr rfl
  intro K _
  apply Finset.sum_congr rfl
  intro L _
  congr 1
  rw [show e ((I,K),J,L) = (Fin.append I K,Fin.append J L) from rfl,cross_append]
  simp [M,star_mul,star_star]
  ring

theorem purity_one {R d : ℕ} (Ψ : (Fin (1+R)→Fin d)→ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1) :
    purity Ψ ≤ 1 / ((1+R).choose 1 : ℝ) := by
  have h := cross_expectation_bound Ψ ha hn (zeroIndex R) (zeroIndex R)
  rw [cross_expectation_purity] at h
  rw [Nat.choose_one_right]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<((1+R:ℕ):ℝ))).2
  simpa only [mul_comm] using h

end FermionPauli
end


/-! Development module FermionReduction. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
open FermionComplement FermionPauli
namespace FermionReduction

lemma zero_of_repeat {N d : ℕ} {Ψ : (Fin N → Fin d) → ℂ}
    (ha : Antisymmetric Ψ) (f : Fin N → Fin d) {i j : Fin N}
    (hne : i ≠ j) (he : f i=f j) : Ψ f=0 := by
  have hf : f ∘ Equiv.swap i j=f := by
    funext a
    by_cases h:a=i
    · subst a; simp [Function.comp_apply,he]
    by_cases h':a=j
    · subst a; simp [Function.comp_apply,he]
    · simp [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h h']
  have hh := ha (Equiv.swap i j) f
  rw [hf,Equiv.Perm.sign_swap hne] at hh
  norm_num at hh
  linear_combination hh/2

lemma zero_of_small_dimension {N d : ℕ} {Ψ : (Fin N → Fin d) → ℂ}
    (ha : Antisymmetric Ψ) (hd : d<N) :
    Ψ=0 := by
  funext f
  have hfi : ¬Function.Injective f := by
    intro h
    have hh := Fintype.card_le_of_injective f h
    simp at hh; omega
  unfold Function.Injective at hfi
  push Not at hfi
  obtain ⟨i,j,he,hne⟩ := hfi
  exact zero_of_repeat ha f hne he

lemma impossible_dimension {N d : ℕ} {Ψ : (Fin N → Fin d) → ℂ}
    (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1) : N ≤ d := by
  by_contra! h
  rw [zero_of_small_dimension ha h] at hn
  simp at hn

lemma choose_complement (k R : ℕ) : (R+k).choose R=(k+R).choose k := by
  calc
    (R+k).choose R=(k+R).choose R := by rw [Nat.add_comm]
    _ = (k+R).choose k := (Nat.choose_symm_add (a:=k) (b:=R)).symm

private def CutGoal : Prop :=
  ∀ (d k R : ℕ), 2 ≤ k  →  k ≤ R  →  k+R ≤ d  → 
    ∀ Ψ : (Fin (k+R) → Fin d) → ℂ, Antisymmetric Ψ  → 
      ∑ f, ‖Ψ f‖^2=1  → 
      purity Ψ  ≤  1 / ((k+R).choose k : ℝ)

/- Finite-dimensional structural reduction: only the smaller cuts of size at
least two and physically admissible orbital dimensions remain. -/
theorem reduction_basic : CutGoal  →  type_of% @OMA.S_fermionic_k_body_purity_slater_maximal.main := by
  intro h d k R hk hR Ψ ha hn
  have hd := impossible_dimension ha hn
  by_cases hk1 : k=1
  · subst k; exact purity_one Ψ ha hn
  by_cases hr1 : R=1
  · subst R
    have hh := purity_one (cutSwap Ψ) (cutSwap_antisym Ψ ha) ((cutSwap_norm Ψ).trans hn)
    rw [←purity_complement Ψ,choose_complement k 1] at hh
    exact hh
  by_cases hkr : k ≤ R
  · exact h d k R (by omega) hkr hd Ψ ha hn
  · have hh := h d R k (by omega) (by omega) (by omega) (cutSwap Ψ)
      (cutSwap_antisym Ψ ha) ((cutSwap_norm Ψ).trans hn)
    rw [←purity_complement Ψ,choose_complement k R] at hh
    exact hh

end FermionReduction
end


/-! Development module AquilaGeneral. -/
section
open BigOperators
namespace AquilaGeneral

/- Coefficients in the three-copy contraction reduction, Aquila §8.2. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def V (k a : ℕ) (c i b : Fin (k+1)) : ℤ :=
  ∑ r : Fin (k+1), if r.val ≤ b.val then
    (-1:ℤ)^r.val * (i.val.choose r.val : ℤ) *
      ((a-c.val+i.val).choose r.val : ℤ) *
      ((k-i.val).choose (b.val-r.val) : ℤ)
    else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def R (k a : ℕ) (d : ℤ) (L : Fin (k+1) → Fin (k+1) → ℤ) (c i : Fin (k+1)) : ℤ :=
  d*((if c=0 then 1 else 0)-(if c=Fin.last k ∧ i=Fin.last k then 1 else 0)) +
    ∑ b, L c b * V k a c i b

/- Nonnegative coefficient rows and symmetry of the contraction matrix imply
    that the target last-row weight is bounded by the sum of first-row weights. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem certificate_bound {k a : ℕ} (d : ℤ) (L : Fin (k+1) → Fin (k+1) → ℤ)
    (d_pos : 0<d) (skew : ∀ c b, L c b = - L b c)
    (nonneg_R : ∀ c i, 0≤R k a d L c i)
    (u : Fin (k+1) → Fin (k+1) → ℝ)
    (hu : ∀ c i, 0≤u c i)
    (hs : ∀ c b, (∑ i, u c i * (V k a c i b:ℝ)) = ∑ i, u b i * (V k a b i c:ℝ)) :
    u (Fin.last k) (Fin.last k) ≤ ∑ i, u 0 i := by
  let M := fun c b : Fin (k+1) => ∑ i, u c i * (V k a c i b:ℝ)
  have hz : ∑ c, ∑ b, (L c b:ℝ)*M c b=0 := by
    let S : ℝ := ∑ c, ∑ b, (L c b:ℝ)*M c b
    have he : S = -S := by
      calc
        S = ∑ b, ∑ c, (L c b:ℝ)*M c b := Finset.sum_comm
        _ = -S := by
          unfold S
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro b _
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro c _
          rw [show L c b = -L b c from skew c b,Int.cast_neg]
          change -(L b c:ℝ)*M c b= -((L b c:ℝ)*M b c)
          rw [show M c b=M b c from hs c b]
          ring
    change S=0
    linarith
  have hnon : 0 ≤ ∑ c, ∑ i, (R k a d L c i:ℝ)*u c i := by
    apply Finset.sum_nonneg; intro c _
    apply Finset.sum_nonneg; intro i _
    exact mul_nonneg (by exact_mod_cast nonneg_R c i) (hu c i)
  have hform : (∑ c, ∑ i, (R k a d L c i:ℝ)*u c i) =
      (d:ℝ)*((∑ i,u 0 i)-u (Fin.last k) (Fin.last k)) + ∑ c, ∑ b, (L c b:ℝ)*M c b := by
    have hpoint (c i : Fin (k+1)) : (R k a d L c i:ℝ)*u c i =
        (d:ℝ)*(↑(if c=0 then (1:ℤ) else 0))*u c i -
        (d:ℝ)*(↑(if c=Fin.last k ∧ i=Fin.last k then (1:ℤ) else 0))*u c i +
        (∑ b, (L c b:ℝ)*(V k a c i b:ℝ))*u c i := by
      unfold R
      push_cast
      ring
    -- the first two indicator contributions collapse to the prescribed rows;
    -- prove the scalar part separately, and commute the two inner sums.
    have ha : (∑ c : Fin (k+1), ∑ i : Fin (k+1), (d:ℝ)*(↑(if c=0 then (1:ℤ) else 0))*u c i) =
        (d:ℝ)*(∑ i,u 0 i) := by
      rw [Finset.sum_eq_single 0]
      · simp [← Finset.mul_sum]
      · intro c _ hc; simp [hc]
      · simp
    have hb : (∑ c : Fin (k+1), ∑ i : Fin (k+1), (d:ℝ)*(↑(if c=Fin.last k ∧ i=Fin.last k then (1:ℤ) else 0))*u c i) =
        (d:ℝ)*u (Fin.last k) (Fin.last k) := by
      rw [Finset.sum_eq_single (Fin.last k)]
      · simp only [true_and,if_true]
        rw [Finset.sum_eq_single (Fin.last k)]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      · intro c _ hc; simp [hc]
      · simp
    have hc : (∑ c : Fin (k+1), ∑ i : Fin (k+1), (∑ b : Fin (k+1), (L c b:ℝ)*(V k a c i b:ℝ))*u c i) =
        ∑ c, ∑ b, (L c b:ℝ)*M c b := by
      apply Finset.sum_congr rfl; intro c _
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      unfold M
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      ring
    -- Normalize coefficient products before applying these three identities.
    simp_rw [hpoint,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [ha,hb,hc,mul_sub]
  rw [hform,hz,add_zero] at hnon
  have hd : 0<(d:ℝ) := by exact_mod_cast d_pos
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnon hd)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem middle_cut_bound {k a : ℕ} (d : ℤ) (L : Fin (k+1) → Fin (k+1) → ℤ)
    (d_pos : 0<d) (skew : ∀ c b, L c b = - L b c)
    (nonneg_R : ∀ c i, 0≤R k a d L c i)
    (u : Fin (k+1) → Fin (k+1) → ℝ)
    (hu : ∀ c i, 0≤u c i)
    (hs : ∀ c b, (∑ i, u c i * (V k a c i b:ℝ)) = ∑ i, u b i * (V k a b i c:ℝ))
    (C P : ℝ) (hC : 0<C) (hP : P=∑ i,u 0 i) (hQ : P^2/C ≤ u (Fin.last k) (Fin.last k)) :
    P ≤ C := by
  have h := certificate_bound d L d_pos skew nonneg_R u hu hs
  rw [←hP] at h
  have hle : P^2/C ≤ P := hQ.trans h
  have hp : 0≤P := by rw [hP]; exact Finset.sum_nonneg (fun i _=>hu 0 i)
  have hh := (div_le_iff₀ hC).mp hle
  by_contra! hbad
  nlinarith [mul_pos (sub_pos.mpr hbad) (lt_trans hC hbad)]

end AquilaGeneral
end


/-! Development module FermionAquilaReduction. -/
section
/-!
Structural sufficient conditions based on Aquila's three-copy contraction matrix,
hexagon:2612.05730v1 §8.1-8.4. PhysicalHypothesis is the physical-to-combinatorial construction;
CertificatesHypothesis is existence of an exact certificate for every smaller cut. Neither is assumed
solved. The verified finite certificates provide progress on CertificatesHypothesis. Not a claim that
this sufficient certificate method must be complete.
-/
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace FermionAquilaReduction

/- Exact three-copy contraction weights for every physical normalized antisymmetric state.
The target values are precisely those in Aquila §8.1–8.2. -/
private def PhysicalHypothesis : Prop :=
  ∀ d k R : ℕ, 2 ≤ k  →  k ≤ R  →  k+R ≤ d  → 
    ∀ Ψ : (Fin (k+R) → Fin d) → ℂ, Antisymmetric Ψ  →  ∑ f, ‖Ψ f‖^2=1  → 
      let C : ℝ := ((k+R).choose k : ℝ)
      let P : ℝ := C^2 * purity Ψ
      ∃ u : Fin (k+1) → Fin (k+1) → ℝ,
        (∀ c i, 0 ≤ u c i)  ∧ 
        (∀ c b, (∑ i, u c i * (AquilaGeneral.V k R c i b:ℝ)) =
          ∑ i, u b i * (AquilaGeneral.V k R b i c:ℝ))  ∧ 
        P = ∑ i,u 0 i  ∧  P^2/C  ≤  u (Fin.last k) (Fin.last k)

/- Finite exact linear certificate existence. Many individual cuts are now
verified; the all-growing-cut case is still open. -/
private def CertificatesHypothesis : Prop :=
  ∀ k R : ℕ, 2 ≤ k  →  k ≤ R  → 
    ∃ D : ℤ, ∃ L : Fin (k+1) → Fin (k+1) → ℤ,
      0<D  ∧  (∀ c b, L c b= -L b c)  ∧ 
      (∀ c i, 0 ≤ AquilaGeneral.R k R D L c i)

theorem combine : PhysicalHypothesis  →  CertificatesHypothesis  →  type_of% @OMA.S_fermionic_k_body_purity_slater_maximal.main := by
  intro h1 h2
  apply FermionReduction.reduction_basic
  intro d k R hk hkR hd Ψ ha hn
  let C : ℝ := ((k+R).choose k : ℝ)
  let P : ℝ := C^2*purity Ψ
  obtain ⟨u,hu,hs,hP,hQ⟩ := h1 d k R hk hkR hd Ψ ha hn
  obtain ⟨D,L,hD,hsk,hR⟩ := h2 k R hk hkR
  have hC : 0<C := by
    dsimp [C]
    exact_mod_cast Nat.choose_pos (by omega : k ≤ k+R)
  have h := AquilaGeneral.middle_cut_bound D L hD hsk hR u hu hs C P hC hP hQ
  change purity Ψ  ≤  1/C
  apply (le_div_iff₀ hC).2
  have he : 0 ≤ C*(1-purity Ψ*C) := by
    dsimp [P] at h
    nlinarith only [h]
  have hh := nonneg_of_mul_nonneg_right he hC
  linarith

end FermionAquilaReduction
end


/-! Development module FermionTensorNetwork. -/
section

open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace FermionTensorNetwork

/- A row amplitude multiplied by the conjugate of a column amplitude, both in
    the same abstract finite index shape. The shared choice of ordering cancels
    because antisymmetry contributes the same sign to each amplitude. -/
private def paired {N d : ℕ} {α : Type*} (Ψ : (Fin N  →  Fin d)  →  ℂ)
    (e : α ≃ Fin N) (f g : α  →  Fin d) : ℂ :=
  Ψ (f ∘ e.symm) * star (Ψ (g ∘ e.symm))

theorem paired_indep {N d : ℕ} {α : Type*} (Ψ : (Fin N  →  Fin d)  →  ℂ)
    (ha : Antisymmetric Ψ) (e e' : α ≃ Fin N) (f g : α  →  Fin d) :
    paired Ψ e f g=paired Ψ e' f g := by
  let σ : Equiv.Perm (Fin N) := e'.symm.trans e
  have hf : f ∘ e'.symm=(f ∘ e.symm) ∘ σ := by
    funext i; simp [σ,Function.comp_apply]
  have hg : g ∘ e'.symm=(g ∘ e.symm) ∘ σ := by
    funext i; simp [σ,Function.comp_apply]
  unfold paired
  rw [hf,hg,ha σ (f ∘ e.symm),ha σ (g ∘ e.symm)]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

lemma paired_transport {N d : ℕ} {α β : Type*} (Ψ : (Fin N  →  Fin d)  →  ℂ)
    (ha : Antisymmetric Ψ) (r : α ≃ β) (e : α ≃ Fin N) (e' : β ≃ Fin N)
    (f g : β  →  Fin d) :
    paired Ψ e (f ∘ r) (g ∘ r)=paired Ψ e' f g := by
  rw [paired_indep Ψ ha e (r.trans e')]
  have hf : (f ∘ r) ∘ (r.trans e').symm=f ∘ e'.symm := by
    funext i; simp [Function.comp_apply]
  have hg : (g ∘ r) ∘ (r.trans e').symm=g ∘ e'.symm := by
    funext i; simp [Function.comp_apply]
  simp only [paired,hf,hg]

private abbrev Shape := Fin 3  →  Fin 3  →  ℕ
private abbrev Row (s : Shape) (i : Fin 3) := Σ j : Fin 3, Fin (s i j)
private abbrev Cell (s : Shape) := Σ i : Fin 3, Row s i

private def SymmetricShape (s : Shape) : Prop := ∀ i j, s i j=s j i
private def RowSize (s : Shape) (N : ℕ) : Prop := ∀ i, ∑ j, s i j=N

private noncomputable def rowOrder {s : Shape} {N : ℕ} (h : RowSize s N) (i : Fin 3) :
    Row s i ≃ Fin N :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simpa using h i)

private def rowWord {s : Shape} {d : ℕ} (w : Cell s  →  Fin d) (i : Fin 3) : Row s i  →  Fin d :=
  fun j => w ⟨i,j⟩

private def colWord {s : Shape} {d : ℕ} (hs : SymmetricShape s) (w : Cell s  →  Fin d)
    (i : Fin 3) : Row s i  →  Fin d :=
  fun j => w ⟨j.1,⟨i,Fin.cast (hs i j.1) j.2⟩⟩

private noncomputable def networkTerm {N d : ℕ} (Ψ : (Fin N  →  Fin d)  →  ℂ)
    (s : Shape) (hs : SymmetricShape s) (h : RowSize s N) (w : Cell s  →  Fin d) : ℂ :=
  ∏ i, paired Ψ (rowOrder h i) (rowWord w i) (colWord hs w i)

private noncomputable def network {N d : ℕ} (Ψ : (Fin N  →  Fin d)  →  ℂ)
    (s : Shape) (hs : SymmetricShape s) (h : RowSize s N) : ℂ :=
  ∑ w : Cell s  →  Fin d, networkTerm Ψ s hs h w

private def permShape (s : Shape) (π : Equiv.Perm (Fin 3)) : Shape := fun i j=>s (π i) (π j)

lemma permSymmetric {s : Shape} (hs : SymmetricShape s) (π : Equiv.Perm (Fin 3)) :
    SymmetricShape (permShape s π) := fun i j=>hs (π i) (π j)

lemma permSize {s : Shape} {N : ℕ} (h : RowSize s N) (π : Equiv.Perm (Fin 3)) :
    RowSize (permShape s π) N := by
  intro i
  exact (Equiv.sum_comp π (s (π i))).trans (h (π i))

private def rowPerm (s : Shape) (π : Equiv.Perm (Fin 3)) (i : Fin 3) :
    Row (permShape s π) i ≃ Row s (π i) :=
  Equiv.sigmaCongrLeft (β:=fun j : Fin 3=>Fin (s (π i) j)) π

private def cellPerm (s : Shape) (π : Equiv.Perm (Fin 3)) :
    Cell (permShape s π) ≃ Cell s :=
  (Equiv.sigmaCongrRight (rowPerm s π)).trans (Equiv.sigmaCongrLeft π)

theorem term_perm {N d : ℕ} (Ψ : (Fin N  →  Fin d)  →  ℂ) (ha : Antisymmetric Ψ)
    (s : Shape) (hs : SymmetricShape s) (h : RowSize s N)
    (π : Equiv.Perm (Fin 3)) (w : Cell s  →  Fin d) :
    networkTerm Ψ (permShape s π) (permSymmetric hs π) (permSize h π) (w ∘ cellPerm s π) =
      networkTerm Ψ s hs h w := by
  unfold networkTerm
  calc
    _ = ∏ i, paired Ψ (rowOrder h (π i)) (rowWord w (π i)) (colWord hs w (π i)) := by
      apply Finset.prod_congr rfl
      intro i _
      have hrow : rowWord (w ∘ cellPerm s π) i=(rowWord w (π i)) ∘ rowPerm s π i := rfl
      have hcol : colWord (permSymmetric hs π) (w ∘ cellPerm s π) i=
          (colWord hs w (π i)) ∘ rowPerm s π i := by
        funext j
        cases j
        rfl
      rw [hrow,hcol]
      exact paired_transport Ψ ha (rowPerm s π i) _ _ _ _
    _ = _ := Equiv.prod_comp π (fun i => paired Ψ (rowOrder h i) (rowWord w i) (colWord hs w i))

/- Simultaneous row/column reordering preserves the three-copy contraction.
    This abstracts the exact word reindexing in Aquila's Lemma 8.1. -/
theorem network_perm {N d : ℕ} (Ψ : (Fin N  →  Fin d)  →  ℂ) (ha : Antisymmetric Ψ)
    (s : Shape) (hs : SymmetricShape s) (h : RowSize s N)
    (π : Equiv.Perm (Fin 3)) :
    network Ψ (permShape s π) (permSymmetric hs π) (permSize h π) =
      network Ψ s hs h := by
  unfold network
  let e := Equiv.arrowCongr (cellPerm s π).symm (Equiv.refl (Fin d))
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro w _
  change networkTerm Ψ _ _ _ (w ∘ cellPerm s π)=_
  exact term_perm Ψ ha s hs h π w

/- Matrix of lengths in the triple contraction for smaller cut k, a=n-k. -/
private def lengths (n k c b : ℕ) : Shape :=
  ![![k-b,b,n-k],![b,n-b-c,c],![n-k,c,k-c]]

lemma lengths_symmetric (n k c b : ℕ) : SymmetricShape (lengths n k c b) := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

lemma lengths_size (n k c b : ℕ) (hk : 2*k ≤ n) (hc : c ≤ k) (hb : b ≤ k) :
    RowSize (lengths n k c b) n := by
  intro i; fin_cases i <;> simp [lengths,Fin.sum_univ_succ] <;> omega

lemma lengths_flip (n k c b : ℕ) :
    permShape (lengths n k c b) (Equiv.swap (0:Fin 3) 2)=lengths n k b c := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [permShape,lengths,Equiv.swap_apply_def] <;> omega

lemma network_shape_congr {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ)
    (s t : Shape) (hs : SymmetricShape s) (ht : SymmetricShape t)
    (h : RowSize s N) (h' : RowSize t N) (he : s=t) :
    network Ψ s hs h=network Ψ t ht h' := by
  subst t
  rfl

/- The raw network sum for a pair of exchanged-block lengths is symmetric in
    b,c. Multipliers from the multinomial lengths are separately symmetric. -/
theorem contraction_network_symm {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (k c b : ℕ) (hk : 2*k ≤ N) (hc : c ≤ k) (hb : b ≤ k) :
    network Ψ (lengths N k c b) (lengths_symmetric N k c b) (lengths_size N k c b hk hc hb) =
      network Ψ (lengths N k b c) (lengths_symmetric N k b c) (lengths_size N k b c hk hb hc) := by
  have hh := network_perm Ψ ha (lengths N k c b) (lengths_symmetric N k c b)
    (lengths_size N k c b hk hc hb) (Equiv.swap (0:Fin 3) 2)
  exact hh.symm.trans (network_shape_congr Ψ _ _ _ _ _ _ (lengths_flip N k c b))

end FermionTensorNetwork
end


/-! Development module FermionNetworkScale. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionTensorNetwork
namespace FermionNetworkScale

lemma disjoint_choose_comm (n c b : ℕ) :
    n.choose c*(n-c).choose b=n.choose b*(n-b).choose c := by
  have h1 := Nat.choose_mul (n:=n) (k:=c+b) (s:=c) (by omega)
  have h2 := Nat.choose_mul (n:=n) (k:=c+b) (s:=b) (by omega)
  rw [show c+b-c=b by omega] at h1
  rw [show c+b-b=c by omega] at h2
  calc
    _ = n.choose (c+b)*(c+b).choose c := h1.symm
    _ = n.choose (c+b)*(c+b).choose b := by rw [Nat.choose_symm_add]
    _ = _ := h2

private def scale (n k c b : ℕ) : ℕ :=
  (n.choose k)^2 * k.choose c * n.choose c * k.choose b * (n-c).choose b

lemma scale_symm (n k c b : ℕ) : scale n k c b=scale n k b c := by
  unfold scale
  rw [show (n.choose k)^2*k.choose c*n.choose c*k.choose b*(n-c).choose b =
       (n.choose k)^2*k.choose c*k.choose b*(n.choose c*(n-c).choose b) by ring,
      disjoint_choose_comm n c b]
  ring

/- The scaled 3-copy tensor contraction is symmetric under b,c. The definition
    uses the exact nine-word tensor network of Aquila §8.1. -/
private noncomputable def M {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ) (k c b : ℕ)
    (hk : 2*k ≤ N) (hc : c ≤ k) (hb : b ≤ k) : ℝ :=
  (scale N k c b:ℝ)*(network Ψ (lengths N k c b) (lengths_symmetric N k c b)
    (lengths_size N k c b hk hc hb)).re

theorem contraction_matrix_symmetry {N d : ℕ} (Ψ : (Fin N → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (k c b : ℕ) (hk : 2*k ≤ N) (hc : c ≤ k) (hb : b ≤ k) :
    M Ψ k c b hk hc hb=M Ψ k b c hk hb hc := by
  unfold M
  rw [scale_symm N k c b,contraction_network_symm Ψ ha k c b hk hc hb]

end FermionNetworkScale
end


/-! Development module FermionFirstContraction. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionComplement FermionPauli
namespace FermionFirstContraction

lemma append_flip_fun {k R d : ℕ} (I : Fin k → Fin d) (A : Fin R → Fin d) :
    Fin.append A I ∘ cutFlip k R=Fin.append I A := by
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp [Function.comp_apply,flip_left,Fin.append_left,Fin.append_right]
  · simp [Function.comp_apply,flip_right,Fin.append_left,Fin.append_right]

/- Evaluate a word given in the reversed order (R-block followed by k-block),
    using the canonical cast rather than rotating the particle order silently. -/
private def beforeAmp {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ) (A : Fin R → Fin d)
    (I : Fin k → Fin d) : ℂ :=
  Ψ (Fin.append A I ∘ finCongr (Nat.add_comm k R))

/- Reordering both paired factors by the same block permutation contributes
    two identical antisymmetry signs, which cancel. -/
theorem before_pair {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (A : Fin R → Fin d) (I L : Fin k → Fin d) :
    beforeAmp Ψ A I * star (beforeAmp Ψ A L) =
      Ψ (Fin.append I A)*star (Ψ (Fin.append L A)) := by
  let σ : Equiv.Perm (Fin (k+R)) := (finCongr (Nat.add_comm k R)).trans (cutFlip k R).symm
  have hI : Fin.append A I ∘ finCongr (Nat.add_comm k R)=Fin.append I A ∘ σ := by
    rw [← append_flip_fun I A]
    funext i
    simp [σ,Function.comp_apply]
  have hL : Fin.append A L ∘ finCongr (Nat.add_comm k R)=Fin.append L A ∘ σ := by
    rw [← append_flip_fun L A]
    funext i
    simp [σ,Function.comp_apply]
  unfold beforeAmp
  rw [hI,hL,ha σ _,ha σ _]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

/- Original first (c=0) contraction, with the A word before I and L. -/
private def firstContraction {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ)
    (I L : Fin k → Fin d) (J : Fin (k+R) → Fin d) : ℂ :=
  ∑ A : Fin R → Fin d, beforeAmp Ψ A I * Ψ J * star (beforeAmp Ψ A L)

lemma firstContraction_eq {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (I L : Fin k → Fin d) (J : Fin (k+R) → Fin d) :
    firstContraction Ψ I L J=rdm Ψ I L * Ψ J := by
  unfold firstContraction rdm
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A _
  rw [mul_right_comm,before_pair Ψ ha]

/- M00 before the C² normalization: its value is exactly trace-one purity. -/
theorem firstContraction_norm {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ J, ‖Ψ J‖^2=1) :
    (∑ I, ∑ L, ∑ J, ‖firstContraction Ψ I L J‖^2)=purity Ψ := by
  simp_rw [firstContraction_eq Ψ ha,norm_mul,mul_pow,← Finset.mul_sum,hn,mul_one]
  rfl

end FermionFirstContraction
end


/-! Development module FermionLastContraction. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionPauli FermionComplement
namespace FermionLastContraction

/- Last triple contraction F_k, with the two consistently reordered blocks
    (their equal antisymmetry signs cancel). -/
private def lastContraction {k R d : ℕ} (Ψ : (Fin (k+R)  →  Fin d)  →  ℂ) :
    (Fin (k+R)  →  Fin d)  →  ℂ :=
  fun f => ∑ A : Fin R → Fin d, ∑ B : Fin k → Fin d,
    Ψ (Fin.append (f ∘ Fin.castAdd R) A) *
      Ψ (Fin.append B (f ∘ Fin.natAdd k)) * star (Ψ (Fin.append B A))

lemma last_append {k R d : ℕ} (Ψ : (Fin (k+R)  →  Fin d)  →  ℂ)
    (I : Fin k → Fin d) (J : Fin R → Fin d) :
    lastContraction Ψ (Fin.append I J) =
      ∑ A : Fin R → Fin d, ∑ B : Fin k → Fin d,
        Ψ (Fin.append I A)*Ψ (Fin.append B J)*star (Ψ (Fin.append B A)) := by
  have hi : Fin.append I J ∘ Fin.castAdd R=I := by funext i; simp [Function.comp_apply]
  have hj : Fin.append I J ∘ Fin.natAdd k=J := by funext j; simp [Function.comp_apply]
  simp [lastContraction,hi,hj]

/- The overlap of the original vector and the last contraction is exactly purity. -/
theorem overlap_last {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ) :
    rInner Ψ (lastContraction Ψ)=purity Ψ := by
  let M := fun (I : Fin k → Fin d) (J : Fin R → Fin d)=>Ψ (Fin.append I J)
  change _=rowPur M
  rw [rowPur_expansion]
  unfold rInner
  rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Fin d) k R)]
  simp only [Fintype.sum_prod_type,Fin.appendEquiv_apply,last_append,Finset.mul_sum,Complex.re_sum]
  calc
    _ = ∑ I : Fin k → Fin d, ∑ J : Fin R → Fin d, ∑ B : Fin k → Fin d, ∑ A : Fin R → Fin d,
          (star (M I J)*(M I A*M B J*star (M B A))).re := by
      apply Finset.sum_congr rfl; intro I _
      apply Finset.sum_congr rfl; intro J _
      rw [show (Fin.appendEquiv k R) (I,J)=Fin.append I J from rfl,last_append]
      simp only [Finset.mul_sum,Complex.re_sum]
      rw [Finset.sum_comm]
    _ = ∑ I : Fin k → Fin d, ∑ B : Fin k → Fin d, ∑ J : Fin R → Fin d, ∑ A : Fin R → Fin d,
          (star (M I J)*(M I A*M B J*star (M B A))).re := by
      apply Finset.sum_congr rfl; intro I _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl; intro I _
      apply Finset.sum_congr rfl; intro B _
      apply Finset.sum_congr rfl; intro J _
      apply Finset.sum_congr rfl; intro A _
      congr 1
      simp only [star_mul,star_star]
      ring

private def permRelabel {N d : ℕ} (σ : Equiv.Perm (Fin N)) :
    (Fin N → Fin d) ≃ (Fin N → Fin d) where
  toFun f := f ∘ σ
  invFun f := f ∘ σ.symm
  left_inv f := by funext i; simp [Function.comp_apply]
  right_inv f := by funext i; simp [Function.comp_apply]

private def signedPerm {N d : ℕ} (σ : Equiv.Perm (Fin N))
    (f : (Fin N → Fin d) → ℂ) : (Fin N → Fin d) → ℂ :=
  fun x => (Equiv.Perm.sign σ:ℤ)*f (x ∘ σ)

lemma inner_signedPerm {N d : ℕ} (Ψ f : (Fin N → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (σ : Equiv.Perm (Fin N)) :
    rInner Ψ (signedPerm σ f)=rInner Ψ f := by
  have h := rInner_reindex (permRelabel (d:=d) σ) Ψ f
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
  · have h1 : Ψ ∘ permRelabel σ=Ψ := by
      funext x
      change Ψ (x ∘ σ)=Ψ x
      rw [ha σ x,hs]; norm_num
    have h2 : signedPerm σ f=f ∘ permRelabel σ := by
      funext x
      simp [signedPerm,hs,permRelabel,Function.comp_apply]
    rw [h1] at h
    rw [h2]; exact h
  · have h1 : Ψ ∘ permRelabel σ= -Ψ := by
      funext x
      change Ψ (x ∘ σ)= -Ψ x
      rw [ha σ x,hs]; norm_num
    have h2 : signedPerm σ f= -(f ∘ permRelabel σ) := by
      funext x
      simp [signedPerm,hs,permRelabel,Function.comp_apply]
    rw [h2,rInner_neg_right]
    rw [h1,rInner_symm (-Ψ),rInner_neg_right,rInner_symm] at h
    exact h

private noncomputable def alt {N d : ℕ} (f : (Fin N → Fin d) → ℂ) :
    (Fin N → Fin d) → ℂ :=
  ((Fintype.card (Equiv.Perm (Fin N)):ℝ)⁻¹:ℂ) • ∑ σ, signedPerm σ f

lemma inner_real_smul {A : Type*} [Fintype A] (f g : A → ℂ) (r : ℝ) :
    rInner f ((r:ℂ) • g)=r*rInner f g := by
  simp only [rInner,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  simp [Complex.mul_re]
  ring

theorem overlap_alt {N d : ℕ} (Ψ f : (Fin N → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) : rInner Ψ (alt f)=rInner Ψ f := by
  unfold alt
  change rInner Ψ (((((Fintype.card (Equiv.Perm (Fin N))):ℝ)⁻¹):ℂ) • ∑ σ, signedPerm σ f) = _
  rw [← Complex.ofReal_inv,inner_real_smul,rInner_sum_right]
  simp_rw [inner_signedPerm Ψ f ha]
  have hp : (Fintype.card (Equiv.Perm (Fin N)):ℝ)  ≠  0 := by
    exact_mod_cast (Fintype.card_pos.ne' : Fintype.card (Equiv.Perm (Fin N)) ≠ 0)
  simp [hp,←mul_assoc]

/- The real inner product satisfies squared Cauchy-Schwarz. -/
lemma rInner_cauchy {A : Type*} [Fintype A] (f g : A → ℂ) :
    (rInner f g)^2 ≤ (∑ a,‖f a‖^2)*(∑ a,‖g a‖^2) := by
  unfold rInner
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _; positivity
  · intro i _; positivity
  · intro i _
    calc
      _ = |(star (f i)*g i).re|^2 := (sq_abs _).symm
      _  ≤  ‖star (f i)*g i‖^2 := by
        exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 (Complex.abs_re_le_norm _)
      _ = _ := by rw [norm_mul,norm_star,mul_pow]

/- Last-row contraction overlap after orthogonal antisymmetrization, and the
    exact lower bound on its squared norm. This is the Cauchy-Schwarz step in
    Aquila's Lemma 8.2, before identifying this norm with the constant Johnson
    eigenspace weight. -/
theorem last_antisym_norm_bound {k R d : ℕ} (Ψ : (Fin (k+R) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ f,‖Ψ f‖^2=1) :
    (purity Ψ)^2  ≤  ∑ f, ‖alt (lastContraction Ψ) f‖^2 := by
  have hh := rInner_cauchy Ψ (alt (lastContraction Ψ))
  rw [overlap_alt Ψ _ ha,overlap_last,hn,one_mul] at hh
  exact hh

end FermionLastContraction
end


/-! Development module FermionSpectralWeights. -/
section
open BigOperators Matrix
namespace FermionSpectralWeights

variable {X J B : Type*} [Fintype X] [DecidableEq X] [Fintype J]

/- For a positive semidefinite Gram matrix and an orthogonal spectral
    projection represented as QᴴQ, the trace pairing is nonnegative. -/
lemma trace_weight_nonneg (G Q : Matrix X X ℝ) (hG : G.PosSemidef) :
    0 ≤ (G*(Qᴴ*Q)).trace := by
  have h := (hG.mul_mul_conjTranspose_same Q).trace_nonneg
  rwa [Matrix.mul_assoc, Matrix.trace_mul_comm Q (G*Qᴴ), Matrix.mul_assoc] at h

/- Abstract spectral-weight step in the Johnson-scheme decomposition: once the
    common spectral projectors and their eigenvalues are known, the PSD Gram
    matrix supplies nonnegative weights independent of the distance b. -/
theorem spectral_weights (G : Matrix X X ℝ) (Q : J → Matrix X X ℝ)
    (A : B → Matrix X X ℝ) (ev : J → B → ℝ) (hG : G.PosSemidef)
    (hA : ∀ b, A b=∑ j, ev j b • ((Q j)ᴴ*Q j)) :
    ∃ u : J → ℝ, (∀ j, 0≤u j) ∧ ∀ b, (G * A b).trace=∑ j,u j*ev j b := by
  refine ⟨fun j=>(G*((Q j)ᴴ*Q j)).trace, fun j=>trace_weight_nonneg G (Q j) hG,?_⟩
  intro b
  rw [hA b,Finset.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_comm]

/- The real part of the Gram matrix of complex tensor amplitudes is PSD.
    We take real and imaginary components as separate real columns. -/
private def realEncoding {Y : Type*} (v : X → Y → ℂ) : Matrix X (Y×Bool) ℝ :=
  fun x p=>if p.2 then (v x p.1).re else (v x p.1).im

theorem real_gram_psd {Y : Type*} [Fintype Y] (v : X → Y → ℂ) :
    (Matrix.of (fun i j=>∑ y, (star (v i y)*v j y).re) : Matrix X X ℝ).PosSemidef := by
  let T := realEncoding v
  have he : (Matrix.of (fun i j=>∑ y, (star (v i y)*v j y).re) : Matrix X X ℝ)=T*Tᴴ := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    simp [T,realEncoding,Complex.mul_re]
  rw [he]
  exact Matrix.posSemidef_self_mul_conjTranspose T

end FermionSpectralWeights
end


/-! Development module JohnsonGenerating. -/
section
open BigOperators
namespace JohnsonGenerating

/-! Pair-difference eigenfunctions for the Johnson scheme. This module proves
 the generating-function identity from the bijective product of Boolean choices;
 coefficient extraction and transfer to a common k-subset universe are separate. -/
private abbrev Config (j r : ℕ) := (Fin j → Bool × Bool) × (Fin r → Bool)

private def bit (b : Bool) : ℕ := if b then 1 else 0
private def lost (s t : Bool) : ℕ := if s && !t then 1 else 0

private def restCount {j r : ℕ} (s : Config j r) : ℕ := ∑ i, bit (s.2 i)
private def size {j r : ℕ} (s : Config j r) : ℕ :=
  (∑ i, (bit (s.1 i).1 + bit (s.1 i).2)) + restCount s

private def distance {j r : ℕ} (s t : Config j r) : ℕ :=
  (∑ i, (lost (s.1 i).1 (t.1 i).1 + lost (s.1 i).2 (t.1 i).2)) +
    ∑ i, lost (s.2 i) (t.2 i)

private def delta {R : Type*} [Ring R] (p : Bool×Bool) : R :=
  (if p.1 then 1 else 0) - (if p.2 then 1 else 0)

private def character {R : Type*} [CommRing R] {j r : ℕ} (s : Config j r) : R :=
  ∏ i, delta (s.1 i)

section Ring
variable {R : Type*} [CommRing R]

private def atom (x z : R) (s t : Bool) : R := if t then x else if s then z else 1
lemma atom_monomial (x z : R) (s t : Bool) : atom x z s t=x^bit t*z^lost s t := by
  cases s <;> cases t <;> simp [atom,bit,lost]

/- A single pair gives a signed factor x(1-z), zero when the fixed pair
 is unoccupied or doubly occupied. -/
lemma pair_sum (x z : R) (s : Bool×Bool) :
    (∑ t : Bool×Bool, (delta t:R)*atom x z s.1 t.1*atom x z s.2 t.2) =
      delta s*x*(1-z) := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> simp [Fintype.sum_prod_type, Fintype.univ_bool,delta,atom] <;> ring

lemma rest_sum (x z : R) (s : Bool) : (∑ t : Bool, atom x z s t)=if s then x+z else 1+x := by
  cases s <;> simp [Fintype.univ_bool,atom,add_comm]

lemma prod_monomials {j r : ℕ} (x z : R) (s t : Config j r) :
    (∏ i, (atom x z (s.1 i).1 (t.1 i).1 * atom x z (s.1 i).2 (t.1 i).2)) *
    (∏ i, atom x z (s.2 i) (t.2 i)) = x^size t*z^distance s t := by
  simp only [atom_monomial, size,distance,restCount]
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, pow_add]
  ring

lemma char_eq_zero_of_unsplit {j r : ℕ} (s : Config j r) (i : Fin j)
    (h : (s.1 i).1=(s.1 i).2) : (character s:R)=0 := by
  unfold character
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  unfold delta
  rw [h,sub_self]

lemma rest_prod {r : ℕ} (x z : R) (s : Fin r → Bool) :
    (∏ i, (if s i then x+z else 1+x)) =
      (x+z)^(∑ i,bit (s i))*(1+x)^(r-∑ i,bit (s i)) := by
  classical
  have hm : ∀ i, (if s i then x+z else 1+x) =
      (x+z)^bit (s i)*(1+x)^bit (!(s i)) := by intro i; cases s i <;> simp [bit]
  have hb : (∑ i,bit (s i)) + (∑ i,bit (!(s i)))=r := by
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin r, (1:ℕ) := by apply Finset.sum_congr rfl; intro i _; cases s i <;> simp [bit]
      _ = r := by simp
  simp_rw [hm,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [show r-(∑ i,bit (s i))=∑ i,bit (!(s i)) by omega]

/- The complete factorization over all Boolean configurations. -/
theorem generating_factor {j r : ℕ} (x z : R) (s : Config j r) :
    (∑ t : Config j r, (character t:R)*x^size t*z^distance s t) =
      (character s:R)*(x*(1-z))^j*(x+z)^restCount s*(1+x)^(r-restCount s) := by
  classical
  calc
    _ = ∑ t : Config j r,
        (∏ i, (delta (t.1 i):R)*atom x z (s.1 i).1 (t.1 i).1*atom x z (s.1 i).2 (t.1 i).2) *
        (∏ i, atom x z (s.2 i) (t.2 i)) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [mul_assoc, ← prod_monomials x z s t]
      unfold character
      simp only [Finset.prod_mul_distrib]
      ring
    _ = (∏ i, ∑ t : Bool×Bool, (delta t:R)*atom x z (s.1 i).1 t.1*atom x z (s.1 i).2 t.2) *
         (∏ i, ∑ t : Bool, atom x z (s.2 i) t) := by
      rw [Fintype.sum_prod_type, Fintype.prod_sum, Fintype.prod_sum,Finset.sum_mul_sum]
    _ = _ := by
      simp_rw [pair_sum,rest_sum,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rw [rest_prod]
      unfold character restCount
      rw [mul_pow]
      ring

/- If the fixed configuration has k particles and m holes, the exponents of
 the residual factors are k-j and m-j, respectively; nonsplit configurations
 vanish automatically. -/
theorem generating_size {j r k m : ℕ} (x z : R) (s : Config j r)
    (hs : size s=k) (hr : 2*j+r=k+m) :
    (∑ t : Config j r, (character t:R)*x^size t*z^distance s t) =
      (character s:R)*(x*(1-z))^j*(x+z)^(k-j)*(1+x)^(m-j) := by
  rw [generating_factor]
  by_cases hall : ∀ i, (s.1 i).1≠(s.1 i).2
  · have hp : (∑ i, (bit (s.1 i).1+bit (s.1 i).2))=j := by
      calc
        _ = ∑ _i : Fin j, (1:ℕ) := by
          apply Finset.sum_congr rfl
          intro i _
          have hh := hall i
          cases ha : (s.1 i).1 <;> cases hb : (s.1 i).2 <;> simp [ha,hb,bit] at hh ⊢
        _ = j := by simp
    unfold size at hs
    rw [hp] at hs
    rw [show restCount s=k-j by omega,show r-(k-j)=m-j by omega]
  · push_neg at hall
    obtain ⟨i,hi⟩ := hall
    rw [char_eq_zero_of_unsplit s i hi]
    ring

end Ring
end JohnsonGenerating
end


/-! Development module JohnsonCoefficients. -/
section
open BigOperators Polynomial
namespace JohnsonGenerating

lemma character_map {R S : Type*} [CommRing R] [CommRing S] {j r : ℕ}
    (f : R →+* S) (t : Config j r) : f (character t : R)=(character t:S) := by
  simp only [character, map_prod, delta,map_sub,apply_ite f,map_one,map_zero]

/- Extract the first coefficient before the final z coefficient. -/
lemma residual_poly (a m : ℕ) :
    (((X + C (X:ℝ[X]))^a*(1+X)^m : (ℝ[X])[X]).coeff a) =
      ∑ t ∈ Finset.range (a+1), (C ((a.choose t:ℝ)*(m.choose t:ℝ)))*X^t := by
  rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro t ht
  have hta : t≤a := by simpa using Finset.mem_range.mp ht
  simp only [Prod.swap,coeff_X_add_C_pow,coeff_one_add_X_pow]
  rw [show a-(a-t)=t by omega,Nat.choose_symm hta]
  simp only [← C_eq_natCast, C_mul]
  ring

/- Coefficient of (1-z)^j times the remaining two-binomial product. -/
private noncomputable def ev (j a m b : ℕ) : ℝ :=
    (((1-X)^j * (∑ t ∈ Finset.range (a+1), C ((a.choose t:ℝ)*(m.choose t:ℝ))*X^t)) : ℝ[X]).coeff b

lemma char_nested {j r : ℕ} (t : Config j r) :
    (character t : (ℝ[X])[X]) = C (C (character t : ℝ)) := by
  symm
  exact character_map ((C : ℝ[X] →+* (ℝ[X])[X]).comp C) t

lemma individual_coeff {j r : ℕ} (s t : Config j r) (k b : ℕ) :
    (((character t : (ℝ[X])[X]) * X^size t*(C (X:ℝ[X]))^distance s t).coeff k).coeff b =
      if size t=k ∧ distance s t=b then (character t:ℝ) else 0 := by
  rw [char_nested,← C_pow,coeff_mul_C,coeff_C_mul_X_pow]
  by_cases h : k=size t
  · rw [if_pos h]
    rw [coeff_C_mul_X_pow]
    simp [h,eq_comm]
  · rw [if_neg h,zero_mul,coeff_zero]
    simp [h,eq_comm]

/- The full generating-function coefficient is the signed sum of all
 configurations of the specified size and distance. No spectral assumption. -/
theorem eigenfunction_config {j r k m : ℕ} (s : Config j r)
    (hs : size s=k) (hr : 2*j+r=k+m) (hj : j≤k) (b : ℕ) :
    (∑ t : Config j r, if size t=k ∧ distance s t=b then (character t:ℝ) else 0) =
      (character s:ℝ)*ev j (k-j) (m-j) b := by
  have h := generating_size (R:=(ℝ[X])[X]) X (C (X:ℝ[X])) s hs hr
  have hh := congrArg (fun p : (ℝ[X])[X] => (p.coeff k).coeff b) h
  simp only [Polynomial.finsetSum_coeff,individual_coeff] at hh
  rw [char_nested] at hh
  have he : (C (C (character s : ℝ)) * (X * (1 - C (X:ℝ[X]))) ^ j *
       (X + C (X:ℝ[X])) ^ (k - j) * (1 + X) ^ (m - j) : (ℝ[X])[X]) =
       X^j * (C (C (character s:ℝ) * (1-X)^j) *
       ((X+C (X:ℝ[X]))^(k-j)*(1+X)^(m-j))) := by
    simp only [map_mul,map_pow,map_sub,map_one,mul_pow]
    ring
  rw [he,coeff_X_pow_mul',if_pos hj,coeff_C_mul,residual_poly,mul_assoc,coeff_C_mul] at hh
  exact hh

end JohnsonGenerating
end


/-! Development module JohnsonVertex. -/
section
open BigOperators Matrix
namespace JohnsonGenerating

private abbrev Word (n : ℕ) := Fin n → Bool

private def wordSize {n : ℕ} (s : Word n) : ℕ := ∑ i,bit (s i)
private def wordDist {n : ℕ} (s t : Word n) : ℕ := ∑ i,lost (s i) (t i)
private abbrev Vertex (n k : ℕ) := {s : Word n // wordSize s=k}

/- The Johnson distance matrix, on k-element subsets encoded as Boolean words. -/
private def A {n k : ℕ} (b : ℕ) : Matrix (Vertex n k) (Vertex n k) ℝ :=
  fun s t=>if wordDist s.1 t.1=b then 1 else 0

lemma distance_balance {n : ℕ} (s t : Word n) : wordDist s t+wordSize t=wordDist t s+wordSize s := by
  unfold wordDist wordSize
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases s i  <;> cases t i  <;> simp [bit,lost]

lemma A_symmetric {n k : ℕ} (b : ℕ) : (A (n:=n) (k:=k) b).IsHermitian := by
  ext s t
  have he := distance_balance s.val t.val
  rw [s.property,t.property] at he
  simp [A,show wordDist s.val t.val=wordDist t.val s.val by omega]

private abbrev Shape (j r : ℕ) := (Fin j × Bool) ⊕ Fin r

private def flatten {j r : ℕ} : Config j r  ≃  (Shape j r → Bool) where
  toFun s := Sum.elim (fun p=>if p.2 then (s.1 p.1).2 else (s.1 p.1).1) s.2
  invFun f := (fun i=>(f (.inl (i,false)),f (.inl (i,true))),fun i=>f (.inr i))
  left_inv s := by rcases s with ⟨p,q⟩; simp
  right_inv f := by funext i; cases i with | inl p => rcases p with ⟨i,b⟩; cases b  <;> rfl | inr i => rfl

private noncomputable def coordEquiv (j r n : ℕ) (hn : 2*j+r=n) : Shape j r  ≃  Fin n :=
  Fintype.equivFinOfCardEq (by simp [Shape]  <;> omega)

private noncomputable def wordEquiv (j r n : ℕ) (hn : 2*j+r=n) : Config j r  ≃  Word n :=
  flatten.trans (Equiv.arrowCongr (coordEquiv j r n hn) (Equiv.refl Bool))

lemma wordSize_equiv {j r n : ℕ} (hn : 2*j+r=n) (s : Config j r) :
    wordSize (wordEquiv j r n hn s)=size s := by
  unfold wordSize
  rw [← Equiv.sum_comp (coordEquiv j r n hn)]
  unfold size restCount
  simp [wordEquiv,flatten,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.univ_bool,add_comm]

lemma wordDist_equiv {j r n : ℕ} (hn : 2*j+r=n) (s t : Config j r) :
    wordDist (wordEquiv j r n hn s) (wordEquiv j r n hn t)=distance s t := by
  unfold wordDist
  rw [← Equiv.sum_comp (coordEquiv j r n hn)]
  unfold distance
  simp [wordEquiv,flatten,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.univ_bool,add_comm]

private noncomputable def v {j k m : ℕ} (hj : j ≤ k) (hm : k ≤ m) : Vertex (k+m) k → ℝ :=
  fun s=>character ((wordEquiv j (k+m-2*j) (k+m) (by omega)).symm s.val)

/- A nonzero pair-difference vector for each j  ≤  k. -/
theorem v_nonzero {j k m : ℕ} (hj : j ≤ k) (hm : k ≤ m) :
    ∃ s, v hj hm s=1 := by
  let r:=k+m-2*j
  let s : Config j r := (fun _=>(true,false),fun i=> decide (i.val < k-j))
  have hr : 2*j+r=k+m := by dsimp [r]; omega
  have hc : restCount s=k-j := by
    have hle : k-j ≤ r := by omega
    unfold restCount s
    simp only [bit,decide_eq_true_eq,Finset.sum_boole]
    -- the initial segment of Fin r has cardinal k-j
    rw [Fin.card_filter_val_lt,Nat.min_eq_right hle]
    rfl
  have hs : size s=k := by
    unfold size
    rw [hc]
    simp [s,bit]  <;> omega
  refine ⟨⟨wordEquiv j r (k+m) hr s, (wordSize_equiv hr s).trans hs⟩,?_⟩
  change (character ((wordEquiv j r (k+m) hr).symm (wordEquiv j r (k+m) hr s)) : ℝ)=1
  rw [Equiv.symm_apply_apply]
  simp [s,character,delta]

/- With the coefficient identity, the pair-difference vectors are simultaneous
 eigenvectors of every distance matrix, on the same fixed vertex universe. -/
theorem v_eigen {j k m : ℕ} (hj : j ≤ k) (hm : k ≤ m) (b : ℕ) :
    (A (n:=k+m) (k:=k) b) *ᵥ v hj hm = ev j (k-j) (m-j) b • v hj hm := by
  classical
  let r:=k+m-2*j
  have hr : 2*j+r=k+m := by dsimp [r]; omega
  let e := wordEquiv j r (k+m) hr
  funext s
  let ss:=e.symm s.val
  have hs : size ss=k := by rw [← wordSize_equiv hr ss]; change wordSize (e ss)=k; simp [ss,s.property]
  change (∑ t : Vertex (k+m) k, (if wordDist s.val t.val=b then 1 else 0)*character (e.symm t.val)) =
    ev j (k-j) (m-j) b*character ss
  have H := eigenfunction_config ss hs hr hj b
  have H' : (∑ t : Config j r, if size t=k ∧ distance ss t=b then (character t:ℝ) else 0) =
      ∑ t : Word (k+m), if wordSize t=k ∧ wordDist s.val t=b then character (e.symm t) else 0 := by
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro t _
    have hd := wordDist_equiv hr ss t
    change wordDist (e ss) (e t)=_ at hd
    rw [show e ss=s.val by simp [ss]] at hd
    rw [wordSize_equiv hr t,hd,e.symm_apply_apply]
  rw [H'] at H
  rw [mul_comm (ev j (k-j) (m-j) b),← H]
  simp only [ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_subtype (p:=fun t : Word (k+m)=>wordSize t=k) (Finset.univ.filter (fun t : Word (k+m)=>wordSize t=k)) (by simp) (fun t=>if wordDist s.val t=b then (character (e.symm t):ℝ) else 0),Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : wordSize t=k  <;> simp [ht]

end JohnsonGenerating

end


/-! Development module JohnsonEigenvalues. -/
section
open BigOperators Polynomial
namespace JohnsonGenerating

lemma coeff_one_sub_X_pow (j t : ℕ) : (((1-X)^j : ℝ[X]).coeff t)=(-1:ℝ)^t*(j.choose t:ℝ) := by
  have h : (1-X:ℝ[X])= -(X+C (-1)) := by simp  <;> ring
  rw [h,neg_pow,show (-1:ℝ[X])=C (-1) by simp,← C_pow,coeff_C_mul,coeff_X_add_C_pow]
  by_cases ht : t  ≤  j
  · have he : (-1:ℝ)^j * (-1:ℝ)^(j-t)=(-1:ℝ)^t := by
      rw [← pow_add,show j+(j-t)=t+2*(j-t) by omega,pow_add,pow_mul]
      norm_num
    rw [← mul_assoc,he]
  · rw [Nat.choose_eq_zero_of_lt (by omega : j < t)]; simp

lemma residual_coeff (a m b : ℕ) :
    (∑ t ∈ Finset.range (a+1), (C ((a.choose t:ℝ)*(m.choose t:ℝ)))*X^t : ℝ[X]).coeff b =
      (a.choose b:ℝ)*(m.choose b:ℝ) := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hb : b  ≤  a
  · rw [Finset.sum_eq_single b]
    · simp
    · intro i _ hi; rw [if_neg (Ne.symm hi)]
    · intro hn; exfalso; exact hn (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega : a < b),Nat.cast_zero,zero_mul]
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (by have := Finset.mem_range.mp hi; omega)]

/- The exact Johnson distance eigenvalue, with no interpolation assumptions. -/
theorem ev_formula (j a m b : ℕ) : ev j a m b =
    ∑ t ∈ Finset.range (b+1), (-1:ℝ)^t*(j.choose t:ℝ)*(a.choose (b-t):ℝ)*(m.choose (b-t):ℝ) := by
  unfold ev
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro t _
  rw [coeff_one_sub_X_pow,residual_coeff]
  ring

lemma ev_one (j a m : ℕ) : ev j a m 1 = (a:ℝ)*m-j := by
  rw [ev_formula]
  simp [Finset.sum_range_succ,Nat.choose_one_right]  <;> ring

/- The k+1 adjacency eigenvalues are pairwise distinct for k  ≤  m. -/
theorem adjacency_ev_injective (k m : ℕ) (hk : k  ≤  m) :
    Function.Injective (fun j : Fin (k+1)=>ev j.val (k-j.val) (m-j.val) 1) := by
  intro i j h
  simp only [ev_one] at h
  apply Fin.ext
  by_contra hn
  have H (a b : Fin (k+1)) (hab : a.val < b.val) :
      ev a.val (k-a.val) (m-a.val) 1 > ev b.val (k-b.val) (m-b.val) 1 := by
    rw [ev_one,ev_one]
    have ha : ((k-b.val:ℕ):ℝ)  ≤  ((k-a.val:ℕ):ℝ) := by exact_mod_cast (show k-b.val ≤ k-a.val by omega)
    have hb : ((m-b.val:ℕ):ℝ)  ≤  ((m-a.val:ℕ):ℝ) := by exact_mod_cast (show m-b.val ≤ m-a.val by omega)
    have hp : ((k-b.val:ℕ):ℝ)*((m-b.val:ℕ):ℝ)  ≤  ((k-a.val:ℕ):ℝ)*((m-a.val:ℕ):ℝ) :=
      mul_le_mul ha hb (by positivity) (by positivity)
    have hc : (a.val:ℝ) < b.val := by exact_mod_cast hab
    linarith
  rcases lt_or_gt_of_ne hn with hij|hji
  · have hh:=H i j hij; simp only [ev_one] at hh; linarith
  · have hh:=H j i hji; simp only [ev_one] at hh; linarith

end JohnsonGenerating
end


/-! Development module JohnsonAbstractAlgebra. -/
section
open BigOperators Matrix Polynomial
namespace JohnsonAbstractAlgebra

variable {X J B : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

/- Polynomials in a matrix act on its eigenvectors by scalar evaluation. -/
lemma aeval_mulVec (T : Matrix X X ℝ) (v : X → ℝ) (l : ℝ) (p : ℝ[X])
    (h : T *ᵥ v=l • v) : (aeval T p) *ᵥ v=p.eval l • v := by
  have hh : Matrix.toLinAlgEquiv' T v=l • v := by simpa [Matrix.toLinAlgEquiv'_apply] using h
  have hh' := Module.End.aeval_apply_of_mem_apply_eq_smul (p:=p) hh
  rw [aeval_algHom_apply Matrix.toLinAlgEquiv' T p,Matrix.toLinAlgEquiv'_apply] at hh'
  exact hh' 

/- Evaluation at the distinguished coordinate of a common eigenvector. -/
private noncomputable def sample (S : Subalgebra ℝ (Matrix X X ℝ)) (v : J → X → ℝ) (x : J → X) :
    S →ₗ[ℝ] (J → ℝ) where
  toFun M i := ((M.val) *ᵥ v i) (x i)
  map_add' M N := by funext i; simp [Matrix.add_mulVec]
  map_smul' c M := by funext i; simp [Matrix.smul_mulVec]

/- A symmetric matrix subalgebra of dimension at most |J| with |J| distinct
 adjacency eigenvalues has simultaneous spectral projectors. This isolates the
 linear-algebraic portion of the Johnson scheme argument. -/
theorem spectral_projectors (S : Subalgebra ℝ (Matrix X X ℝ))
    (dim : Module.finrank ℝ S ≤ Fintype.card J) (T : S) (M : B → S)
    (v : J → X → ℝ) (x : J → X) (l : J → ℝ) (ev : J → B → ℝ)
    (hnorm : ∀ j, v j (x j)=1) (hl : Function.Injective l)
    (hT : ∀ j, T.val *ᵥ v j=l j • v j)
    (hM : ∀ b j,(M b).val *ᵥ v j=ev j b • v j)
    (hsym : ∀ N : S, N.val.IsHermitian) :
    ∃ Q : J → Matrix X X ℝ, ∀ b, (M b).val=∑ j, ev j b • ((Q j)ᴴ*Q j) := by
  classical
  let E := sample S v x
  have hp (p : ℝ[X]) (i : J) : E (aeval T p) i=p.eval (l i) := by
    change (((aeval T p : S):Matrix X X ℝ) *ᵥ v i) (x i)=_
    rw [aeval_subalgebra_coe,aeval_mulVec T.val (v i) (l i) p (hT i)]
    simp [hnorm]
  have hsurj : Function.Surjective E := by
    intro z
    refine ⟨aeval T (Lagrange.interpolate Finset.univ l z),?_⟩
    funext i
    rw [hp,Lagrange.eval_interpolate_at_node _ hl.injOn (Finset.mem_univ i)]
  have hr := E.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,Module.finrank_fintype_fun_eq_card] at hr
  have hker : Module.finrank ℝ E.ker=0 := by omega
  have hinj : Function.Injective E := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)
  let P (j : J) : S := aeval T (Lagrange.interpolate Finset.univ l (fun i=>if i=j then 1 else 0))
  have hP (i j : J) : (P j).val *ᵥ v i=(if i=j then (1:ℝ) else 0) • v i := by
    unfold P
    rw [aeval_subalgebra_coe,aeval_mulVec T.val (v i) (l i) _ (hT i),Lagrange.eval_interpolate_at_node _ hl.injOn (Finset.mem_univ i)]
  have hEP (i j : J) : E (P j) i=if i=j then 1 else 0 := by
    change ((P j).val *ᵥ v i) (x i)=_
    rw [hP]
    simp [hnorm]
  have hidem (j : J) : P j*P j=P j := by
    apply hinj
    funext i
    change (((P j).val * (P j).val) *ᵥ v i) (x i)=_
    rw [← Matrix.mulVec_mulVec,hP,hEP]
    by_cases h : i=j <;> simp [h,hP,hnorm]
  have hsum (b : B) : M b=∑ j, ev j b • P j := by
    apply hinj
    funext i
    have hEM : E (M b) i=ev i b := by
      change ((M b).val *ᵥ v i) (x i)=_
      rw [hM]
      simp [hnorm]
    rw [hEM,map_sum]
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hEP,mul_ite,mul_one,mul_zero]
    symm
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  refine ⟨fun j=>(P j).val,fun b=>?_⟩
  have hc (j : J) : (P j).valᴴ*(P j).val=(P j).val := by
    rw [(hsym (P j)).eq]
    exact congrArg Subtype.val (hidem j)
  simp_rw [hc]
  exact_mod_cast hsum b

end JohnsonAbstractAlgebra
end


/-! Development module JohnsonRadial. -/
section
open BigOperators Matrix
namespace JohnsonGenerating

/- Four fiber counts determine the orbit of a pair of Boolean words. -/
private def joint {n : ℕ} (s t : Word n) (a b : Bool) : ℕ :=
  ∑ i, if s i=a ∧ t i=b then 1 else 0

lemma joint_tf {n : ℕ} (s t : Word n) : joint s t true false=wordDist s t := by
  unfold joint wordDist
  apply Finset.sum_congr rfl
  intro i _
  cases s i <;> cases t i <;> simp [lost]
lemma joint_left {n : ℕ} (s t : Word n) :
    joint s t true true+joint s t true false=wordSize s := by
  unfold joint wordSize
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases s i <;> cases t i <;> simp [bit]
lemma joint_right {n : ℕ} (s t : Word n) :
    joint s t true true+joint s t false true=wordSize t := by
  unfold joint wordSize
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases s i <;> cases t i <;> simp [bit]
lemma joint_total {n : ℕ} (s t : Word n) :
    joint s t true true+joint s t true false+joint s t false true+joint s t false false=n := by
  unfold joint
  simp only [← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, (1:ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      cases s i <;> cases t i <;> simp
    _ = n := by simp

lemma joint_card {n : ℕ} (s t : Word n) (p : Bool×Bool) :
    Fintype.card {i : Fin n // (s i,t i)=p}=joint s t p.1 p.2 := by
  rw [Fintype.card_of_subtype (Finset.univ.filter (fun i : Fin n=>(s i,t i)=p)) (by simp)]
  unfold joint
  rw [Finset.sum_boole]
  congr 1
  ext i
  simp [Prod.ext_iff]

/- Equal sizes and equal directed distance imply simultaneous permutation
 equivalence of the two ordered words. -/
theorem pair_align {n : ℕ} (s t s' t' : Word n)
    (hs : wordSize s=wordSize s') (ht : wordSize t=wordSize t')
    (hd : wordDist s t=wordDist s' t') :
    ∃ π : Equiv.Perm (Fin n), s' ∘ π=s ∧ t' ∘ π=t := by
  have he : ∀ a b, joint s t a b=joint s' t' a b := by
    have h1 := joint_tf s t; have h1' := joint_tf s' t'
    have h2 := joint_left s t; have h2' := joint_left s' t'
    have h3 := joint_right s t; have h3' := joint_right s' t'
    have h4 := joint_total s t; have h4' := joint_total s' t'
    intro a b
    cases a <;> cases b <;> omega
  let e (p : Bool×Bool) : {i : Fin n // (s i,t i)=p} ≃ {i : Fin n // (s' i,t' i)=p} :=
    Fintype.equivOfCardEq (by rw [joint_card,joint_card,he])
  refine ⟨Equiv.ofFiberEquiv e,?_,?_⟩
  · funext i
    exact congrArg Prod.fst (Equiv.ofFiberEquiv_map e i)
  · funext i
    exact congrArg Prod.snd (Equiv.ofFiberEquiv_map e i)

lemma wordSize_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Word n) :
    wordSize (s ∘ π)=wordSize s := Equiv.sum_comp π (fun i=>bit (s i))
lemma wordDist_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (s t : Word n) :
    wordDist (s ∘ π) (t ∘ π)=wordDist s t := Equiv.sum_comp π (fun i=>lost (s i) (t i))

private def permVertex {n k : ℕ} (π : Equiv.Perm (Fin n)) : Vertex n k ≃ Vertex n k where
  toFun s := ⟨s.val ∘ π,(wordSize_perm π s.val).trans s.property⟩
  invFun s := ⟨s.val ∘ π.symm,(wordSize_perm π.symm s.val).trans s.property⟩
  left_inv s := by apply Subtype.ext; funext i; simp [Function.comp_apply]
  right_inv s := by apply Subtype.ext; funext i; simp [Function.comp_apply]

lemma wordDist_le_size {n : ℕ} (s t : Word n) : wordDist s t≤wordSize s := by
  unfold wordDist wordSize
  apply Finset.sum_le_sum
  intro i _
  cases s i <;> cases t i <;> simp [bit,lost]
lemma wordDist_self {n : ℕ} (s : Word n) : wordDist s s=0 := by
  unfold wordDist
  apply Finset.sum_eq_zero
  intro i _
  cases s i <;> simp [lost]
lemma zero_dist_iff {n k : ℕ} (s t : Vertex n k) : wordDist s.val t.val=0 ↔ s=t := by
  constructor
  · intro h
    have hbal := distance_balance s.val t.val
    rw [s.property,t.property,h] at hbal
    have h' : wordDist t.val s.val=0 := by omega
    have hz : ∀ i, lost (s.val i) (t.val i)=0 := by
      intro i; unfold wordDist at h
      exact (Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_of_eq h)))
    have hz' : ∀ i, lost (t.val i) (s.val i)=0 := by
      intro i; unfold wordDist at h'
      exact (Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_of_eq h')))
    apply Subtype.ext
    funext i
    have ha:=hz i; have hb:=hz' i
    cases hsi : s.val i <;> cases hti : t.val i <;> simp [hsi,hti,lost] at ha hb ⊢
  · rintro rfl; exact wordDist_self _

/- Invariant matrices are precisely those depending only on distance. -/
private def Radial {n k : ℕ} (G : Matrix (Vertex n k) (Vertex n k) ℝ) : Prop :=
  ∀ s t s' t', wordDist s.val t.val=wordDist s'.val t'.val → G s t=G s' t'

lemma radial_A {n k : ℕ} (b : ℕ) : Radial (A (n:=n) (k:=k) b) := by
  intro s t s' t' h; simp [A,h]
lemma radial_one {n k : ℕ} : Radial (1 : Matrix (Vertex n k) (Vertex n k) ℝ) := by
  intro s t s' t' h
  simp only [Matrix.one_apply,← zero_dist_iff, h]
lemma radial_zero {n k : ℕ} : Radial (0 : Matrix (Vertex n k) (Vertex n k) ℝ) := by
  intro s t s' t' h; rfl
lemma Radial.add {n k : ℕ} {G H : Matrix (Vertex n k) (Vertex n k) ℝ}
    (hG : Radial G) (hH : Radial H) : Radial (G+H) := by
  intro s t s' t' h; simp [hG s t s' t' h,hH s t s' t' h]
lemma Radial.smul {n k : ℕ} {G : Matrix (Vertex n k) (Vertex n k) ℝ}
    (hG : Radial G) (a : ℝ) : Radial (a • G) := by
  intro s t s' t' h; simp [hG s t s' t' h]

/- The exact closure of the Johnson distance algebra, without requiring any
 explicit intersection-number formulas. -/
theorem Radial.mul {n k : ℕ} {G H : Matrix (Vertex n k) (Vertex n k) ℝ}
    (hG : Radial G) (hH : Radial H) : Radial (G*H) := by
  intro s t s' t' h
  obtain ⟨π,hs,ht⟩ := pair_align s.val t.val s'.val t'.val (s.property.trans s'.property.symm) (t.property.trans t'.property.symm) h
  let p := permVertex (k:=k) π
  have hps : p s'=s := Subtype.ext hs
  have hpt : p t'=t := Subtype.ext ht
  calc
    (G*H) s t = ∑ u, G s (p u)*H (p u) t := (Equiv.sum_comp p (fun u=>G s u*H u t)).symm
    _ = ∑ u, G s' u*H u t' := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← hps,← hpt,hG (p s') (p u) s' u (wordDist_perm π s'.val u.val),hH (p u) (p t') u t' (wordDist_perm π u.val t'.val)]
    _ = (G*H) s' t' := rfl

end JohnsonGenerating
end


/-! Development module JohnsonRadialAlgebra. -/
section
open BigOperators Matrix
namespace JohnsonGenerating

/- Johnson distance matrices generate a subalgebra of symmetric matrices. -/
private def radialAlg (n k : ℕ) : Subalgebra ℝ (Matrix (Vertex n k) (Vertex n k) ℝ) where
  carrier := {G | Radial G}
  add_mem' := fun hx hy=>hx.add hy
  zero_mem' := radial_zero
  one_mem' := radial_one
  mul_mem' := fun hx hy=>hx.mul hy
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact radial_one.smul r

private def radialA (n k b : ℕ) : radialAlg n k := ⟨A b,radial_A b⟩

theorem radial_hermitian {n k : ℕ} (M : radialAlg n k) : M.val.IsHermitian := by
  ext s t
  have hh := distance_balance s.val t.val
  rw [s.property,t.property] at hh
  have he : wordDist s.val t.val=wordDist t.val s.val := by omega
  simp only [Matrix.conjTranspose_apply,star_trivial]
  exact M.property t s s t he.symm

private noncomputable def radialCoeff {n k : ℕ} (M : radialAlg n k) (b : Fin (k+1)) : ℝ :=
  if h : ∃ s t : Vertex n k, wordDist s.val t.val=b.val then M.val (Classical.choose h) (Classical.choose (Classical.choose_spec h)) else 0

lemma radialCoeff_apply {n k : ℕ} (M : radialAlg n k) (s t : Vertex n k) (b : Fin (k+1))
    (h : wordDist s.val t.val=b.val) : radialCoeff M b=M.val s t := by
  have he : ∃ s t : Vertex n k, wordDist s.val t.val=b.val := ⟨s,t,h⟩
  unfold radialCoeff
  rw [dif_pos he]
  exact M.property _ _ s t ((Classical.choose_spec (Classical.choose_spec he)).trans h.symm)

/- Every radial matrix is a linear combination of the k+1 distance matrices. -/
theorem radial_span {n k : ℕ} (M : radialAlg n k) :
    Fintype.linearCombination ℝ (fun b : Fin (k+1)=>radialA n k b.val) (radialCoeff M)=M := by
  classical
  rw [Fintype.linearCombination_apply]
  apply Subtype.ext
  ext s t
  have hle : wordDist s.val t.val ≤ k := (wordDist_le_size s.val t.val).trans (Nat.le_of_eq s.property)
  let b : Fin (k+1) := ⟨wordDist s.val t.val,by omega⟩
  change ((radialAlg n k).val (∑ i : Fin (k+1), radialCoeff M i • radialA n k i.val : radialAlg n k)) s t=M.val s t
  rw [map_sum]
  have he : ∀ i : Fin (k+1), (radialAlg n k).val (radialCoeff M i • radialA n k i.val) = radialCoeff M i • A i.val := by intro i; rfl
  simp_rw [he,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,A]
  rw [Finset.sum_eq_single b]
  · rw [if_pos rfl,mul_one,radialCoeff_apply M s t b rfl]
  · intro i _ hi
    have he : wordDist s.val t.val≠i.val := by intro h; apply hi; apply Fin.ext; exact h.symm
    rw [if_neg he,mul_zero]
  · simp

theorem radial_finrank (n k : ℕ) : Module.finrank ℝ (radialAlg n k) ≤ Fintype.card (Fin (k+1)) := by
  have hsurj : Function.Surjective (Fintype.linearCombination ℝ (fun b : Fin (k+1)=>radialA n k b.val)) :=
    fun M=>⟨radialCoeff M,radial_span M⟩
  have h:=LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa using h

end JohnsonGenerating
end


/-! Development module JohnsonProjectors. -/
section
open BigOperators Matrix
namespace JohnsonGenerating

/- Complete spectral decomposition of the Johnson distance matrices, with
 exactly the pair-difference eigenvalues given by ev_formula. -/
theorem johnson_projectors (k m : ℕ) (hk : k ≤ m) :
    ∃ Q : Fin (k+1) → Matrix (Vertex (k+m) k) (Vertex (k+m) k) ℝ,
    ∀ b : ℕ, A b=∑ j, ev j.val (k-j.val) (m-j.val) b • ((Q j)ᴴ*Q j) := by
  classical
  let vv (j : Fin (k+1)) : Vertex (k+m) k → ℝ := v (Nat.le_of_lt_succ j.isLt) hk
  have hv (j : Fin (k+1)) : ∃ s, vv j s=1 := v_nonzero (Nat.le_of_lt_succ j.isLt) hk
  let x (j : Fin (k+1)) := Classical.choose (hv j)
  have hx (j : Fin (k+1)) : vv j (x j)=1 := Classical.choose_spec (hv j)
  let l (j : Fin (k+1)) := ev j.val (k-j.val) (m-j.val) 1
  let E (j : Fin (k+1)) (b : ℕ) := ev j.val (k-j.val) (m-j.val) b
  have hM (b : ℕ) (j : Fin (k+1)) : (radialA (k+m) k b).val *ᵥ vv j=E j b • vv j :=
    v_eigen (Nat.le_of_lt_succ j.isLt) hk b
  exact JohnsonAbstractAlgebra.spectral_projectors (radialAlg (k+m) k) (radial_finrank (k+m) k)
    (radialA (k+m) k 1) (radialA (k+m) k) vv x l E hx
    (adjacency_ev_injective k m hk) (hM 1) hM radial_hermitian

/- A PSD Gram matrix has nonnegative spectral weights for every distance
 matrix. This holds without assuming the Gram matrix itself radial. -/
theorem johnson_weights (k m : ℕ) (hk : k ≤ m)
    (G : Matrix (Vertex (k+m) k) (Vertex (k+m) k) ℝ) (hG : G.PosSemidef) :
    ∃ u : Fin (k+1) → ℝ, (∀ j,0 ≤ u j) ∧
    ∀ b : ℕ, (G*A b).trace=∑ j,u j*ev j.val (k-j.val) (m-j.val) b := by
  obtain ⟨Q,hQ⟩ := johnson_projectors k m hk
  exact FermionSpectralWeights.spectral_weights G Q A (fun j b=>ev j.val (k-j.val) (m-j.val) b) hG hQ

/- Aquila's signed coefficient equals the Johnson distance eigenvalue after
 reversing j=k-i and incorporating the permutation sign (-1)^b. -/
theorem sign_ev (k a : ℕ) (c i b : Fin (k+1)) :
    (-1:ℝ)^b.val * ev (k-i.val) i.val (a-c.val+i.val) b.val=(AquilaGeneral.V k a c i b:ℝ) := by
  rw [ev_formula,Finset.mul_sum]
  let f (r : ℕ) : ℝ := (-1:ℝ)^r*(i.val.choose r:ℝ)*((a-c.val+i.val).choose r:ℝ)*((k-i.val).choose (b.val-r):ℝ)
  have he : (∑ t ∈ Finset.range (b.val+1), (-1:ℝ)^b.val * ((-1:ℝ)^t*((k-i.val).choose t:ℝ)*(i.val.choose (b.val-t):ℝ)*((a-c.val+i.val).choose (b.val-t):ℝ))) =
      ∑ r ∈ Finset.range (b.val+1), f r := by
    rw [← Finset.sum_range_reflect (fun t=>(-1:ℝ)^b.val * ((-1:ℝ)^t*((k-i.val).choose t:ℝ)*(i.val.choose (b.val-t):ℝ)*((a-c.val+i.val).choose (b.val-t):ℝ))) (b.val+1)]
    apply Finset.sum_congr rfl
    intro r hr
    have hr' : r ≤ b.val := by simpa using Finset.mem_range.mp hr
    rw [show b.val+1-1-r=b.val-r by omega, show b.val-(b.val-r)=r by omega]
    have hsign : (-1:ℝ)^b.val*(-1:ℝ)^(b.val-r)=(-1:ℝ)^r := by
      rw [← pow_add,show b.val+(b.val-r)=r+2*(b.val-r) by omega,pow_add,pow_mul]
      norm_num
    unfold f
    calc
      _ = ((-1:ℝ)^b.val*(-1:ℝ)^(b.val-r))*((i.val.choose r:ℝ)*((a-c.val+i.val).choose r:ℝ)*((k-i.val).choose (b.val-r):ℝ)) := by ring
      _ = _ := by rw [hsign]; ring
  rw [he]
  have hfilter : (Finset.range (k+1)).filter (fun r=>r ≤ b.val)=Finset.range (b.val+1) := by
    have hb:=b.isLt
    ext r; simp; omega
  rw [← hfilter,Finset.sum_filter]
  unfold AquilaGeneral.V
  push_cast
  change (∑ r ∈ Finset.range (k+1), if r ≤ b.val then f r else 0)=∑ r : Fin (k+1), if r.val ≤ b.val then f r.val else 0
  exact (Fin.sum_univ_eq_sum_range (fun r=>if r ≤ b.val then f r else 0) (n:=k+1)).symm

end JohnsonGenerating
end


/-! Development module JohnsonSignedOrbit. -/
section
open BigOperators Matrix
namespace JohnsonGenerating

variable {n d : ℕ} {Y : Type*}

private abbrev Tensor (n d : ℕ) (Y : Type*) := ((Fin n → Fin d) × Y) → ℂ

/- Signed coordinate permutation. The inverse in the tensor argument makes
 this the compatible right action for Boolean subset relabeling. -/
private def signedAct (π : Equiv.Perm (Fin n)) (F : Tensor n d Y) : Tensor n d Y :=
  fun w=>(Equiv.Perm.sign π:ℤ)*F (w.1 ∘ π.symm,w.2)

lemma signedAct_mul (π σ : Equiv.Perm (Fin n)) (F : Tensor n d Y) :
    signedAct σ (signedAct π F)=signedAct (π*σ) F := by
  funext w
  have he : (w.1 ∘ σ.symm) ∘ π.symm=w.1 ∘ (π*σ).symm := by
    funext i
    rfl
  unfold signedAct
  rw [he,Equiv.Perm.sign_mul]
  push_cast
  ring

lemma signedAct_one (F : Tensor n d Y) : signedAct (1:Equiv.Perm (Fin n)) F=F := by
  funext w
  rcases w with ⟨u,y⟩
  simp [signedAct,show (1:Equiv.Perm (Fin n)).symm=1 from rfl,Equiv.Perm.one_def]

/- Separate antisymmetry is exactly signed invariance under the stabilizer of
 a base partition. The signed orbit therefore depends only on the subset. -/
lemma signedAct_independent (F : Tensor n d Y) {k : ℕ} (base : Vertex n k)
    (hF : ∀ π : Equiv.Perm (Fin n), base.val ∘ π=base.val → signedAct π F=F)
    (π σ : Equiv.Perm (Fin n)) (h : base.val ∘ π=base.val ∘ σ) : signedAct π F=signedAct σ F := by
  have hst : base.val ∘ (π*σ⁻¹)=base.val := by
    funext i
    calc
      _ = (base.val ∘ π) (σ.symm i) := rfl
      _ = (base.val ∘ σ) (σ.symm i) := congrFun h _
      _ = base.val i := by simp [Function.comp_apply]
  have ha := congrArg (signedAct σ) (hF (π*σ⁻¹) hst)
  rwa [signedAct_mul,inv_mul_cancel_right] at ha

private noncomputable def choosePerm {k : ℕ} (base s : Vertex n k) : Equiv.Perm (Fin n) :=
  Classical.choose (pair_align s.val s.val base.val base.val (s.property.trans base.property.symm)
    (s.property.trans base.property.symm) (by rw [wordDist_self,wordDist_self]))
lemma choosePerm_spec {k : ℕ} (base s : Vertex n k) : base.val ∘ choosePerm base s=s.val :=
  (Classical.choose_spec (pair_align s.val s.val base.val base.val (s.property.trans base.property.symm)
    (s.property.trans base.property.symm) (by rw [wordDist_self,wordDist_self]))).1

private noncomputable def orbit {k : ℕ} (base : Vertex n k) (F : Tensor n d Y) (s : Vertex n k) : Tensor n d Y :=
  signedAct (choosePerm base s) F

theorem orbit_base {k : ℕ} (base : Vertex n k) (F : Tensor n d Y)
    (hF : ∀ π : Equiv.Perm (Fin n), base.val ∘ π=base.val → signedAct π F=F) : orbit base F base=F :=
  hF _ (choosePerm_spec base base)

theorem orbit_perm {k : ℕ} (base : Vertex n k) (F : Tensor n d Y)
    (hF : ∀ π : Equiv.Perm (Fin n), base.val ∘ π=base.val → signedAct π F=F)
    (π : Equiv.Perm (Fin n)) (s : Vertex n k) :
    orbit base F (permVertex π s)=signedAct π (orbit base F s) := by
  unfold orbit
  rw [signedAct_mul]
  apply signedAct_independent F base hF
  rw [choosePerm_spec]
  funext i
  change s.val (π i)=base.val (choosePerm base s (π i))
  exact (congrFun (choosePerm_spec base s) (π i)).symm

variable [Fintype Y]

private noncomputable def realInner (F G : Tensor n d Y) : ℝ := ∑ w, (star (F w)*G w).re

lemma signedAct_inner (π : Equiv.Perm (Fin n)) (F G : Tensor n d Y) :
    realInner (signedAct π F) (signedAct π G)=realInner F G := by
  let e : ((Fin n→Fin d)×Y) ≃ ((Fin n→Fin d)×Y) :=
    (Equiv.arrowCongr π (Equiv.refl (Fin d))).prodCongr (Equiv.refl Y)
  unfold realInner
  rw [← Equiv.sum_comp e (fun w=>(star (F w)*G w).re)]
  apply Finset.sum_congr rfl
  intro w _
  change (star (signedAct π F w)*signedAct π G w).re=(star (F (w.1∘π.symm,w.2))*G (w.1∘π.symm,w.2)).re
  unfold signedAct
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hp|hp <;> simp [hp]

private noncomputable def gram {k : ℕ} (base : Vertex n k) (F : Tensor n d Y) : Matrix (Vertex n k) (Vertex n k) ℝ :=
  fun s t=>realInner (orbit base F s) (orbit base F t)

theorem gram_psd {k : ℕ} (base : Vertex n k) (F : Tensor n d Y) : (gram base F).PosSemidef :=
  FermionSpectralWeights.real_gram_psd (orbit base F)

/- Every separately alternating tensor gives a PSD Gram matrix in the Johnson
 distance algebra, with no chosen representative ambiguity. -/
theorem gram_radial {k : ℕ} (base : Vertex n k) (F : Tensor n d Y)
    (hF : ∀ π : Equiv.Perm (Fin n), base.val ∘ π=base.val → signedAct π F=F) : Radial (gram base F) := by
  intro s t s' t' hd
  obtain ⟨π,hs,ht⟩ := pair_align s.val t.val s'.val t'.val (s.property.trans s'.property.symm)
    (t.property.trans t'.property.symm) hd
  have hps : permVertex π s'=s := Subtype.ext hs
  have hpt : permVertex π t'=t := Subtype.ext ht
  unfold gram
  rw [← hps,← hpt,orbit_perm base F hF,orbit_perm base F hF,signedAct_inner]

end JohnsonGenerating
end


/-! Development module JohnsonTrace. -/
section
open BigOperators Matrix
namespace JohnsonGenerating

@[simp] lemma v_zero {k m : ℕ} (hk : k ≤ m) (s : Vertex (k+m) k) :
    v (j:=0) (Nat.zero_le k) hk s=1 := by simp [v,character]

lemma ev_zero (a m b : ℕ) : ev 0 a m b=(a.choose b:ℝ)*(m.choose b:ℝ) := by
  rw [ev_formula,Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi),Nat.cast_zero,mul_zero,zero_mul,zero_mul]
  · simp

/- Valency of the b-th Johnson distance graph follows from the constant
 eigenfunction j=0, avoiding a second cardinality enumeration. -/
theorem row_sum (k m b : ℕ) (hk : k ≤ m) (s : Vertex (k+m) k) :
    (∑ t : Vertex (k+m) k, A b s t)=(k.choose b:ℝ)*(m.choose b:ℝ) := by
  have hh := congrFun (v_eigen (j:=0) (Nat.zero_le k) hk b) s
  simpa [Matrix.mulVec,dotProduct,ev_zero] using hh

/- A radial Gram entry is converted into its distance-matrix trace pairing by
 the number of vertices and the valency. -/
theorem trace_valency {k m : ℕ} (hk : k ≤ m) (b : ℕ)
    (G : Matrix (Vertex (k+m) k) (Vertex (k+m) k) ℝ) (hG : Radial G)
    (s0 t0 : Vertex (k+m) k) (hd : wordDist s0.val t0.val=b) :
    (G*A b).trace=(Fintype.card (Vertex (k+m) k):ℝ)*(k.choose b:ℝ)*(m.choose b:ℝ)*G s0 t0 := by
  classical
  unfold Matrix.trace
  calc
    _ = ∑ s : Vertex (k+m) k, ∑ t : Vertex (k+m) k, G s0 t0*A b s t := by
      apply Finset.sum_congr rfl
      intro s _
      change (G*A b : Matrix (Vertex (k+m) k) (Vertex (k+m) k) ℝ) s s = _
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro t _
      have he := distance_balance s.val t.val
      rw [s.property,t.property] at he
      have he' : wordDist s.val t.val=wordDist t.val s.val := by omega
      by_cases ht : wordDist s.val t.val=b
      · have hg:=hG s t s0 t0 (ht.trans hd.symm)
        simp [A,hg,ht,← he']
      · simp [A,ht,← he']
    _ = _ := by
      simp_rw [← Finset.mul_sum,row_sum k m b hk]
      simp [mul_assoc,mul_comm,mul_left_comm]

/- In the physical contraction problem the order of Johnson eigenvalues is
 reversed. For every PSD Gram matrix, the exact signed coefficient expansion
 (with a common nonnegative row multiplier) exists. -/
theorem signed_weights (k a : ℕ) (c : Fin (k+1)) (hk : k ≤ a)
    (G : Matrix (Vertex (k+(k+a-c.val)) k) (Vertex (k+(k+a-c.val)) k) ℝ) (hG : G.PosSemidef)
    (scale : ℝ) (hscale : 0 ≤ scale) :
    ∃ u : Fin (k+1) → ℝ, (∀ i,0 ≤ u i) ∧ ∀ b : Fin (k+1),
      scale*(-1:ℝ)^b.val*(G*A b.val).trace=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ) := by
  have hc:=c.isLt
  have hm : k ≤ k+a-c.val := by omega
  obtain ⟨w,hw,h⟩ := johnson_weights k (k+a-c.val) hm G hG
  let u (i : Fin (k+1)) := scale*w (Fin.rev i)
  refine ⟨u,?_,?_⟩
  · intro i; exact mul_nonneg hscale (hw _)
  intro b
  rw [h,Finset.mul_sum,← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro i _
  have hi:=i.isLt
  have hrev : (Fin.rev i).val=k-i.val := by simp [Fin.rev]
  have he : ev (Fin.rev i).val (k-(Fin.rev i).val) (k+a-c.val-(Fin.rev i).val) b.val =
      ev (k-i.val) i.val (a-c.val+i.val) b.val := by
    rw [hrev,show k-(k-i.val)=i.val by omega,show k+a-c.val-(k-i.val)=a-c.val+i.val by omega]
  change scale*(-1:ℝ)^b.val*(w (Fin.rev i)*ev (Fin.rev i).val (k-(Fin.rev i).val) (k+a-c.val-(Fin.rev i).val) b.val)=u i*(AquilaGeneral.V k a c i b:ℝ)
  rw [he,← sign_ev]
  unfold u
  ring

end JohnsonGenerating
end


/-! Development module JohnsonConstantWeight. -/
section
open BigOperators Matrix
namespace JohnsonGenerating

private abbrev JMatrix (n k : ℕ) := Matrix (Vertex n k) (Vertex n k) ℝ

private def allOnes (n k : ℕ) : JMatrix n k := fun _ _=>1

lemma distance_partition (n k : ℕ) : (∑ b : Fin (k+1), A b.val : JMatrix n k)=allOnes n k := by
  classical
  ext s t
  rw [Matrix.sum_apply]
  have hd : wordDist s.val t.val ≤ k := (wordDist_le_size s.val t.val).trans (Nat.le_of_eq s.property)
  let d : Fin (k+1) := ⟨wordDist s.val t.val,by omega⟩
  rw [Finset.sum_eq_single d]
  · simp [A,d,allOnes]
  · intro i _ hi
    have he : wordDist s.val t.val ≠ i.val := by intro h; apply hi; apply Fin.ext; exact h.symm
    simp [A,he]
  · simp

lemma sum_eigen_eq_sum_v {j k m : ℕ} (hj : j ≤ k) (hm : k ≤ m) :
    (∑ b : Fin (k+1),ev j (k-j) (m-j) b.val)=∑ s : Vertex (k+m) k,v hj hm s := by
  classical
  obtain ⟨s,hs⟩:=v_nonzero hj hm
  calc
    _ = ∑ b : Fin (k+1), (A b.val *ᵥ v hj hm) s := by
      apply Finset.sum_congr rfl
      intro b _
      rw [v_eigen hj hm]
      simp [hs]
    _ = ((∑ b : Fin (k+1), A b.val) *ᵥ v hj hm) s := by rw [sum_mulVec,Finset.sum_apply]
    _ = _ := by simp [distance_partition,allOnes,Matrix.mulVec,dotProduct]

lemma sum_v_eq_zero {j k m : ℕ} (hj : j ≤ k) (hm : k ≤ m) (hj0 : j ≠ 0) :
    (∑ s : Vertex (k+m) k,v hj hm s)=0 := by
  let jj : Fin (k+1) := ⟨j,by omega⟩
  have hinj := adjacency_ev_injective k m hm
  have hdistinct : ev j (k-j) (m-j) 1 ≠ (k:ℝ)*m := by
    intro h
    have he : ev jj.val (k-jj.val) (m-jj.val) 1=ev (0:Fin (k+1)).val (k-(0:Fin (k+1)).val) (m-(0:Fin (k+1)).val) 1 := by simpa [jj,ev_one,ev_zero] using h
    exact hj0 (congrArg Fin.val (hinj he))
  have hsum : ev j (k-j) (m-j) 1*(∑ s : Vertex (k+m) k,v hj hm s) =
      ((k:ℝ)*m)*(∑ s : Vertex (k+m) k,v hj hm s) := by
    calc
      _ = ∑ s : Vertex (k+m) k,(A 1 *ᵥ v hj hm) s := by rw [v_eigen hj hm]; simp [Finset.mul_sum]
      _ = ∑ t : Vertex (k+m) k, (∑ s : Vertex (k+m) k,A 1 s t)*v hj hm t := by
        simp_rw [Matrix.mulVec,dotProduct,Finset.sum_mul]
        rw [Finset.sum_comm]
      _ = _ := by
        have hc (t : Vertex (k+m) k) : (∑ s : Vertex (k+m) k,A 1 s t)=(k:ℝ)*m := by
          have he := row_sum k m 1 hm t
          rw [Nat.choose_one_right,Nat.choose_one_right] at he
          rw [← he]
          apply Finset.sum_congr rfl
          intro s _
          have hbal:=distance_balance s.val t.val
          rw [s.property,t.property] at hbal
          simp [A,show wordDist s.val t.val=wordDist t.val s.val by omega]
        simp_rw [hc,Finset.mul_sum]
  have hz : (ev j (k-j) (m-j) 1-(k:ℝ)*m)*(∑ s : Vertex (k+m) k,v hj hm s)=0 := by rw [sub_mul,hsum,sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hdistinct)

/- The constant eigenspace is the only one with nonzero sum of eigenvalues
 over all distance classes. -/
theorem sum_eigen (k m : ℕ) (hm : k ≤ m) (j : Fin (k+1)) :
    (∑ b : Fin (k+1),ev j.val (k-j.val) (m-j.val) b.val)=
      if j.val=0 then (Fintype.card (Vertex (k+m) k):ℝ) else 0 := by
  have hj : j.val ≤ k := Nat.le_of_lt_succ j.isLt
  rw [sum_eigen_eq_sum_v hj hm]
  by_cases h0 : j.val=0
  · rw [if_pos h0]
    have he : j=0 := Fin.ext h0
    subst j
    simp
  · rw [if_neg h0,sum_v_eq_zero hj hm h0]

lemma sum_signedV (k a : ℕ) (c i : Fin (k+1)) (hk : k ≤ a) :
    (∑ b : Fin (k+1),(-1:ℝ)^b.val*(AquilaGeneral.V k a c i b:ℝ)) =
      if k-i.val=0 then (Fintype.card (Vertex (k+(k+a-c.val)) k):ℝ) else 0 := by
  have hi:=i.isLt; have hc:=c.isLt
  have hm : k ≤ k+a-c.val := by omega
  let j : Fin (k+1):=⟨k-i.val,by omega⟩
  have h := sum_eigen k (k+a-c.val) hm j
  change (∑ b : Fin (k+1),ev (k-i.val) (k-(k-i.val)) (k+a-c.val-(k-i.val)) b.val)=_ at h
  rw [show k-(k-i.val)=i.val by omega,show k+a-c.val-(k-i.val)=a-c.val+i.val by omega] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro b _
  rw [← sign_ev,← mul_assoc,← pow_add,show b.val+b.val=2*b.val by omega,pow_mul]
  norm_num

/- The last coefficient is fixed by the total Gram sum, independently of
 which nonnegative weight witness was chosen. -/
theorem constant_weight_identity (k a : ℕ) (c : Fin (k+1)) (hk : k ≤ a)
    (G : JMatrix (k+(k+a-c.val)) k) (scale : ℝ) (u : Fin (k+1)→ℝ)
    (h : ∀ b : Fin (k+1), scale*(-1:ℝ)^b.val*(G*A b.val).trace=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ)) :
    scale*(G*allOnes (k+(k+a-c.val)) k).trace =
      u (Fin.last k)*(Fintype.card (Vertex (k+(k+a-c.val)) k):ℝ) := by
  have hh (b : Fin (k+1)) : scale*(G*A b.val).trace=∑ i,u i*((-1:ℝ)^b.val*(AquilaGeneral.V k a c i b:ℝ)) := by
    have H := congrArg (fun x : ℝ=>(-1:ℝ)^b.val*x) (h b)
    have hsgn : (-1:ℝ)^b.val*(-1:ℝ)^b.val=1 := by rw [← pow_add,show b.val+b.val=2*b.val by omega,pow_mul]; norm_num
    simp only [Finset.mul_sum] at H
    calc
      _ = scale*((-1:ℝ)^b.val*(-1:ℝ)^b.val)*(G*A b.val).trace := by rw [hsgn,mul_one]
      _ = (-1:ℝ)^b.val*(scale*(-1:ℝ)^b.val*(G*A b.val).trace) := by ring
      _ = _ := by rw [H]; apply Finset.sum_congr rfl; intro i _; ring
  rw [← distance_partition,Finset.mul_sum,Matrix.trace_sum,Finset.mul_sum]
  simp_rw [hh]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,sum_signedV k a c _ hk]
  rw [Finset.sum_eq_single (Fin.last k)]
  · simp
  · intro i _ hi
    have he : k-i.val ≠ 0 := by intro hz; apply hi; apply Fin.ext; simp; have := i.isLt; omega
    rw [if_neg he,mul_zero]
  · simp

end JohnsonGenerating
end


/-! Development module FermionBlocks. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace JohnsonGenerating

/- Canonical base subset of the first k coordinates. -/
private def baseVertex (k m : ℕ) : Vertex (k+m) k :=
  ⟨fun i=>decide (i.val < k),by
    unfold wordSize
    simp only [bit,decide_eq_true_eq,Finset.sum_boole]
    rw [Fin.card_filter_val_lt,Nat.min_eq_right (by omega)]
    rfl⟩

private def blockPerm {k m : ℕ} (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (k+m)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ τ)

lemma block_left {k m : ℕ} (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) (i : Fin k) :
    blockPerm σ τ (Fin.castAdd m i)=Fin.castAdd m (σ i) := by
  simp [blockPerm,Equiv.permCongr_apply,Equiv.sumCongr_apply]
lemma block_right {k m : ℕ} (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    blockPerm σ τ (Fin.natAdd k i)=Fin.natAdd k (τ i) := by
  simp [blockPerm,Equiv.permCongr_apply,Equiv.sumCongr_apply]
lemma block_sign {k m : ℕ} (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (blockPerm σ τ)=Equiv.Perm.sign σ*Equiv.Perm.sign τ := by
  simp [blockPerm, Equiv.Perm.sign_permCongr,Equiv.Perm.sign_sumCongr]

/- A permutation stabilizing the base subset is exactly a pair of independent
 block permutations. -/
theorem base_stabilizer {k m : ℕ} (π : Equiv.Perm (Fin (k+m)))
    (h : (baseVertex k m).val ∘ π=(baseVertex k m).val) :
    ∃ σ : Equiv.Perm (Fin k), ∃ τ : Equiv.Perm (Fin m), π=blockPerm σ τ := by
  let e : Fin k ⊕ Fin m ≃ Fin (k+m) := finSumFinEquiv
  let p := e.symm.permCongr π
  have hp : Set.MapsTo p (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨i,rfl⟩
    rcases he : p (Sum.inl i) with j|j
    · exact ⟨j,rfl⟩
    · have h1 : e (p (Sum.inl i))=π (e (Sum.inl i)) := by simp [p,Equiv.permCongr_apply]
      rw [he] at h1
      have h2 := congrFun h (e (Sum.inl i))
      change (baseVertex k m).val (π (e (Sum.inl i)))=(baseVertex k m).val (e (Sum.inl i)) at h2
      rw [← h1] at h2
      simp [baseVertex,e] at h2
  obtain ⟨⟨σ,τ⟩,he⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hp
  rw [Equiv.Perm.sumCongrHom_apply] at he
  refine ⟨σ,τ,?_⟩
  change π=e.permCongr (Equiv.sumCongr σ τ)
  change Equiv.sumCongr σ τ=p at he
  rw [he]
  exact (e.permCongr.apply_symm_apply π).symm

lemma append_comp_block {k m d : ℕ} (I : Fin k → Fin d) (J : Fin m → Fin d)
    (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) :
    Fin.append (I∘σ) (J∘τ)=Fin.append I J ∘ blockPerm σ τ := by
  funext i
  refine Fin.addCases (fun x=>?_) (fun x=>?_) i
  · simp [Function.comp_apply,block_left]
  · simp [Function.comp_apply,block_right]

lemma append_antisym {k m d : ℕ} (Ψ : (Fin (k+m)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (I : Fin k → Fin d) (J : Fin m → Fin d) (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) :
    Ψ (Fin.append (I∘σ) (J∘τ))=(Equiv.Perm.sign σ:ℤ)*(Equiv.Perm.sign τ:ℤ)*Ψ (Fin.append I J) := by
  rw [append_comp_block,ha (blockPerm σ τ),block_sign]
  push_cast
  ring

/- The same identity transported across an arithmetically equal total length. -/
lemma append_cast_antisym {k m N d : ℕ} (h : k+m=N) (Ψ : (Fin N→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (I : Fin k → Fin d) (J : Fin m → Fin d) (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) :
    Ψ (Fin.append (I∘σ) (J∘τ) ∘ finCongr h.symm)=
      (Equiv.Perm.sign σ:ℤ)*(Equiv.Perm.sign τ:ℤ)*Ψ (Fin.append I J ∘ finCongr h.symm) := by
  subst N
  simpa using append_antisym Ψ ha I J σ τ

end JohnsonGenerating
end


/-! Development module JohnsonExchange. -/
section
open BigOperators Matrix
namespace JohnsonGenerating

private abbrev ExchangeShape (k m b : ℕ) := (Fin (k-b) ⊕ Fin b) ⊕ (Fin b ⊕ Fin (m-b))

private def exchangeShapeFun {k m b : ℕ} : ExchangeShape k m b → ExchangeShape k m b
  | .inl (.inl x) => .inl (.inl x)
  | .inl (.inr y) => .inr (.inl y)
  | .inr (.inl z) => .inl (.inr z)
  | .inr (.inr w) => .inr (.inr w)

lemma exchangeShape_inv {k m b : ℕ} (x : ExchangeShape k m b) : exchangeShapeFun (exchangeShapeFun x)=x := by
  rcases x with (x|x)|(x|x) <;> rfl

private def exchangeShapePerm (k m b : ℕ) : Equiv.Perm (ExchangeShape k m b) :=
  ⟨exchangeShapeFun,exchangeShapeFun,exchangeShape_inv,exchangeShape_inv⟩

lemma exchangeShape_sign (k m b : ℕ) : Equiv.Perm.sign (exchangeShapePerm k m b)=(-1)^b := by
  classical
  let p:=exchangeShapePerm k m b
  have hp : p^2=1 := by
    ext x
    rw [pow_two]
    exact exchangeShape_inv x
  have hcard : Fintype.card (Function.fixedPoints p)=(k-b)+(m-b) := by
    rw [Fintype.card_of_subtype (Finset.univ.filter (fun x : ExchangeShape k m b=>p x=x)) (by simp [Function.fixedPoints,Function.IsFixedPt])]
    rw [Finset.card_filter]
    simp only [Fintype.sum_sum_type]
    simp [p,exchangeShapePerm,exchangeShapeFun]
  rw [Equiv.Perm.sign_of_pow_two_eq_one hp,hcard]
  have he : Fintype.card (ExchangeShape k m b)=k-b+b+(b+(m-b)) := by simp
  rw [he,show (k-b+b+(b+(m-b))-(k-b+(m-b)))/2=b by omega]

/- Coordinate bijection that preserves X,Y and Z,W as contiguous blocks. -/
private def exchangeEquiv (k m b : ℕ) (hk : b ≤ k) (hm : b ≤ m) : ExchangeShape k m b ≃ Fin (k+m) :=
  (Equiv.sumCongr (finSumFinEquiv.trans (finCongr (by omega : k-b+b=k)))
    (finSumFinEquiv.trans (finCongr (by omega : b+(m-b)=m)))).trans finSumFinEquiv

private def exchange (k m b : ℕ) (hk : b ≤ k) (hm : b ≤ m) : Equiv.Perm (Fin (k+m)) :=
  (exchangeEquiv k m b hk hm).permCongr (exchangeShapePerm k m b)

lemma exchange_sign (k m b : ℕ) (hk : b ≤ k) (hm : b ≤ m) :
    Equiv.Perm.sign (exchange k m b hk hm)=(-1)^b := by
  rw [exchange,Equiv.Perm.sign_permCongr,exchangeShape_sign]
lemma exchange_symm (k m b : ℕ) (hk : b ≤ k) (hm : b ≤ m) :
    (exchange k m b hk hm).symm=exchange k m b hk hm := by
  apply (exchangeEquiv k m b hk hm).symm.permCongr.injective
  rfl

lemma exchange_base_left (k m b : ℕ) (hk : b ≤ k) (hm : b ≤ m) (x : Fin (k-b) ⊕ Fin b) :
    (baseVertex k m).val (exchangeEquiv k m b hk hm (Sum.inl x))=true := by
  unfold exchangeEquiv baseVertex
  simp
  have hval := (finSumFinEquiv x : Fin (k-b+b)).isLt
  omega
lemma exchange_base_right (k m b : ℕ) (hk : b ≤ k) (hm : b ≤ m) (x : Fin b ⊕ Fin (m-b)) :
    (baseVertex k m).val (exchangeEquiv k m b hk hm (Sum.inr x))=false := by
  unfold exchangeEquiv baseVertex
  simp

lemma exchange_distance (k m b : ℕ) (hk : b ≤ k) (hm : b ≤ m) :
    wordDist (baseVertex k m).val (permVertex (exchange k m b hk hm) (baseVertex k m)).val=b := by
  unfold wordDist
  rw [← Equiv.sum_comp (exchangeEquiv k m b hk hm)]
  simp only [Fintype.sum_sum_type]
  have he (x : ExchangeShape k m b) : exchange k m b hk hm (exchangeEquiv k m b hk hm x)=
      exchangeEquiv k m b hk hm (exchangeShapeFun x) := by simp [exchange,Equiv.permCongr_apply,exchangeShapePerm]
  simp only [permVertex,Equiv.coe_fn_mk,Function.comp_apply,he,exchangeShapeFun]
  simp [exchange_base_left,exchange_base_right,lost]

variable {n d : ℕ} {Y : Type*} [Fintype Y]
lemma realInner_mul_real (F G : Tensor n d Y) (q : ℝ) :
    realInner F (fun w=>(q:ℂ)*G w)=q*realInner F G := by
  unfold realInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  simp [Complex.mul_re,Complex.mul_im]
  ring

/- The radial Gram entry at an explicit b-exchange is exactly the swap
 expectation multiplied by the permutation sign. -/
theorem exchange_gram {k m d : ℕ} (b : ℕ) (hk : b ≤ k) (hm : b ≤ m)
    (F : Tensor (k+m) d Y)
    (hF : ∀ π : Equiv.Perm (Fin (k+m)), (baseVertex k m).val ∘ π=(baseVertex k m).val → signedAct π F=F) :
    gram (baseVertex k m) F (baseVertex k m) (permVertex (exchange k m b hk hm) (baseVertex k m)) =
      (-1:ℝ)^b*realInner F (fun w=>F (w.1∘exchange k m b hk hm,w.2)) := by
  unfold gram
  rw [orbit_perm _ _ hF,orbit_base _ _ hF]
  unfold signedAct
  rw [exchange_sign,exchange_symm]
  push_cast
  have hc : (-1:ℂ)^b=((-1:ℝ)^b:ℝ) := by push_cast; rfl
  rw [hc,realInner_mul_real]

end JohnsonGenerating
end


/-! Development module FermionTriple. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace JohnsonGenerating

/- Three-copy contraction with the common A word moved to the end of the
 first and third amplitudes. The remaining two groups of free fermion indices
 have lengths k and n-c; L is a spectator group of length k-c. The ordering
 differs from Aquila §8 by an overall sign independent of the free words. -/
private def triple {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (c : ℕ) (hc : c ≤ k) :
    Tensor (k+(k+a-c)) d (Fin (k-c)→Fin d) := fun w=>
  ∑ A : Fin a → Fin d, ∑ B : Fin c → Fin d,
    Ψ (Fin.append (w.1 ∘ Fin.castAdd (k+a-c)) A) *
    Ψ (Fin.append B (w.1 ∘ Fin.natAdd k) ∘ finCongr (by omega : k+a=c+(k+a-c))) *
    star (Ψ (Fin.append (Fin.append B w.2 ∘ finCongr (by omega : k=c+(k-c))) A))

/- Relabeling either free group of the contraction changes only the
 associated fermionic sign. -/
theorem triple_block {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (c : ℕ) (hc : c ≤ k) (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin (k+a-c)))
    (w : (Fin (k+(k+a-c))→Fin d)×(Fin (k-c)→Fin d)) :
    triple Ψ c hc (w.1 ∘ blockPerm σ τ,w.2)=
      (Equiv.Perm.sign σ:ℤ)*(Equiv.Perm.sign τ:ℤ)*triple Ψ c hc w := by
  have hi : (w.1 ∘ blockPerm σ τ) ∘ Fin.castAdd (k+a-c)=(w.1 ∘ Fin.castAdd (k+a-c))∘σ := by
    funext i; simp [Function.comp_apply,block_left]
  have hj : (w.1 ∘ blockPerm σ τ) ∘ Fin.natAdd k=(w.1 ∘ Fin.natAdd k)∘τ := by
    funext i; simp [Function.comp_apply,block_right]
  unfold triple
  simp only [hi,hj,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  have hσ := append_antisym Ψ ha (w.1 ∘ Fin.castAdd (k+a-c)) A σ (1:Equiv.Perm (Fin a))
  have hτ := append_cast_antisym (by omega : c+(k+a-c)=k+a) Ψ ha B (w.1 ∘ Fin.natAdd k) (1:Equiv.Perm (Fin c)) τ
  simp only [Equiv.Perm.coe_one,Function.comp_id,Equiv.Perm.sign_one,Int.cast_one,mul_one,one_mul] at hσ hτ
  norm_num [Units.val_one] at hσ hτ
  rw [hσ,hτ]
  ring

/- The actual physical three-copy tensor obeys the stabilizer hypothesis used
 in the abstract signed Johnson orbit construction. -/
theorem triple_stabilizer {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (c : ℕ) (hc : c ≤ k) (π : Equiv.Perm (Fin (k+(k+a-c))))
    (h : (baseVertex k (k+a-c)).val ∘ π=(baseVertex k (k+a-c)).val) :
    signedAct π (triple Ψ c hc)=triple Ψ c hc := by
  have hst : (baseVertex k (k+a-c)).val ∘ π.symm=(baseVertex k (k+a-c)).val := by
    funext i
    have hh := congrFun h (π.symm i)
    simpa [Function.comp_apply] using hh.symm
  obtain ⟨σ,τ,hπ⟩ := base_stabilizer π.symm hst
  funext w
  unfold signedAct
  rw [hπ,triple_block Ψ ha c hc σ τ]
  have hs : Equiv.Perm.sign π=Equiv.Perm.sign σ*Equiv.Perm.sign τ := by
    have hh := congrArg Equiv.Perm.sign hπ
    rw [Equiv.Perm.sign_symm,block_sign] at hh
    exact hh
  have hsc := congrArg (fun u : ℤˣ=>((u:ℤ):ℂ)) hs
  push_cast at hsc
  rw [← hsc]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1|h1 <;> simp [h1]

/- Physical triple-contraction Gram matrix: positive semidefinite and radial,
 proved for all cuts c and finite orbital dimensions. -/
theorem triple_gram {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (c : ℕ) (hc : c ≤ k) :
    let G := gram (baseVertex k (k+a-c)) (triple Ψ c hc)
    G.PosSemidef ∧ Radial G := by
  dsimp only
  exact ⟨gram_psd _ _,gram_radial _ _ (triple_stabilizer Ψ ha c hc)⟩

end JohnsonGenerating
end


/-! Development module FermionPhysicalWeights. -/
section
open BigOperators Matrix
open OMA.S_fermionic_k_body_purity_slater_maximal
namespace JohnsonGenerating

/- Exact physical swap expectation with the binomial multiplier of Aquila
 equation (8.1). The separately defined nine-word network has the same
 mathematical contraction, but their formal identification is a later step. -/
private noncomputable def physicalM {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ)
    (hk : k ≤ a) (c b : Fin (k+1)) : ℝ :=
  let F := triple Ψ c.val (Nat.le_of_lt_succ c.isLt)
  let π:=exchange k (k+a-c.val) b.val (Nat.le_of_lt_succ b.isLt) (by have := c.isLt; have := b.isLt; omega)
  (FermionNetworkScale.scale (k+a) k c.val b.val:ℝ)*realInner F (fun w=>F (w.1∘π,w.2))

/- Exact nonnegative coefficient weights for the physical swap expectation
 for every c, at all orbital dimensions and cuts. -/
theorem physical_weights_trace {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (hk : k ≤ a) (c : Fin (k+1)) :
    ∃ u : Fin (k+1)→ℝ, (∀ i,0 ≤ u i) ∧
      (∀ b : Fin (k+1), (((k+a).choose k:ℝ)^2*(k.choose c.val:ℝ)*((k+a).choose c.val:ℝ)/(Fintype.card (Vertex (k+(k+a-c.val)) k):ℝ))*(-1:ℝ)^b.val*(gram (baseVertex k (k+a-c.val)) (triple Ψ c.val (Nat.le_of_lt_succ c.isLt))*A b.val).trace=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ)) ∧
      (∀ b : Fin (k+1),physicalM Ψ hk c b=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ)) := by
  let m:=k+a-c.val
  have hc : c.val ≤ k := Nat.le_of_lt_succ c.isLt
  have hm : k ≤ m := by dsimp [m]; omega
  let base := baseVertex k m
  let F := triple Ψ c.val hc
  let G:=gram base F
  let Nc : ℝ := ((k+a).choose k:ℝ)^2*(k.choose c.val:ℝ)*((k+a).choose c.val:ℝ)
  let Nv : ℝ := Fintype.card (Vertex (k+m) k)
  letI : Nonempty (Vertex (k+m) k) := ⟨base⟩
  have hNv : 0 < Nv := by dsimp [Nv]; exact_mod_cast Fintype.card_pos
  have hNc : 0 ≤ Nc := by dsimp [Nc]; positivity
  have hF := triple_stabilizer Ψ ha c.val hc
  have hG := triple_gram Ψ ha c.val hc
  obtain ⟨u,hu,hw⟩ := signed_weights k a c hk G hG.1 (Nc/Nv) (div_nonneg hNc hNv.le)
  refine ⟨u,hu,hw,fun b=>?_⟩
  have hb : b.val ≤ k := Nat.le_of_lt_succ b.isLt
  have hb' : b.val ≤ m := hb.trans hm
  let π := exchange k m b.val hb hb'
  have hd : wordDist base.val (permVertex π base).val=b.val := exchange_distance k m b.val hb hb'
  have ht := trace_valency hm b.val G hG.2 base (permVertex π base) hd
  have hg := exchange_gram b.val hb hb' F hF
  rw [← hw b,ht]
  change physicalM Ψ hk c b = Nc/Nv*(-1:ℝ)^b.val*(Nv*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*gram (baseVertex k m) F (baseVertex k m) (permVertex π (baseVertex k m)))
  rw [hg]
  have hsign : (-1:ℝ)^b.val*(-1:ℝ)^b.val=1 := by rw [← pow_add,show b.val+b.val=2*b.val by omega,pow_mul]; norm_num
  unfold physicalM FermionNetworkScale.scale
  push_cast
  change ((k+a).choose k:ℝ)^2*(k.choose c.val:ℝ)*((k+a).choose c.val:ℝ)*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*realInner F (fun w=>F (w.1∘π,w.2)) = _
  have he : Nc/Nv*(-1:ℝ)^b.val*(Nv*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*((-1:ℝ)^b.val*realInner F (fun w=>F (w.1∘π,w.2)))) =
      Nc*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*realInner F (fun w=>F (w.1∘π,w.2)) := by
    calc
      _ = (Nc/Nv*Nv)*((-1:ℝ)^b.val*(-1:ℝ)^b.val)*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*realInner F (fun w=>F (w.1∘π,w.2)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hNv.ne',hsign,mul_one]
  rw [he]

theorem physical_weights {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (hk : k ≤ a) (c : Fin (k+1)) :
    ∃ u : Fin (k+1)→ℝ, (∀ i,0 ≤ u i) ∧ ∀ b : Fin (k+1), physicalM Ψ hk c b=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ) := by
  obtain ⟨u,hu,_,hw⟩:=physical_weights_trace Ψ ha hk c
  exact ⟨u,hu,hw⟩

end JohnsonGenerating
end


/-! Development module FermionGramMean. -/
section
open BigOperators Matrix
open FermionPauli FermionLastContraction
namespace JohnsonGenerating

variable {n k d : ℕ} {Y : Type*} [Fintype Y]

set_option maxHeartbeats 1000000 in
private noncomputable def orbitSum (base : Vertex n k) (F : Tensor n d Y) : Tensor n d Y := ∑ s : Vertex n k, orbit base F s

set_option maxHeartbeats 1000000 in
lemma realInner_sum_right {J : Type*} [Fintype J] (F : Tensor n d Y) (G : J→Tensor n d Y) :
    realInner F (∑ j,G j)=∑ j,realInner F (G j) := by
  change rInner F (∑ j,G j)=∑ j,rInner F (G j)
  exact rInner_sum_right F G
set_option maxHeartbeats 1000000 in
lemma realInner_sum_left {J : Type*} [Fintype J] (F : J→Tensor n d Y) (G : Tensor n d Y) :
    realInner (∑ j,F j) G=∑ j,realInner (F j) G := by
  change rInner (∑ j,F j) G=∑ j,rInner (F j) G
  exact rInner_sum_left G F

/- Trace against the all-ones matrix is the squared norm of the sum of the
 signed orbit vectors. -/
set_option maxHeartbeats 1000000 in
theorem gram_trace_allOnes (base : Vertex n k) (F : Tensor n d Y) :
    (gram base F*allOnes n k).trace=realInner (orbitSum base F) (orbitSum base F) := by
  unfold orbitSum
  rw [realInner_sum_left]
  simp_rw [realInner_sum_right]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro s _
  change (gram base F * allOnes n k : JMatrix n k) s s = _
  rw [Matrix.mul_apply]
  simp [gram,allOnes]

set_option maxHeartbeats 1000000 in
lemma orbit_overlap (base : Vertex n k) (F Ψ : Tensor n d Y)
    (ha : ∀ π : Equiv.Perm (Fin n),signedAct π Ψ=Ψ) :
    realInner Ψ (orbitSum base F)=(Fintype.card (Vertex n k):ℝ)*realInner Ψ F := by
  unfold orbitSum
  rw [realInner_sum_right]
  have he (s : Vertex n k) : realInner Ψ (orbit base F s)=realInner Ψ F := by
    unfold orbit
    calc
      _ = realInner (signedAct (choosePerm base s) Ψ) (signedAct (choosePerm base s) F) := by rw [ha]
      _ = _ := signedAct_inner _ _ _
  simp_rw [he]
  simp

/- The last-row constant weight bound can use overlap against any unit
 completely antisymmetric tensor; no coset-average enumeration is necessary. -/
set_option maxHeartbeats 1000000 in
theorem gram_mean_bound (base : Vertex n k) (F Ψ : Tensor n d Y)
    (ha : ∀ π : Equiv.Perm (Fin n),signedAct π Ψ=Ψ)
    (hn : ∑ w,‖Ψ w‖^2=1) :
    (Fintype.card (Vertex n k):ℝ)^2*(realInner Ψ F)^2 ≤ (gram base F*allOnes n k).trace := by
  rw [gram_trace_allOnes]
  have h := rInner_cauchy Ψ (orbitSum base F)
  change (realInner Ψ (orbitSum base F))^2 ≤ (∑ w,‖Ψ w‖^2)*(∑ w,‖orbitSum base F w‖^2) at h
  rw [orbit_overlap base F Ψ ha,hn,one_mul,mul_pow] at h
  change _ ≤ rInner (orbitSum base F) (orbitSum base F)
  rw [rInner_self]
  exact h

/- The constant weight is at least N_c times the squared normalized overlap,
 when the trace expansion is scaled by N_c divided by the vertex count. -/
set_option maxHeartbeats 1000000 in
theorem last_weight_from_overlap {k a d : ℕ} {Y : Type*} [Fintype Y]
    (c : Fin (k+1)) (hk : k ≤ a) (base : Vertex (k+(k+a-c.val)) k)
    (F Ψ : Tensor (k+(k+a-c.val)) d Y)
    (ha : ∀ π : Equiv.Perm (Fin (k+(k+a-c.val))),signedAct π Ψ=Ψ)
    (hn : ∑ w,‖Ψ w‖^2=1) (Nc : ℝ) (hNc : 0 ≤ Nc)
    (u : Fin (k+1)→ℝ)
    (hw : ∀ b : Fin (k+1),
       (Nc/(Fintype.card (Vertex (k+(k+a-c.val)) k):ℝ))*(-1:ℝ)^b.val*(gram base F*A b.val).trace=
         ∑ i,u i*(AquilaGeneral.V k a c i b:ℝ)) :
    Nc*(realInner Ψ F)^2 ≤ u (Fin.last k) := by
  let C : ℝ := Fintype.card (Vertex (k+(k+a-c.val)) k)
  letI : Nonempty (Vertex (k+(k+a-c.val)) k) := ⟨base⟩
  have hC : 0 < C := by dsimp [C]; exact_mod_cast Fintype.card_pos
  have h1 := gram_mean_bound base F Ψ ha hn
  change C^2*(realInner Ψ F)^2 ≤ _ at h1
  have h2 := constant_weight_identity k a c hk (gram base F) (Nc/C) u hw
  change Nc/C*(gram base F*allOnes _ _).trace =u (Fin.last k)*C at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (div_nonneg hNc hC.le)
  rw [h2] at h3
  apply (mul_le_mul_iff_left₀ hC).mp
  calc
    _ = Nc/C*(C^2*(realInner Ψ F)^2) := by field_simp <;> ring
    _ ≤ _ := h3

end JohnsonGenerating
end


/-! Development module FermionTripleEndpoints. -/
section
open BigOperators Matrix
open OMA.S_fermionic_k_body_purity_slater_maximal FermionPauli FermionComplement
namespace JohnsonGenerating

lemma append_zero_cast {n d : ℕ} (B : Fin 0→Fin d) (J : Fin n→Fin d) :
    Fin.append B J ∘ finCongr (Nat.zero_add n).symm=J := by
  rw [Fin.append_left_nil _ _ rfl]
  funext i
  rfl

/- The zero-th triple contraction is the vectorized reduced density matrix
 times the original state. -/
theorem triple_zero_eq {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ)
    (w : (Fin (k+(k+a))→Fin d)×(Fin k→Fin d)) :
    triple Ψ 0 (Nat.zero_le k) w=rdm Ψ (w.1 ∘ Fin.castAdd (k+a)) w.2 * Ψ (w.1 ∘ Fin.natAdd k) := by
  unfold triple
  simp_rw [append_zero_cast]
  simp [Fintype.card_fun]
  unfold rdm
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change _ = _
  simp only [starRingEnd_apply]
  ring

theorem triple_zero_norm {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ)
    (hn : ∑ w,‖Ψ w‖^2=1) :
    (∑ w, ‖triple Ψ 0 (Nat.zero_le k) w‖^2)=purity Ψ := by
  let e := (Fin.appendEquiv (α:=Fin d) k (k+a)).prodCongr (Equiv.refl (Fin k→Fin d))
  have he := Equiv.sum_comp e (fun w : (Fin (k+(k+a))→Fin d)×(Fin k→Fin d)=>‖triple Ψ 0 (Nat.zero_le k) w‖^2)
  change (∑ w : (Fin (k+(k+a))→Fin d)×(Fin k→Fin d), ‖triple Ψ 0 (Nat.zero_le k) w‖^2)=purity Ψ
  rw [← he]
  simp only [triple_zero_eq,Fintype.sum_prod_type,e,Equiv.prodCongr_apply,Fin.appendEquiv_apply,Equiv.refl_apply]
  unfold purity
  apply Finset.sum_congr rfl
  intro I _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro L _
  have hI (J : Fin (k+a)→Fin d) : Fin.append I J ∘ Fin.castAdd (k+a)=I := by funext i; simp [Function.comp_apply]
  have hJ (J : Fin (k+a)→Fin d) : Fin.append I J ∘ Fin.natAdd k=J := by funext i; simp [Function.comp_apply]
  change (∑ J : Fin (k+a)→Fin d, ‖rdm Ψ (Fin.append I J ∘ Fin.castAdd (k+a)) L * Ψ (Fin.append I J ∘ Fin.natAdd k)‖^2)=‖rdm Ψ I L‖^2
  simp_rw [hI,hJ,norm_mul,mul_pow,← Finset.mul_sum,hn,mul_one]

lemma gram_trace_norm {n k d : ℕ} {Y : Type*} [Fintype Y] (base : Vertex n k) (F : Tensor n d Y) :
    (gram base F).trace=(Fintype.card (Vertex n k):ℝ)*realInner F F := by
  unfold Matrix.trace
  have he (s : Vertex n k) : (gram base F).diag s=realInner F F := by
    change realInner (orbit base F s) (orbit base F s)=_
    unfold orbit
    exact signedAct_inner _ _ _
  simp_rw [he]
  simp

lemma distance_zero_one (n k : ℕ) : (A 0 : JMatrix n k)=1 := by
  ext s t
  simp [A,Matrix.one_apply,zero_dist_iff]

lemma V_zero (k a : ℕ) (c i : Fin (k+1)) : AquilaGeneral.V k a c i 0=1 := by
  unfold AquilaGeneral.V
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    have he : j.val ≠ 0 := by intro h; apply hj; exact Fin.ext h
    simp [hj]
  · simp

/- Any trace-weight expansion for the physical c=0 contraction has total
 first row C² times the trace-one purity at the requisite scaling. -/
theorem first_row_total {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (hn : ∑ w,‖Ψ w‖^2=1)
    (u : Fin (k+1)→ℝ) (h : ∀ b : Fin (k+1),
      (((k+a).choose k:ℝ)^2 / (Fintype.card (Vertex (k+(k+a)) k):ℝ))*(-1:ℝ)^b.val*
      (gram (baseVertex k (k+a)) (triple Ψ 0 (Nat.zero_le k))*A b.val).trace=
        ∑ i,u i*(AquilaGeneral.V k a 0 i b:ℝ)) :
    ((k+a).choose k:ℝ)^2*purity Ψ=∑ i,u i := by
  have H:=h 0
  rw [show (0:Fin (k+1)).val=0 from rfl,pow_zero,mul_one,distance_zero_one,mul_one,gram_trace_norm] at H
  change _ = _ at H
  have hh : realInner (triple Ψ 0 (Nat.zero_le k)) (triple Ψ 0 (Nat.zero_le k))=purity Ψ := by
    change rInner _ _=_
    rw [rInner_self,triple_zero_norm Ψ hn]
  have hcard : (Fintype.card (Vertex (k+(k+a)) k):ℝ)≠0 := by
    letI : Nonempty (Vertex (k+(k+a)) k) := ⟨baseVertex k (k+a)⟩
    exact_mod_cast Fintype.card_pos.ne'
  rw [hh,← mul_assoc,div_mul_cancel₀ _ hcard] at H
  simpa [V_zero] using H

end JohnsonGenerating
end


/-! Development module FermionLastEndpoint. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionPauli FermionLastContraction FermionComplement
namespace JohnsonGenerating

/- The original normalized state embedded in the last contraction's exact
 uncontracted-coordinate type. The third, spectator, word is empty. -/
private def lastEmbed {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) :
    Tensor (k+(k+a-k)) d (Fin (k-k)→Fin d) :=
  fun w=>Ψ (w.1 ∘ finCongr (by omega : k+a=k+(k+a-k)))

lemma lastEmbed_antisymmetric {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (π : Equiv.Perm (Fin (k+(k+a-k)))) : signedAct π (lastEmbed Ψ)=lastEmbed Ψ := by
  let e := finCongr (by omega : k+a=k+(k+a-k))
  let σ := e.symm.permCongr π.symm
  funext w
  have h : (w.1 ∘ π.symm)∘e=(w.1∘e)∘σ := by funext i; simp [σ,Function.comp_apply,Equiv.permCongr_apply]
  unfold signedAct lastEmbed
  change (Equiv.Perm.sign π:ℤ)*Ψ ((w.1 ∘ π.symm)∘e)=Ψ (w.1∘e)
  rw [h,ha σ]
  have hs : Equiv.Perm.sign σ=Equiv.Perm.sign π := by simp [σ,Equiv.Perm.sign_permCongr,Equiv.Perm.sign_symm]
  rw [hs]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hh|hh <;> simp [hh]

/- The actual last triple contraction agrees with the previously audited
 two-copy contraction formula, transported across the natural arithmetic cast. -/
theorem triple_last_eq {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ)
    (w : (Fin (k+(k+a-k))→Fin d)×(Fin (k-k)→Fin d)) :
    triple Ψ k (le_refl k) w=lastContraction Ψ (w.1∘finCongr (by omega : k+a=k+(k+a-k))) := by
  let e:=finCongr (by omega : k+a=k+(k+a-k))
  have hI : (w.1∘e)∘Fin.castAdd a=w.1∘Fin.castAdd (k+a-k) := by
    funext i; simp [Function.comp_apply,e,Fin.castAdd]
  have hJ (B : Fin k→Fin d) : Fin.append B (w.1∘Fin.natAdd k) ∘ e=
      Fin.append B (w.1∘e∘Fin.natAdd k) := by
    funext i
    refine Fin.addCases (fun x=>?_) (fun x=>?_) i
    · have he : e (Fin.castAdd a x)=Fin.castAdd (k+a-k) x := by apply Fin.ext; rfl
      simp [Function.comp_apply,he]
    · have he : e (Fin.natAdd k x)=Fin.natAdd k (Fin.cast (by omega : a=k+a-k) x) := by apply Fin.ext; rfl
      simp [Function.comp_apply,he]
  have hB (B : Fin k→Fin d) : Fin.append B w.2 ∘ finCongr (by omega : k=k+(k-k))=B := by
    rw [Fin.append_right_nil _ _ (Nat.sub_self k)]
    funext i; rfl
  unfold triple lastContraction
  simp only [hB]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  change Ψ (Fin.append (w.1∘Fin.castAdd (k+a-k)) A)*Ψ (Fin.append B (w.1∘Fin.natAdd k)∘e)*star (Ψ (Fin.append B A)) =
    Ψ (Fin.append ((w.1∘e)∘Fin.castAdd a) A)*Ψ (Fin.append B (w.1∘e∘Fin.natAdd k))*star (Ψ (Fin.append B A))
  rw [hI,hJ]

/- Particle-word transport and the empty spectator preserve normalization. -/
theorem lastEmbed_norm {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ)
    (hn : ∑ w,‖Ψ w‖^2=1) : (∑ w,‖lastEmbed Ψ w‖^2)=1 := by
  let e0 := finCongr (by omega : k+a=k+(k+a-k))
  let e := Equiv.arrowCongr e0 (Equiv.refl (Fin d))
  have he (w : Fin (k+a)→Fin d) : e w ∘ e0=w := by
    funext i
    change w (e0.symm (e0 i))=w i
    simp
  unfold lastEmbed
  rw [Fintype.sum_prod_type,← Equiv.sum_comp e]
  have hcard : (Finset.univ : Finset (Fin (k-k)→Fin d)).card=1 := by simp
  simp only [Finset.sum_const,hcard,one_nsmul]
  change (∑ w,‖Ψ (e w∘e0)‖^2)=1
  simp_rw [he]
  exact hn

/- Endpoint overlap exactly equals the trace-one purity. -/
theorem lastEmbed_overlap {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) :
    realInner (lastEmbed Ψ) (triple Ψ k (le_refl k))=purity Ψ := by
  let e0 := finCongr (by omega : k+a=k+(k+a-k))
  let e := Equiv.arrowCongr e0 (Equiv.refl (Fin d))
  have he (w : Fin (k+a)→Fin d) : e w ∘ e0=w := by
    funext i
    change w (e0.symm (e0 i))=w i
    simp
  unfold realInner lastEmbed
  simp_rw [triple_last_eq]
  rw [Fintype.sum_prod_type,← Equiv.sum_comp e]
  have hcard : (Finset.univ : Finset (Fin (k-k)→Fin d)).card=1 := by simp
  simp only [Finset.sum_const,hcard,one_nsmul]
  change (∑ w, (star (Ψ (e w∘e0))*lastContraction Ψ (e w∘e0)).re)=purity Ψ
  simp_rw [he]
  exact overlap_last Ψ

end JohnsonGenerating
end


/-! Development module FermionH1Almost. -/
section
open BigOperators Matrix
open OMA.S_fermionic_k_body_purity_slater_maximal FermionPauli FermionComplement
namespace JohnsonGenerating

/- Given the single remaining symmetry of physical swap expectations,
 all spectral and endpoint requirements of Aquila's H1 follow. -/
theorem H1_of_symmetry (hsym : ∀ (k a d : ℕ) (Ψ : (Fin (k+a)→Fin d)→ℂ),
    Antisymmetric Ψ → ∀ (hk : k ≤ a) (c b : Fin (k+1)), physicalM Ψ hk c b=physicalM Ψ hk b c) :
    FermionAquilaReduction.PhysicalHypothesis := by
  intro d k a hk hka hd Ψ ha hn
  let C : ℝ := ((k+a).choose k:ℝ)
  let P : ℝ := C^2*purity Ψ
  have hC : 0 < C := by dsimp [C]; exact_mod_cast Nat.choose_pos (by omega : k ≤ k+a)
  choose u hu htrace hphysical using (fun c : Fin (k+1)=>physical_weights_trace Ψ ha hka c)
  refine ⟨u,hu,?_,?_,?_⟩
  · intro c b
    rw [← hphysical c b,← hphysical b c,hsym k a d Ψ ha hka c b]
  · apply first_row_total Ψ hn (u 0)
    intro b
    have h:=htrace 0 b
    have he : ((k+a).choose k:ℝ)^2*(k.choose (0:Fin (k+1)).val:ℝ)*((k+a).choose (0:Fin (k+1)).val:ℝ)=((k+a).choose k:ℝ)^2 := by simp
    rw [he] at h
    exact h
  · let c := Fin.last k
    let base:=baseVertex k (k+a-c.val)
    let F:=triple Ψ c.val (Nat.le_of_lt_succ c.isLt)
    let ψ := lastEmbed Ψ
    have huLast := last_weight_from_overlap (k:=k) (a:=a) c hka base F ψ (lastEmbed_antisymmetric Ψ ha)
      (lastEmbed_norm Ψ hn) (C^3) (by positivity) (u c) (by
        intro b
        have h:=htrace c b
        have he : ((k+a).choose k:ℝ)^2*(k.choose c.val:ℝ)*((k+a).choose c.val:ℝ)=C^3 := by simp [c,C,pow_succ,mul_assoc]
        rw [he] at h
        exact h)
    change C^3*(realInner (lastEmbed Ψ) (triple Ψ k (le_refl k)))^2 ≤ u (Fin.last k) (Fin.last k) at huLast
    rw [lastEmbed_overlap] at huLast
    change P^2/C ≤ _
    have he : P^2/C=C^3*(purity Ψ)^2 := by dsimp [P]; field_simp <;> ring
    rwa [he]

end JohnsonGenerating
end


/-! Development module FermionNetworkConcat. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionTensorNetwork
namespace FermionNetworkConcat

/- A row of the nine-cell array, split into its three actual coordinate
 blocks. This fixes ordering without changing any amplitudes. -/
private def rowSplit (t : Fin 3→ℕ) : (Σ j : Fin 3,Fin (t j)) ≃ (Fin (t 0)⊕Fin (t 1))⊕Fin (t 2) where
  toFun x := by
    rcases x with ⟨j,i⟩
    revert i
    refine Fin.cases (fun i=>.inl (.inl i)) (fun j=>?_) j
    refine Fin.cases (fun i=>.inl (.inr i)) (fun j=>?_) j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    exact fun i=>.inr i
  invFun x := match x with
    | .inl (.inl i) => ⟨0,i⟩
    | .inl (.inr i) => ⟨1,i⟩
    | .inr i => ⟨2,i⟩
  left_inv x := by rcases x with ⟨j,i⟩; fin_cases j <;> rfl
  right_inv x := by rcases x with (x|x)|x <;> rfl

lemma sum3 (t : Fin 3→ℕ) : (∑ j,t j)=t 0+t 1+t 2 := by simp [Fin.sum_univ_succ]; omega

private def order3 {N : ℕ} (t : Fin 3→ℕ) (h : ∑ j,t j=N) : (Σ j : Fin 3,Fin (t j)) ≃ Fin N :=
  (rowSplit t).trans (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin (t 2)))).trans finSumFinEquiv).trans (finCongr ((sum3 t).symm.trans h)))

/- Explicit row/column reading is concatenation of the three cell words.
 The ordering proof is independent of the dimension or tensor amplitudes. -/
theorem order3_concat {N d : ℕ} (t : Fin 3→ℕ) (h : ∑ j,t j=N)
    (f : (Σ j : Fin 3,Fin (t j))→Fin d) :
    f ∘ (order3 t h).symm =
      Fin.append (Fin.append (fun i=>f ⟨0,i⟩) (fun i=>f ⟨1,i⟩)) (fun i=>f ⟨2,i⟩) ∘ finCongr (h.symm.trans (sum3 t)) := by
  funext x
  obtain ⟨z,rfl⟩ := (order3 t h).surjective x
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  obtain ⟨q,rfl⟩ := (rowSplit t).symm.surjective z
  have he : order3 t h ((rowSplit t).symm q) =
      finCongr ((sum3 t).symm.trans h) (finSumFinEquiv ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin (t 2)))) q)) := by
    unfold order3
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  simp only [Function.comp_apply,he]
  rcases q with (i|i)|i <;> simp [rowSplit,Function.comp_apply]

/- The same array summand with row and column words read in explicit
 concatenation order. This is the bridge for expanding a swap expectation. -/
theorem networkTerm_explicit {N d : ℕ} (Ψ : (Fin N→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (s : Shape) (hs : SymmetricShape s) (h : RowSize s N) (w : Cell s→Fin d) :
    networkTerm Ψ s hs h w =
      ∏ i, paired Ψ (order3 (s i) (h i)) (rowWord w i) (colWord hs w i) := by
  unfold networkTerm
  apply Finset.prod_congr rfl
  intro i _
  exact paired_indep Ψ ha _ _ _ _

end FermionNetworkConcat
end


/-! Development module FermionNineData. -/
section
open BigOperators
open FermionTensorNetwork JohnsonGenerating
namespace FermionNineData

private abbrev W (n d : ℕ) := Fin n → Fin d

/- Same 3×3 array as FermionTensorNetwork.lengths, with the complementary
 lengths expressed directly in the original k,a,c,b parameters. -/
private def sh (k a c b : ℕ) : Shape := ![![k-b,b,a],![b,k+a-c-b,c],![a,c,k-c]]
lemma sh_eq (k a c b : ℕ) : sh k a c b=lengths (k+a) k c b := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [sh,lengths] <;> omega
lemma sh_symmetric (k a c b : ℕ) : SymmetricShape (sh k a c b) := by
  rw [sh_eq]; exact lengths_symmetric _ _ _ _
lemma sh_size (k a c b : ℕ) (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k) : RowSize (sh k a c b) (k+a) := by
  rw [sh_eq]; exact lengths_size _ _ _ _ (by omega) hc hb

/- Currying a function on a dependent sum. -/
private def sigmaFun {ι : Type*} (A : ι→Type*) (D : Type*) : ((Σ i,A i)→D) ≃ (∀ i,A i→D) where
  toFun f i x := f ⟨i,x⟩
  invFun f x := f x.1 x.2
  left_inv f := by funext x; cases x; rfl
  right_inv f := rfl

/- Extract the three coordinates of a dependent family; the inverse uses
 the two successive finite eliminators rather than any choice of enumeration. -/
private def piThree (A : Fin 3→Type*) : (∀ j,A j) ≃ (A 0×A 1)×A 2 where
  toFun f := ((f 0,f 1),f 2)
  invFun w := by
    intro j
    refine Fin.cases w.1.1 (fun i=>?_) j
    refine Fin.cases w.1.2 (fun j=>?_) i
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    exact w.2
  left_inv f := by funext j; fin_cases j <;> rfl
  right_inv w := by rcases w with ⟨⟨a,b⟩,c⟩; rfl

private abbrev RowWords (s : Shape) (i : Fin 3) (d : ℕ) := (W (s i 0) d × W (s i 1) d) × W (s i 2) d
private abbrev CellWords (s : Shape) (d : ℕ) := (RowWords s 0 d × RowWords s 1 d) × RowWords s 2 d

private def rowWordsEquiv (s : Shape) (i : Fin 3) (d : ℕ) : (Row s i→Fin d) ≃ RowWords s i d :=
  (sigmaFun (fun j=>Fin (s i j)) (Fin d)).trans (piThree (fun j=>W (s i j) d))

private def cellWordsEquiv (s : Shape) (d : ℕ) : (Cell s→Fin d) ≃ CellWords s d :=
  ((sigmaFun (Row s) (Fin d)).trans (Equiv.piCongrRight (fun i=>rowWordsEquiv s i d))).trans (piThree (fun i=>RowWords s i d))

/- X,Y,A / Z,W,B / A',B',L. -/
private abbrev Nine (k a c b d : ℕ) := CellWords (sh k a c b) d

/- Independent free words and the two contraction pairs, arranged in the
 exact order required by expansion of a product of two double sums. -/
private abbrev Expanded (k a c b d : ℕ) :=
  (((W (k-b) d×W b d)×(W b d×W (k+a-c-b) d))×W (k-c) d)×(W a d×W c d)×(W a d×W c d)

/- Pure product-coordinate permutation from nine cells to the four free
 blocks, spectator, and two pairs of contracted words. -/
private def expandEquiv (k a c b d : ℕ) : Nine k a c b d ≃ Expanded k a c b d where
  toFun w := (((w.1.1.1,w.1.2.1),w.2.2),(w.1.1.2,w.1.2.2),(w.2.1.1,w.2.1.2))
  invFun w := (((w.1.1.1,w.2.1.1),(w.1.1.2,w.2.1.2)),(w.2.2,w.1.2))
  left_inv w := by rcases w with ⟨⟨⟨⟨x,y⟩,A⟩,⟨⟨z,v⟩,B⟩⟩,⟨⟨A',B'⟩,l⟩⟩; rfl
  right_inv w := by rcases w with ⟨⟨⟨⟨x,y⟩,⟨z,v⟩⟩,l⟩,⟨A,B⟩,⟨A',B'⟩⟩; rfl

/- The 4-block assignment assembled into a word on the original k+m
 coordinate space. -/
private def freeEquiv (k a c b d : ℕ) (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k) :
    ((W (k-b) d×W b d)×(W b d×W (k+a-c-b) d)) ≃ W (k+(k+a-c)) d :=
  let m := k+a-c
  let e := exchangeEquiv k m b hb (by dsimp [m]; omega)
  let f := (Equiv.sumArrowEquivProdArrow (Fin (k-b)⊕Fin b) (Fin b⊕Fin (m-b)) (Fin d)).trans
      ((Equiv.sumArrowEquivProdArrow (Fin (k-b)) (Fin b) (Fin d)).prodCongr
        (Equiv.sumArrowEquivProdArrow (Fin b) (Fin (m-b)) (Fin d)))
  f.symm.trans (Equiv.arrowCongr e (Equiv.refl (Fin d)))

lemma sumElim_append {x y d : ℕ} (A : W x d) (B : W y d) (i : Fin (x+y)) :
    Sum.elim A B (finSumFinEquiv.symm i)=Fin.append A B i := by
  refine Fin.addCases (fun i=>?_) (fun i=>?_) i <;> simp

lemma free_left {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (w : ((W (k-b) d×W b d)×(W b d×W (k+a-c-b) d))) :
    (freeEquiv k a c b d hk hc hb w) ∘ Fin.castAdd (k+a-c)=
      Fin.append w.1.1 w.1.2 ∘ finCongr (by omega : k=k-b+b) := by
  funext i
  unfold freeEquiv exchangeEquiv
  simp [Equiv.arrowCongr_apply,Function.comp_apply,Equiv.sumArrowEquivProdArrow]
  exact sumElim_append _ _ _

lemma free_right {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (w : ((W (k-b) d×W b d)×(W b d×W (k+a-c-b) d))) :
    (freeEquiv k a c b d hk hc hb w) ∘ Fin.natAdd k=
      Fin.append w.2.1 w.2.2 ∘ finCongr (by omega : k+a-c=b+(k+a-c-b)) := by
  funext i
  unfold freeEquiv exchangeEquiv
  simp [Equiv.arrowCongr_apply,Function.comp_apply,Equiv.sumArrowEquivProdArrow]
  exact sumElim_append _ _ _

lemma free_exchange {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (w : ((W (k-b) d×W b d)×(W b d×W (k+a-c-b) d))) :
    freeEquiv k a c b d hk hc hb w ∘ exchange k (k+a-c) b hb (by omega) =
      freeEquiv k a c b d hk hc hb ((w.1.1,w.2.1),(w.1.2,w.2.2)) := by
  funext i
  obtain ⟨x,rfl⟩ := (exchangeEquiv k (k+a-c) b hb (by omega)).surjective i
  rw [Function.comp_apply]
  have he : exchange k (k+a-c) b hb (by omega) (exchangeEquiv k (k+a-c) b hb (by omega) x)=
      exchangeEquiv k (k+a-c) b hb (by omega) (exchangeShapeFun x) := by simp [exchange,Equiv.permCongr_apply,exchangeShapePerm]
  rw [he]
  rcases x with (x|x)|(x|x) <;> simp [freeEquiv,exchangeShapeFun,Equiv.arrowCongr_apply,Equiv.sumArrowEquivProdArrow]

end FermionNineData

end


/-! Development module FermionNetworkWords. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionTensorNetwork FermionNetworkConcat
namespace FermionNetworkWords

/- Concatenation of three words into a fixed total coordinate length. -/
private def concat3 {x y z N d : ℕ} (h : x+y+z=N) (X : Fin x→Fin d) (Y : Fin y→Fin d) (Z : Fin z→Fin d) : Fin N→Fin d :=
  Fin.append (Fin.append X Y) Z ∘ finCongr h.symm

/- Concatenating two words at a cast total length and then the third agrees
 with direct three-block concatenation. -/
lemma concat3_left {x y z p N d : ℕ} (hxy : x+y=p) (hN : p+z=N)
    (X : Fin x→Fin d) (Y : Fin y→Fin d) (Z : Fin z→Fin d) :
    Fin.append (Fin.append X Y ∘ finCongr hxy.symm) Z ∘ finCongr hN.symm =
      concat3 (by omega : x+y+z=N) X Y Z := by
  unfold concat3
  change Fin.append (Fin.append X Y ∘ Fin.cast hxy.symm) Z ∘ Fin.cast hN.symm = _
  rw [Fin.append_cast_left]
  funext i
  rfl

lemma concat3_right {x y z p N d : ℕ} (hyz : y+z=p) (hN : x+p=N)
    (X : Fin x→Fin d) (Y : Fin y→Fin d) (Z : Fin z→Fin d) :
    Fin.append X (Fin.append Y Z ∘ finCongr hyz.symm) ∘ finCongr hN.symm =
      concat3 (by omega : x+y+z=N) X Y Z := by
  unfold concat3
  change Fin.append X (Fin.append Y Z ∘ Fin.cast hyz.symm) ∘ Fin.cast hN.symm = _
  rw [Fin.append_cast_right,Fin.append_assoc]
  funext i
  rfl

/- Construct row reading order with positions permuted by π beforehand. -/
private def orderPerm {N : ℕ} (t : Fin 3→ℕ) (h : ∑ j,t j=N) (π : Equiv.Perm (Fin 3)) :
    (Σ j : Fin 3,Fin (t j)) ≃ Fin N :=
  (Equiv.sigmaCongrLeft (β:=fun j : Fin 3=>Fin (t j)) π).symm.trans
    (order3 (t ∘ π) ((Equiv.sum_comp π t).trans h))

lemma permOrder_length {N : ℕ} (t : Fin 3→ℕ) (h : ∑ j,t j=N) (π : Equiv.Perm (Fin 3)) :
    t (π 0)+t (π 1)+t (π 2)=N := by
  rw [← Fin.sum_univ_three (fun j=>t (π j)),Equiv.sum_comp π t,h]

lemma orderPerm_concat {N d : ℕ} (t : Fin 3→ℕ) (h : ∑ j,t j=N) (π : Equiv.Perm (Fin 3))
    (f : (Σ j : Fin 3,Fin (t j))→Fin d) :
    f ∘ (orderPerm t h π).symm =
      concat3 (permOrder_length t h π) (fun i=>f ⟨π 0,i⟩) (fun i=>f ⟨π 1,i⟩) (fun i=>f ⟨π 2,i⟩) := by
  let r := Equiv.sigmaCongrLeft (β:=fun j : Fin 3=>Fin (t j)) π
  have hh := order3_concat (t ∘ π) ((Equiv.sum_comp π t).trans h) (f ∘ r)
  exact hh

/- Read paired amplitudes in any shared order of their three cell words;
 antisymmetric signs cancel by the earlier order-independence lemma. -/
theorem paired_concat_perm {N d : ℕ} (Ψ : (Fin N→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (t : Fin 3→ℕ) (h : ∑ j,t j=N) (e : (Σ j : Fin 3,Fin (t j)) ≃ Fin N)
    (π : Equiv.Perm (Fin 3)) (f g : (Σ j : Fin 3,Fin (t j))→Fin d) :
    paired Ψ e f g =
      Ψ (concat3 (permOrder_length t h π) (fun i=>f ⟨π 0,i⟩) (fun i=>f ⟨π 1,i⟩) (fun i=>f ⟨π 2,i⟩))*
      star (Ψ (concat3 (permOrder_length t h π) (fun i=>g ⟨π 0,i⟩) (fun i=>g ⟨π 1,i⟩) (fun i=>g ⟨π 2,i⟩))) := by
  rw [paired_indep Ψ ha e (orderPerm t h π)]
  unfold paired
  rw [orderPerm_concat,orderPerm_concat]

/- Second row ordering B,Z,W and third row ordering B',L,A'. -/
private def π1 : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
private def π2 : Equiv.Perm (Fin 3) := π1.symm
@[simp] lemma π1_zero : π1 0=2 := by decide
@[simp] lemma π1_one : π1 1=0 := by decide
@[simp] lemma π1_two : π1 2=1 := by decide
@[simp] lemma π2_zero : π2 0=1 := by decide
@[simp] lemma π2_one : π2 1=2 := by decide
@[simp] lemma π2_two : π2 2=0 := by decide

end FermionNetworkWords
end


/-! Development module FermionNetworkExpansion. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionTensorNetwork FermionNetworkWords FermionNineData
namespace FermionNetworkExpansion

/- Product of the six amplitudes in the explicit nine-cell expansion. Each
 row/column pair uses the same reordered positions; no unaccounted sign. -/
private def termNine {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (w : Nine k a c b d) : ℂ :=
  let X : W (k-b) d := w.1.1.1.1
  let Y : W b d := w.1.1.1.2
  let A : W a d := w.1.1.2
  let Z : W b d := w.1.2.1.1
  let V : W (k+a-c-b) d := w.1.2.1.2
  let B : W c d := w.1.2.2
  let A' : W a d := w.2.1.1
  let B' : W c d := w.2.1.2
  let L : W (k-c) d := w.2.2
  (Ψ (concat3 (by omega) X Y A)*star (Ψ (concat3 (by omega) X Z A')))*
  (Ψ (concat3 (by omega) B Z V)*star (Ψ (concat3 (by omega) B' Y V)))*
  (Ψ (concat3 (by omega) B' L A')*star (Ψ (concat3 (by omega) B L A)))

/- Reading the physical nine-cell network with the shared permutations
 (0,1,2), (2,0,1), (1,2,0) gives the six independent concatenated amplitudes. -/
theorem term_expanded {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (w : Cell (sh k a c b)→Fin d) :
    networkTerm Ψ (sh k a c b) (sh_symmetric k a c b) (sh_size k a c b hk hc hb) w=
    termNine hk hc hb Ψ (cellWordsEquiv (sh k a c b) d w) := by
  let s:=sh k a c b
  let hs:=sh_symmetric k a c b
  let h:=sh_size k a c b hk hc hb
  change networkTerm Ψ s hs h w=_
  unfold networkTerm
  rw [Fin.prod_univ_three]
  rw [paired_concat_perm Ψ ha (s 0) (h 0) (rowOrder h 0) (1:Equiv.Perm (Fin 3))]
  rw [paired_concat_perm Ψ ha (s 1) (h 1) (rowOrder h 1) π1]
  rw [paired_concat_perm Ψ ha (s 2) (h 2) (rowOrder h 2) π2]
  simp only [Equiv.Perm.one_apply,π1_zero,π1_one,π1_two,π2_zero,π2_one,π2_two]
  rfl

/- Reindex every cell independently into the nine-word product. -/
theorem network_expanded {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ) :
    network Ψ (sh k a c b) (sh_symmetric k a c b) (sh_size k a c b hk hc hb) =
      ∑ w : Nine k a c b d, termNine hk hc hb Ψ w := by
  unfold network
  rw [← Equiv.sum_comp (cellWordsEquiv (sh k a c b) d).symm]
  apply Finset.sum_congr rfl
  intro w _
  rw [term_expanded hk hc hb Ψ ha,Equiv.apply_symm_apply]

end FermionNetworkExpansion
end


/-! Development module FermionTripleExpansion. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionNineData FermionNetworkWords FermionTensorNetwork FermionNetworkExpansion JohnsonGenerating
namespace FermionTripleExpansion

private abbrev FreeData (k a c b d : ℕ) := ((W (k-b) d×W b d)×(W b d×W (k+a-c-b) d))

private noncomputable def expandedTriple {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (w : FreeData k a c b d) (L : W (k-c) d) : ℂ :=
  ∑ A : W a d, ∑ B : W c d,
    Ψ (concat3 (by omega) w.1.1 w.1.2 A)*Ψ (concat3 (by omega) B w.2.1 w.2.2)*
      star (Ψ (concat3 (by omega) B L A))

/- In the four explicit free blocks X,Y,Z,W, the physical contraction is
 the sum of three concatenated amplitudes, exactly the row factors of the
 nine-cell expansion. -/
theorem triple_concat {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (w : FreeData k a c b d) (L : W (k-c) d) :
    triple Ψ c hc (freeEquiv k a c b d hk hc hb w,L)=expandedTriple hk hc hb Ψ w L := by
  unfold triple expandedTriple
  simp only [Prod.fst,Prod.snd,free_left,free_right]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  have h1 := concat3_left (by omega : k-b+b=k) (rfl : k+a=k+a) w.1.1 w.1.2 A
  have h2 := concat3_right (by omega : b+(k+a-c-b)=k+a-c) (by omega : c+(k+a-c)=k+a) B w.2.1 w.2.2
  have h3 := concat3_left (by omega : c+(k-c)=k) (rfl : k+a=k+a) B L A
  rw [← h1,← h2,← h3]
  rfl

/- The physical swap expectation reindexed by the four free blocks. -/
theorem swap_expansion {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) :
    realInner (triple Ψ c hc) (fun w=>triple Ψ c hc (w.1∘exchange k (k+a-c) b hb (by omega),w.2)) =
      ∑ w : FreeData k a c b d, ∑ L : W (k-c) d,
        (expandedTriple hk hc hb Ψ w L * star (expandedTriple hk hc hb Ψ ((w.1.1,w.2.1),(w.1.2,w.2.2)) L)).re := by
  let e := (freeEquiv k a c b d hk hc hb).prodCongr (Equiv.refl (W (k-c) d))
  unfold realInner
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro L _
  change (star (triple Ψ c hc (freeEquiv k a c b d hk hc hb w,L)) * triple Ψ c hc ((freeEquiv k a c b d hk hc hb w)∘exchange k (k+a-c) b hb (by omega),L)).re = _
  rw [free_exchange hk hc hb,triple_concat hk hc hb,triple_concat hk hc hb]
  simp [Complex.mul_re]

/- Exact identification of the physical swap expectation with the real
 part of the symmetric nine-word tensor network. -/
theorem swap_equals_network {k a c b d : ℕ} (hk : k ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ) :
    realInner (triple Ψ c hc) (fun w=>triple Ψ c hc (w.1∘exchange k (k+a-c) b hb (by omega),w.2)) =
      (network Ψ (sh k a c b) (sh_symmetric k a c b) (sh_size k a c b hk hc hb)).re := by
  rw [swap_expansion hk hc hb,network_expanded hk hc hb Ψ ha]
  rw [← Equiv.sum_comp (expandEquiv k a c b d).symm,Complex.re_sum]
  unfold expandedTriple
  simp_rw [star_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum,Fintype.sum_prod_type]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  simp only [termNine,expandEquiv,Equiv.coe_fn_symm_mk,star_mul,star_star]
  congr 1
  ring

end FermionTripleExpansion
end


/-! Development module FermionH1. -/
section
open OMA.S_fermionic_k_body_purity_slater_maximal JohnsonGenerating FermionTensorNetwork FermionNineData FermionTripleExpansion
namespace FermionH1

/- The physical scaled swap expectation is exactly the scaled nine-word
 contraction, whose symmetry was already independently verified. -/
theorem physicalM_eq_networkM {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (hk : k ≤ a) (c b : Fin (k+1)) :
    physicalM Ψ hk c b = FermionNetworkScale.M Ψ k c.val b.val (by omega)
      (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ b.isLt) := by
  have hc : c.val ≤ k := Nat.le_of_lt_succ c.isLt
  have hb : b.val ≤ k := Nat.le_of_lt_succ b.isLt
  unfold physicalM FermionNetworkScale.M
  dsimp only
  rw [swap_equals_network hk hc hb Ψ ha]
  have hh := network_shape_congr Ψ (sh k a c.val b.val) (lengths (k+a) k c.val b.val)
      (sh_symmetric k a c.val b.val) (lengths_symmetric (k+a) k c.val b.val)
      (sh_size k a c.val b.val hk hc hb) (lengths_size (k+a) k c.val b.val (by omega) hc hb)
      (sh_eq k a c.val b.val)
  rw [hh]

/- Complete exact physical three-copy contraction reduction (H1), all sizes
 and orbital dimensions. No arithmetic certificate hypothesis is used here. -/
theorem H1_proof : FermionAquilaReduction.PhysicalHypothesis := by
  apply H1_of_symmetry
  intro k a d Ψ ha hk c b
  rw [physicalM_eq_networkM Ψ ha hk c b,physicalM_eq_networkM Ψ ha hk b c]
  exact FermionNetworkScale.contraction_matrix_symmetry Ψ ha k c.val b.val (by omega)
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ b.isLt)

end FermionH1
end


/-! Development module AquilaDense. -/
section
open BigOperators
namespace AquilaDense

/- Dense integer coefficient lists, in ascending degree. All operations are
 structurally recursive, enabling exact kernel reduction of finite arithmetic
 certificates without a native-code oracle. -/
private abbrev P := List ℤ

private def eval (x : ℤ) : P → ℤ
  | [] => 0
  | a::p => a+x*eval x p

private def add : P → P → P
  | [], q => q
  | p, [] => p
  | a::p,b::q => (a+b)::add p q

private def scale (a : ℤ) (p : P) : P := p.map (a*·)
private def neg (p : P) : P := scale (-1) p

private def mul : P → P → P
  | [], _ => []
  | a::p, q => add (scale a q) (0::mul p q)

private def sumP : List P → P
  | [] => []
  | a::p => add a (sumP p)

lemma eval_add (x : ℤ) (p q : P) : eval x (add p q)=eval x p+eval x q := by
  induction p generalizing q with
  | nil => simp [add,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [add,eval]
    | cons b q => simp [add,eval,ih]; ring
lemma eval_scale (x a : ℤ) (p : P) : eval x (scale a p)=a*eval x p := by
  induction p with
  | nil => simp [scale,eval]
  | cons b p ih => simp [scale,eval] at *; rw [ih]; ring
lemma eval_neg (x : ℤ) (p : P) : eval x (neg p)= -eval x p := by simp [neg,eval_scale]
lemma eval_mul (x : ℤ) (p q : P) : eval x (mul p q)=eval x p*eval x q := by
  induction p with
  | nil => simp [mul,eval]
  | cons a p ih => simp [mul,eval_add,eval_scale,eval,ih]; ring
lemma eval_sumP (x : ℤ) (ps : List P) : eval x (sumP ps)=(ps.map (eval x)).sum := by
  induction ps with
  | nil => simp [sumP,eval]
  | cons p ps ih => simp [sumP,eval_add,ih]
lemma eval_sum_range (x : ℤ) (n : ℕ) (f : ℕ→P) : eval x (sumP ((List.range n).map f))=∑ i ∈ Finset.range n,eval x (f i) := by
  rw [eval_sumP,List.map_map]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih]; simp

/- Exact nonnegative coefficient check, executable by kernel decide. -/
private def good (p : P) : Bool := p.all (fun a=>decide (0 ≤ a))
lemma eval_nonneg (x : ℤ) (hx : 0 ≤ x) (p : P) (h : good p=true) : 0 ≤ eval x p := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    have hh : 0 ≤ a ∧ good p=true := by simpa [good] using h
    exact add_nonneg hh.1 (mul_nonneg hx (ih hh.2))
lemma eval_pos (x : ℤ) (hx : 0 ≤ x) (p : P) (hg : good p=true) (hp : 0 < p.headD 0) : 0 < eval x p := by
  cases p with
  | nil => simp at hp
  | cons a p =>
    have hh0 : 0 ≤ a ∧ good p=true := by simpa [good] using hg
    have hh : good p=true := hh0.2
    exact add_pos_of_pos_of_nonneg hp (mul_nonneg hx (eval_nonneg x hx p hh))

/- Falling factorial as an integer polynomial in x+offset. -/
private def fall (off : ℕ) : ℕ→P
  | 0 => [1]
  | r+1 => mul (fall off r) [(off:ℤ)-(r:ℤ),1]
lemma eval_fall (x : ℤ) (off r : ℕ) : eval x (fall off r)=∏ j ∈ Finset.range r,(x+(off:ℤ)-(j:ℤ)) := by
  induction r with
  | zero => simp [fall,eval]
  | succ r ih => rw [fall,eval_mul,ih,Finset.prod_range_succ]; simp only [eval,mul_zero,add_zero,mul_one]; ring

lemma eval_fall_choose (x off r : ℕ) : eval x (fall off r)=(r.factorial:ℤ)*((x+off).choose r:ℤ) := by
  rw [eval_fall]
  by_cases hr : r  ≤  x+off
  · have he : (∏ j ∈ Finset.range r,((x:ℤ)+(off:ℤ)-(j:ℤ))) = ((x+off).descFactorial r:ℤ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro i hi
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega),Nat.cast_add]
    rw [he,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  · rw [Nat.choose_eq_zero_of_lt (by omega : x+off < r),Nat.cast_zero,mul_zero]
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : x+off < r))
    push_cast
    ring

/- k! times V, as an integer polynomial in the gap x=a-k. -/
private def vScaled (k c i b : ℕ) : P :=
  sumP ((List.range (k+1)).map fun r=> if r ≤ b then
    scale ((k.factorial/r.factorial:ℕ)*(-1:ℤ)^r*(i.choose r:ℤ)*((k-i).choose (b-r):ℤ))
      (fall (k-c+i) r) else [])

lemma vScaled_eval (k x : ℕ) (c i b : Fin (k+1)) :
    eval x (vScaled k c.val i.val b.val)=(k.factorial:ℤ)*AquilaGeneral.V k (k+x) c i b := by
  unfold vScaled AquilaGeneral.V
  rw [eval_sum_range]
  let f (r : ℕ) : ℤ := if r ≤ b.val then (-1:ℤ)^r*(i.val.choose r:ℤ)*((k+x-c.val+i.val).choose r:ℤ)*((k-i.val).choose (b.val-r):ℤ) else 0
  change _ = (k.factorial:ℤ)*(∑ r : Fin (k+1), f r.val)
  rw [Fin.sum_univ_eq_sum_range f,Finset.mul_sum]
  unfold f
  apply Finset.sum_congr rfl
  intro r hr
  have hrk : r ≤ k := by simpa using Finset.mem_range.mp hr
  split_ifs with h
  · rw [eval_scale,eval_fall_choose]
    have hc:=c.isLt
    rw [show x+(k-c.val+i.val)=k+x-c.val+i.val by omega]
    have hf : ((k.factorial/r.factorial:ℕ):ℤ)*(r.factorial:ℤ)=(k.factorial:ℤ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hrk)
    calc
      _ = (((k.factorial/r.factorial:ℕ):ℤ)*(r.factorial:ℤ))*((-1:ℤ)^r*(i.val.choose r:ℤ)*((k+x-c.val+i.val).choose r:ℤ)*((k-i.val).choose (b.val-r):ℤ)) := by ring
      _ = _ := by rw [hf]
  · simp [eval]

end AquilaDense
end


/-! Development module AquilaDenseCert. -/
section
open BigOperators
namespace AquilaDense

/- Data for c,b≥1. Reflect the strictly upper triangle with a minus sign. -/
private def freeSkew (t : ℕ→ℕ→P) (c b : ℕ) : P :=
  if c < b then t c b else if b < c then neg (t b c) else []
lemma eval_freeSkew (x : ℤ) (t : ℕ→ℕ→P) (c b : ℕ) :
    eval x (freeSkew t c b)= -eval x (freeSkew t b c) := by
  unfold freeSkew
  by_cases h : c < b
  · simp [h,not_lt_of_ge h.le,eval_neg]
  · by_cases h' : b < c
    · simp [h,h',eval_neg]
    · simp [h,h',eval]

/- Global k! scaling clears every polynomial-binomial denominator. -/
private def Dpoly (k : ℕ) (d : P) : P := scale (k.factorial:ℤ) d

/- Row/column-zero coefficients, using Aquila's equation (8.6) in
 integer-scaled polynomial form. -/
private def Lzero (k : ℕ) (d : P) (t : ℕ→ℕ→P) (c : ℕ) : P :=
  add (if c=k then Dpoly k d else [])
    (neg (sumP ((List.range (k+1)).map fun b=>if b=0 then [] else mul (freeSkew t c b) (vScaled k c c b))))

private def Lpoly (k : ℕ) (d : P) (t : ℕ→ℕ→P) (c b : ℕ) : P :=
  if c=0 then if b=0 then [] else neg (Lzero k d t b)
  else if b=0 then Lzero k d t c
  else scale (k.factorial:ℤ) (freeSkew t c b)

lemma eval_Lpoly_skew (x : ℤ) (k : ℕ) (d : P) (t : ℕ→ℕ→P) (c b : ℕ) :
    eval x (Lpoly k d t c b)= -eval x (Lpoly k d t b c) := by
  unfold Lpoly
  by_cases hc : c=0 <;> by_cases hb : b=0
  · simp [hc,hb,eval]
  · simp [hc,hb,eval_neg]
  · simp [hc,hb,eval_neg]
  · simp only [hc,hb,if_false,eval_scale]
    rw [eval_freeSkew x t c b]
    ring

/- k! times the coefficient R, as a dense integer polynomial. -/
private def Rpoly (k : ℕ) (d : P) (t : ℕ→ℕ→P) (c i : ℕ) : P :=
  add (scale ((k.factorial:ℤ)*((if c=0 then 1 else 0)-(if c=k ∧ i=k then 1 else 0))) (Dpoly k d))
      (sumP ((List.range (k+1)).map fun b=>mul (Lpoly k d t c b) (vScaled k c i b)))

lemma eval_Rpoly (k x : ℕ) (d : P) (t : ℕ→ℕ→P) (c i : Fin (k+1)) :
    eval x (Rpoly k d t c.val i.val)=(k.factorial:ℤ)*
      AquilaGeneral.R k (k+x) (eval x (Dpoly k d)) (fun c b=>eval x (Lpoly k d t c.val b.val)) c i := by
  unfold Rpoly AquilaGeneral.R
  rw [eval_add,eval_scale,eval_sum_range]
  rw [mul_add,Finset.mul_sum]
  have he0 : (c.val=0)↔c=0 := ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  have hec : c.val=k ↔ c=Fin.last k := ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  have hei : i.val=k ↔ i=Fin.last k := ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  simp only [he0,hec,hei]
  congr 1
  · ring
  · let f (b : Fin (k+1)) := (k.factorial:ℤ)*(eval x (Lpoly k d t c.val b.val)*AquilaGeneral.V k (k+x) c i b)
    change (∑ b ∈ Finset.range (k+1), eval x (mul (Lpoly k d t c.val b) (vScaled k c.val i.val b)))=∑ b : Fin (k+1), f b
    rw [← Fin.sum_univ_eq_sum_range (fun b=>eval x (mul (Lpoly k d t c.val b) (vScaled k c.val i.val b))) (n:=k+1)]
    apply Finset.sum_congr rfl
    intro b _
    rw [eval_mul,vScaled_eval]
    unfold f
    ring

/- Any finite, kernel-checked nonnegative coefficient array yields an
 exact certificate over all integer gap values. -/
theorem all_certificates (k : ℕ) (d : P) (t : ℕ→ℕ→P)
    (hd : good d=true) (hp : 0 < d.headD 0)
    (hR : ∀ c i : Fin (k+1),good (Rpoly k d t c.val i.val)=true) :
    ∀ a : ℕ, k ≤ a → ∃ D : ℤ, ∃ L : Fin (k+1)→Fin (k+1)→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R k a D L c i) := by
  intro a ha
  let x:=a-k
  have hka : k+x=a := by dsimp [x]; omega
  refine ⟨eval x (Dpoly k d),fun c b=>eval x (Lpoly k d t c.val b.val),?_,?_,?_⟩
  · unfold Dpoly
    rw [eval_scale]
    exact mul_pos (by exact_mod_cast Nat.factorial_pos k) (eval_pos x (by positivity) d hd hp)
  · intro c b
    exact eval_Lpoly_skew x k d t c.val b.val
  · intro c i
    have hh := eval_nonneg (x:ℤ) (by positivity) _ (hR c i)
    rw [eval_Rpoly,hka] at hh
    exact nonneg_of_mul_nonneg_right hh (by exact_mod_cast Nat.factorial_pos k)

end AquilaDense
end


/-! Development module AquilaCut2. -/
section
open AquilaDense
namespace AquilaCut2

/- Exact polynomial coefficients from Aquila §8, ancillary cut2.json. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d : P := [6,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def table : List (List P) := [[[],[],[]],[[],[],[1]],[[],[],[]]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper (c b : ℕ) : P := (table.getD c []).getD b []

-- Every coefficient of every scaled R polynomial is checked by kernel decide.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : ((List.range 3).all fun c => (List.range 3).all fun i => good (Rpoly 2 d upper c i))=true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_good (c i : Fin 3) : good (Rpoly 2 d upper c.val i.val)=true := by
  have hc := (List.all_eq_true.mp checked) c.val (List.mem_range.mpr c.isLt)
  exact (List.all_eq_true.mp hc) i.val (List.mem_range.mpr i.isLt)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exists_certificate : ∀ a : ℕ, 2 ≤ a → ∃ D : ℤ, ∃ L : Fin 3→Fin 3→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 2 a D L c i) :=
  all_certificates 2 d upper (by decide) (by decide) row_good

end AquilaCut2
end


/-! Development module AquilaCut3. -/
section
open AquilaDense
namespace AquilaCut3

/- Exact polynomial coefficients from Aquila §8, ancillary cut3.json. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d : P := [1624391200,1587831600,422558400,33196902]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def table : List (List P) := [[[],[],[],[]],[[],[],[17209068,25856764,5532817],[62059400,37089488]],[[],[],[],[-87404440,-22131268]],[[],[],[],[]]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper (c b : ℕ) : P := (table.getD c []).getD b []

-- Every coefficient of every scaled R polynomial is checked by kernel decide.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : ((List.range 4).all fun c => (List.range 4).all fun i => good (Rpoly 3 d upper c i))=true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_good (c i : Fin 4) : good (Rpoly 3 d upper c.val i.val)=true := by
  have hc := (List.all_eq_true.mp checked) c.val (List.mem_range.mpr c.isLt)
  exact (List.all_eq_true.mp hc) i.val (List.mem_range.mpr i.isLt)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exists_certificate : ∀ a : ℕ, 3 ≤ a → ∃ D : ℤ, ∃ L : Fin 4→Fin 4→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 3 a D L c i) :=
  all_certificates 3 d upper (by decide) (by decide) row_good

end AquilaCut3
end


/-! Development module AquilaCut4. -/
section
open AquilaDense
namespace AquilaCut4

/- Exact polynomial coefficients from Aquila §8, ancillary cut4.json. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d : P := [12156069000,9165612000,2094126300,145297020,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def table : List (List P) := [[[],[],[],[],[]],[[],[],[80280660,42222390,12108085,0],[25154823,33667290,0],[86275830,69019200]],[[],[],[],[-2210328,-24216170,0],[-170125440,0]],[[],[],[],[],[217945530,0]],[[],[],[],[],[]]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper (c b : ℕ) : P := (table.getD c []).getD b []

-- Every coefficient of every scaled R polynomial is checked by kernel decide.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : ((List.range 5).all fun c => (List.range 5).all fun i => good (Rpoly 4 d upper c i))=true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_good (c i : Fin 5) : good (Rpoly 4 d upper c.val i.val)=true := by
  have hc := (List.all_eq_true.mp checked) c.val (List.mem_range.mpr c.isLt)
  exact (List.all_eq_true.mp hc) i.val (List.mem_range.mpr i.isLt)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exists_certificate : ∀ a : ℕ, 4 ≤ a → ∃ D : ℤ, ∃ L : Fin 5→Fin 5→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 4 a D L c i) :=
  all_certificates 4 d upper (by decide) (by decide) row_good

end AquilaCut4
end


/-! Development module AquilaCut5. -/
section
open AquilaDense
namespace AquilaCut5

/- Exact polynomial coefficients from Aquila §8, ancillary cut5.json. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d : P := [251391196800000,153953769600000,27808917120000,2091865536000,373936608000,70257062880,3976189800,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def table : List (List P) := [[[],[],[],[],[],[]],[[],[],[528273216000,351480672000,45326736000,4026502080,649605600,198809490,0],[125671363200,122916787200,16299164160,-1090187136,435345120,0],[92451168000,148365100800,26013879360,-1803248640,663423465],[921556224000,395458848000,-50857200000,5008210560]],[[],[],[],[-208733932800,-81155836800,-1466350272,488545920,-265079320,0],[-84978115200,17088189120,1593571392,-965770560,0],[-896615712000,1911241440,-4472616960,-2076542496]],[[],[],[],[],[150416064000,47020867200,-9193464000,1192856940,0],[1080761472000,-150777734400,19765667520,0]],[[],[],[],[],[],[-984120192000,137928412800,-19085711040,0]],[[],[],[],[],[],[]]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper (c b : ℕ) : P := (table.getD c []).getD b []

-- Every coefficient of every scaled R polynomial is checked by kernel decide.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : ((List.range 6).all fun c => (List.range 6).all fun i => good (Rpoly 5 d upper c i))=true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_good (c i : Fin 6) : good (Rpoly 5 d upper c.val i.val)=true := by
  have hc := (List.all_eq_true.mp checked) c.val (List.mem_range.mpr c.isLt)
  exact (List.all_eq_true.mp hc) i.val (List.mem_range.mpr i.isLt)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exists_certificate : ∀ a : ℕ, 5 ≤ a → ∃ D : ℤ, ∃ L : Fin 6→Fin 6→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 5 a D L c i) :=
  all_certificates 5 d upper (by decide) (by decide) row_good

end AquilaCut5
end


/-! Development module AquilaCut6. -/
section
open AquilaDense
namespace AquilaCut6

/- Exact polynomial coefficients from Aquila §8, ancillary cut6.json. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d : P := [11180790180000000,8406267660000000,2455506900000000,358715826000000,28068012000000,1156883784000,20920321800,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def table : List (List P) := [[[],[],[],[],[],[],[]],[[],[],[10180579500000,9842558040000,3102070860000,447010704000,25687876410,697344060,0],[-858412013040,-142464420000,104368635000,41209509600,2116664060,0],[5655324780000,4055783760000,971902008000,38583102600,1066521855],[-1106319564000,1032540642000,464407650000,19852377909],[13920933600000,6950013840000,330134364000]],[[],[],[],[-4140630963000,-1875154680000,-253261890000,-16703580600,-697344060,0],[-2690713620000,-386917650000,-58860496800,-5118166620,0],[-602946162000,-64928934000,-119077471800,-2701734000],[-11271575700000,-2608743060000,-92605928800]],[[],[],[],[],[2134869660000,680795388000,29498968800,2092032180,0],[451142370000,-76017236400,28430010000,0],[12645649800000,859921020000,23013370800]],[[],[],[],[],[],[-549746442000,-159930288000,-16736257440,0],[-11983731480000,-489126960000,0]],[[],[],[],[],[],[],[7121235240000,418406436000,0]],[[],[],[],[],[],[],[]]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper (c b : ℕ) : P := (table.getD c []).getD b []

-- Every coefficient of every scaled R polynomial is checked by kernel decide.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : ((List.range 7).all fun c => (List.range 7).all fun i => good (Rpoly 6 d upper c i))=true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_good (c i : Fin 7) : good (Rpoly 6 d upper c.val i.val)=true := by
  have hc := (List.all_eq_true.mp checked) c.val (List.mem_range.mpr c.isLt)
  exact (List.all_eq_true.mp hc) i.val (List.mem_range.mpr i.isLt)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exists_certificate : ∀ a : ℕ, 6 ≤ a → ∃ D : ℤ, ∃ L : Fin 7→Fin 7→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 6 a D L c i) :=
  all_certificates 6 d upper (by decide) (by decide) row_good

end AquilaCut6
end


/-! Development module AquilaCut7. -/
section
open AquilaDense
namespace AquilaCut7

/- Exact polynomial coefficients from Aquila §8, ancillary cut7.json. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d : P := [432140956303784775470111266150494758249537764459872,328875724694029649925203951962625558184268800000000,99905872249750837503004735821613574535843840000000,16059009644987028909477822418955060247828480000000,1534660428206878705291062312827017625041920000000,92192083527367948366837506218204671404664320000,3317969395605247815454020309115788453627292800,52419273968496416754543447015144269110483200,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def table : List (List P) := [[[],[],[],[],[],[],[],[]],[[],[],[200509830441531673010808921811014793330726854600,249196980745639049744676621290631177312502958870,98167415205894582904744847661377982355918988490,11936074145238286022146622970798266512854764184,1020026921015864571867180342205891098169726980,53205660323563219107780692161971592666920000,1248077951630867065584367786074863550249600,0],[-89913402503521664099855063243058398861276535840,-45361547111946305846838248708580849503393481816,-12533768693342692564832639180419516932132466170,1300228587334721954295435829466766237444268740,46602441230419115665938486417868712883904320,1747309132283213891818114900504808970349440,0],[98387325985749840665421812264025826145624756664,72092202718030098470650159075002392801293229544,15811642251962519050489623435111801556607619792,784951963244542096303558791111361484406518610,95607673755572849605915581435764564341418898,2371348108098647424610298793542240745474240],[16766380747924304666092419146517174184813181712,26750465799953086802820981957360057188719258561,8138530058043849134172597811621300046251418241,641083941501951391287923613427033667716224000,6953505082151839975204781702426522543494080],[9936519447194224153289482435865723377869256248,13328624972034080491425560172098042765852160000,5599946783882092534942966310157617018995200000,606960383807190319602908992366767742984835952],[162341911100963832270397621552520270772176073072,55518779099135606449669788147653843617305600000,3856884456890489513435954914171060308860928000]],[[],[],[],[-71201536787704705756634716170016789219366349088,-39358333292873529329077441012504796949614937144,-4250549288725899857912855404350239428791180624,-671178748214169224313368659490281052269968768,-34047906071699988868753933157929944319464960,-998462361304693652467494228859890840199680,0],[-17951001115372123158551519164615964991804070272,-4251686794552331844919914874452989740876658688,-1377266931145786609538278921475521244593824384,62084158118603559799806339642636438556938264,-1747309132283213891818114900504808970349440,0],[-36092310692778728165431376585315966561864316800,-8698069347473148860920043882913426836522496000,-1103238982905653307874021245837265773848832000,-126138225665304366960485120635864240774284672,-4008695503249119795618436728608692196985600],[3870951865680318797995548507431108616045312000,-514383941868933537571408111549756839656217600,-1066964480657765660819683154791788004501632000,-91331580436159638907933001589104283666902400],[-137814606164780179320441291848945129155276800000,-51600252474056624599120395422885243929689600000,-1338081438800507857618244050688521689913853376]],[[],[],[],[],[14841073286073048403527174450368780837576248224,6229915348517762874154368364582607510092800000,937540578166531000004528361508951325863296000,44246517905764968497612448449651620211779200,2246540312935560718051862014934754390449280,0],[16874695016703594345746683002801090524356273824,3856821729651107500667442293126249016244992000,92021729550941008427087440643875055668753920,19630875648925162388123349737727146294471040,0],[682393350164235263228208087002697857702553600,-1202985197824008664456748594620612289915904000,436319321309996905672769501101010949985836288,18266316087231927781586600317820856733380480],[114312800476319395384379273726314162384588800000,13966076786280236564424432807307538340956160000,861605529818338908296127168746892688809676800]],[[],[],[],[],[],[-12536093814389446535289870736277891832192000000,-3256613388429608587752300079312342493792256000,-74031788396535364359446455701108796075315200,-11981548335656323829609930746318690082396160,0],[-1546919751833468569172300881935750953840640000,811715898642363198148976697860497342482508800,-189995415746485590516558761520781205006668800,0],[-141789752376985556906779708306267079809382400000,-4182351891530308080109221346170790176504576000,-215401382454584727074031792186723172202419200]],[[],[],[],[],[],[],[-389985591730081994474965362571125950302003200,273800548229892102194612015449417890943872000,149769354195704047870124134328983626029952000,0],[101673536860314796269298907850544012960396800000,5687584440643951637281055600062741558691328000,0]],[[],[],[],[],[],[],[],[-61014312541393745099060517883571189699458560000,-5391696751045345723324468835843410537078272000,0]],[[],[],[],[],[],[],[],[]]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper (c b : ℕ) : P := (table.getD c []).getD b []

-- Every coefficient of every scaled R polynomial is checked by kernel decide.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : ((List.range 8).all fun c => (List.range 8).all fun i => good (Rpoly 7 d upper c i))=true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_good (c i : Fin 8) : good (Rpoly 7 d upper c.val i.val)=true := by
  have hc := (List.all_eq_true.mp checked) c.val (List.mem_range.mpr c.isLt)
  exact (List.all_eq_true.mp hc) i.val (List.mem_range.mpr i.isLt)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exists_certificate : ∀ a : ℕ, 7 ≤ a → ∃ D : ℤ, ∃ L : Fin 8→Fin 8→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 7 a D L c i) :=
  all_certificates 7 d upper (by decide) (by decide) row_good

end AquilaCut7
end


/-! Development module AquilaCut8. -/
section
open AquilaDense
namespace AquilaCut8

/- Exact polynomial coefficients from Aquila §8, ancillary cut8.json. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d : P := [115209471915786992015483270857652470846466202770633297569756605829688202367697480178708344939498496366058117346788282548132946848894810110092800,93425065671857723795396256837964358445954659354825488869869975797841681178634073164468403264862672971646568126266864941632801841115044090624768,30342805536649011050836687440895784744284571911314355861503092270648434745211574182358109002313053122974646047739730403552229560411378400000000,5234733251743516481583745522118421232257904335393235200336093001575816819432346464919982409785091395938875100889382953042540062939497776438776,533748468617856579565279837077593636623717815962660521555731008494648644295197072618782711124862787593113452281450125992962348542891720000000,34032742442816717931232397959996738164353690486739672479290553873628613996812830399721195368898096764935061030968123272360129625097105257056,1400294743087336647138246379458571982348014236885669170338628373633736161701793597955037744723434528310258995112852838376101650465388043200,35587403837565685604286657243472010040308301526886600256527276902426028612940808270552971939916342746954222846410316538311989877463310400,411239238324016596675568726830752180592537561105574265247399917308256865026629889511300977381186402246870298373621183572660438867698400,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def table : List (List P) := [[[],[],[],[],[],[],[],[],[]],[[],[],[42992172196261873038552368454194515368916451517965366246521624460082807937295366961945598275530271106276771479339191659015905042003044009520,42404713770286706906991640777686321351314772458929237745042540964255303370688675536099588911333778974971805037005411598523879107888411611936,16046844378767760546366030005440972188874260905797817860953299907370391885549081204434994754986782248855115110611403561643329270120250593932,2484251411220655599008009976226673436401124590566977625668403934408307605905834783815359663300499769569611587702952538063464539356003832660,228175627855137523709216311320508317497719576892059289857026099960400398692529791926334507396343324320520550417142243031950267969540682857,14060343893967457291521507186894861705540715898625904931396656780239801768084086251848527707616516796275043388366791155641470340883130180,459243966389094415787017996420249244751560715363443176617672837268354711648244480755031222906569090946952422954346573795859631154259800,7343557827214582083492298693406288939152456448313826165132141380504586875475533741273231738949757182979826756671806849511793551208900,0],[-16334575204975652968661536071865943975710946445182345179267186789480030723615982675903447914679685326554567386953490016025618000609950399776,-9116655180157629347489811069008796482625661678238738976923885988154821248208145697090451153760911511266325675613632744960060905329138501536,-1363330887660413757072882528643767165993996534264269124201939346409966275889257914927338886437915291260736920351878373633883290631000496620,113535935844603607677237143804715418153156617901287510271988661620504852795480886258087006774257801249000012407678365618059289064054820128,16611996934528674604404459706986065126697535479295782171151709174605687110978764480852223692973943158842410725656167371725733530695825340,116227159746963009186766483494663029112670562642945756779081343097051968832201028262916641955264080456854934155077813449682788301789600,9791410436286109444656398257875051918869941931085101553509521840672782500634044988364308985266342910639769008895742466015724734945200,0],[12301411546671172053936705065548923950884036183239506154411499421873022913066279894170290167519361201626299501551261625225228781002567513264,7831081303473630364924902196815703373560838548588186831219322018438190408147000935737519974562427631940292738571066447011516039731881401208,1879709104888833016639709135009601942398727957056334876826483663376659905157492009874273074329847209891818477605806545498163897445188481388,233850651535273688462453616627644314580034567175985382433041070117417484057853089320537663095074997084738244285772490849524723617008700492,20181020952009406182116085122249745451036332326633518490693622919158047853395151250406436986619532443934286875310790081874478080160108462,595931709248032013908828190807122130153811761080408913008447220683044135600500769030291450307704154728542675692079902381449813097542744,11260122001729025861354857996556309706700433220747866786535950116773699875729151736618955333056294347235734360230103835918083445186980],[3320069939157803414078113126790720391644093762053922157195930081286885468359338134630139533727336969016512484801036409925325774246898728960,3987939175015409521798600204030952918743985729302460814695552338771292779310176074697591754134468490646005777653890213614430116413489736344,1128916201250567222471559225505725658082956482997408844625140073444161347900819669062959572648106547809411873408580020417994172866634048292,88461599612795272493780632712703339030384266734976539008151982112000306121620878778401893070465500094694567781281870384100694469015301966,-2827899772439079794493474672996274110706769657845954422068081291958523365841378773991613551196438310080380790348163514148654486945222898,123371771497204979002670618049225654177761268331672279574219975192477059507988966853390293214355920674061089512086355071798131660309520],[4143828896941730201891737850750838090334828165385644758792601351505063375922060184439001712505404967834170407712398257260329726624331120128,3483149187532794890903861245820405432837437055596154901884399886201051329293925665515538747226540774954221840619412224271663975275900153560,682558943666051226040438223715897315237028304660695609034288167107914511547150557242599644621389123997760408515688992235070407202580719212,63091533416298610891951975490169260983604241117756010581502047032915584624297426333090115235942789425178145309458009091166249195444426460,5280088144859027788598631960079030588261376420375992236354096123619400707105324766091322269974551796944210923820816130670079253282579211],[90339377565795004194747832461097139703768890976047417969945216245433070333726944406885741488507725005776198791441350891397306797709378896,-1267994335173479256531491959825314261732610235058612172287110675229595388448967690275966001551946613259026524099638893181681815549062160648,76091060172720451460861500233571228169825297346312924342719370501500093364513884074084722843347116062961025070624195142403548832855009836,31583662352995707272029886796054631143281468441159615704599334043858251206556049775424232147076658124500253238123779171387800427018393404],[23152703312155160569465101172929855279556777002642305345306583365013533411512535579428975406416393765386221780032709467897171669163166815280,10360983559321001249744169459016818130368845180095962752536297923064112173599526792947829924636948654854623000246742737320005510071746606200,776791991435263255509808273040835700377738230585461859520383219923904869575241598882533430888062142686971925647109087649485347823888037204]],[[],[],[],[-5895399572733405909164467830172127172892532209574044528090219414786564967293078565073456696070039615310267670637709877552841897361662548384,-4118820717817807688000197172061336674875593909484460202681179515097351287938610753185741180078640187538099612522406145334209012886376829088,-900467145110685291116082871623091541755821517193591322000919964893408000330426895442674290071686900830300478407987021817299263442952466464,-109514719506881755357444898534297724605580732490132833201150754788996047442532733119803897722844226551887637048254494003697880405526810424,-6598473475080371156933720929108945748485980249258504685282317932454821729879653202139130104559804101273395493995879041927250368283734880,-247414181641679620523406941399582518321154158655784841757391427134866446095025383906501628026114669834129667916189927734478739026502000,-4895705218143054722328199128937525959434970965542550776754760920336391250317022494182154492633171455319884504447871233007862367472600,0],[-1379990183117189024829783537821385758677506024597648477842427753956687255863170496032633599482781389399974247209185927208267064139183354976,-525326115665963856216782391317506865613936988527757553825981475319397867103372945287376671386092741150075523745765441460155498864314755072,-17720080642612534612104239374800067401076681130876772128700519678022922074266015349807648194812972555350242158586694349779192585961660176,10086117838064570946183863614194184993508514715829502615742895820957519947183695681098042932659036971834470144910148461821935817062782728,-304012581436069621128932441099602760323409776250576801431653765269457527425285542050434675827647963951453341140764797952196288671962944,-7833128349028887555725118606300041535095953544868081242807617472538226000507235990691447188213074328511815207116593972812579787956160,0],[-1768586247497016675420618719626208214957381328987551716172084966630493079380166582125247697761241071862346342129035163964382095623712289360,-921134561036757802062642233275397499487549467104662939882682898406636902556918860284238951678520370842821725499828154048227696630761820984,-169930640545357787015938563038837738959390604493533722782819194506940336074283667912504413645311984917684772639340027695076050209023673184,-20006299370838534575460206723313594846720413156454821839415805181340892104902121900313097617748030784147276996324952006143009157919012504,-540600843585200306969985881698389905094819402986152797482939485092468389249623036056717670808899023453280137140640723494666771536605144,-17624538785314997000381516864175093453965895475953182796317139313211008501141280979055756173479417239151584216012336438828304522901360],[-1449167035740492044880846951642314405350796583812731736352924327745460191416627979445559707531198851180559109785490609688222310869616785536,-559336762994819463619700199837704491501873728974319981865922818542023614576306652639102969090933992688524866115436902886874593944366530128,-81058199010132330471275384621896011142162892402527557404904865477553917617518728974979019509036304826932892301001641720762706777764500856,-1538320535406190425952580021255153441786096149522142091116968510279092097286365115484022435573278885729733817071576537658734297066503268,-405364392062244931008774887876027149441215595946923204315294204203853195526249462518282391990026596500486436968283738093051004026731280],[-551553637654605900841617722754938685849126170677287514871264490034111209856340205783377217653894266762099984672845739031649168250265896080,-178711237438496682005998291496643423852039984647681652583847558145903380392087552910793433542376383958941931395257512179892273324865976000,-60686158029471268148529101595345169936311817238319692291357981216610240126105922117871650709675455120892951178952719156344965029077032800,-13306383933118767779467109314992997148406993783497729400157663880700436291414877367614679330152802599033321624378304291352050413449207544],[-13374743514306079901925679541428662406757337853849241806054819824253400382312220048871524047552669378751481042909065116491797237412381628000,-5908114254129904452486459036644439442618767714915290104544658644333909015373402822485245538160307536243692490095287349266218973153955187664,-291301863442240950331988462952533031874184453398510012060816989904854436074016771058147618347089953770925950530428542981989153546839126016]],[[],[],[],[],[1272744126202219280273574009959640725274166831982114685671375238552571106322288841232404366454101166468907562623866021507897706931699949520,727558219325277210912282541056371899275261423351354933255566257103606516235784490945667492829125500911870030509587283281221265842664397960,127568211392115394215467592647720984439183044648222317448021703266167413614305501647902937965189856832692361084782512480949246811028616480,8508153352263559063206961958605939443385286112872761707036867512819752141312902588588409775576095603680327873827264302346334752246697672,357222833028448331940224910198373065708248008200646801181718872276704560465339286136424149579609319505675481169080187727920207633196800,8812269392657498500190758432087546726982947737976591398158569656605504250570640489527878086739708619575792108006168219414152261450680,0],[157198286679583767818014244356556770113643638798402259966881805862468154353743161269043435873295095543652120940460157038182550567845162160,167959140943013724485029579644447862846617657763727363736146164731200825950259808052759142787418227710012403019556938604782779424140280104,28165363267749854195490712908763087695690412822775013893158262024654761665347087385082928504385575261103638352307768345052603647314956376,46564844356885088820868778027253934303644356400660651246146862808348259466800457971510486535641998647029809788533793891505832392724184,17624538785314997000381516864175093453965895475953182796317139313211008501141280979055756173479417239151584216012336438828304522901360,0],[1345180557189930903264264138479423993663902447339583673652632376899241244529321344303673580502789388980897564355695199965863590192256597824,438603421493812087485286344874845727501608432044231965132267589470177381471939351600782148770588803688139694350704888129972333894813595032,31512011550987945394918606551181454533900707683416862802594117642344797898503631157214675233188787620775023791427630070527555765772672720,1619933419582933659579706941578068654835133781871259400355605941140983899693104243190179596237904849287849674910310665406334899228702832,67560732010374155168129147979337858240202599324487200719215700700642199254374910419713731998337766083414406161380623015508500671121880],[-148227496802082731597779014503545450279725490142707598843586306077570467660059027631109286283047211912164230393633845304900399667322022784,-2896217462591454074352690044884574525603368343811180530140802935946893800709529322971855018501911227215872576155104568756273667604069640,8819957858625400514575699606041478911178478648898066150084105315032108368323532206552303882247322576767011109306135923343920786923352000,2247107372891639200612594556252731217127854462959282286109633143824337065671105483379883402550762199611281364892035812468952758232793440],[5953301968131196054096055818658223637533178809216388402093776778923470687193183390121755445200135148186688057276853560656637541107436548160,2285523291605098067681126205142499653425853388564495421639568801898719490012490466243987462027958990896116227929093323008070128090436240000,83701746215308131542320881442936997122989151900606340719810861745184243373914743210316631942686402260907989056088695419359823866457647256]],[[],[],[],[],[],[-380822546715370772582343940472442262029698046849824438703807723344845395291409837777574191741197577165535255751446202365393796627985875936,-160160266950507746678969833679048213500502092956570457119767950920707901800505219077605316700124388801121011891733151633851517786232596992,-29399651379166456942174442735736817225112899264296310252188426234313632176816053232039591364634787952840945061956101103270365219966692704,-870772408351075922641065402522777024156286458640837008008511896744443032035453443629040782331110332764016842109448596956122093266058816,-35249077570629994000763033728350186907931790951906365592634278626422017002282561958111512346958834478303168432024672877656609045802720,0],[-712042300135280466716268472721715291121790788462572064849961497038254769154378331688765226243086011015799523784357083616575733877759744192,-232507986215958476827637620474592332026987967410080854494538536704956564522000677472608222176180628413071439282127866618191743858265408320,1740586260446913473243133712775801245002499203194905459721123020904057105189205397111413226434089185714822396241977914679516262617806912,-370123843386024103782431391719514241834402689084916246890980773021457785813730037140061083470213161374401517596073898608056822355780544,0],[-11297199584598852048423970238093709153898285148505433942667972045802546171231663600893674373814167626002810853830600812311485986998783200,54776541099131065399231580650045706394539932341936501386634531204604146093217229892478995507835864381101954781831359345280264277079705600,-11504611800272261793137372096601982472599369948121629938943998344342260288441621076882643572116076873755319531401616942537685290058528000,-449421474578327840122518911250546243425570892591856457221926628764867413134221096675976680510152439922256272978407162493790551646558688],[-9285983822566558766720355790658010991974205526402603817639053741152597168953220733327630915059011636115502902056599770934031298681360800000,-678686384966326535864301661646176283954746239915601329098331999784733393873413921276895222151821158913333981860180091234622976843488960000,-26928561393193823890569625008701824326678840113894841550452674857741884332589784078455344510793821314375332660238728917259001626032208000]],[[],[],[],[],[],[],[637017605116319718567031091811956036793867560017524604272770145861100599851682665234847895843826826042000520428720618922240628333089200480,198153598963841014620533334632244280700282241583131514307801259623358759024049393751759864970084127470927081516156798211969643852892096000,2024093230255238270763136468515885515382529389562714344662241241175196880081746196419477985567768962077268023857292983129898347418853600,293742313088583283339691947736251557566098257932553046605285655220183475019021349650929269557990287319193070266872273980471742048356000,0],[147597954010010648743807609696861084597428520920298444512276552743853022504505227035038783716735334406486283210834152541990212083784600960,-47268100491829071143404723118759315219461072115257099939587402034810424230257204119818781567272537620708630922749893623726845874412488800,6806946793389158443780935122353374573722565109409546865406348511412389867745161372746663662212539103241104518837557476812334940924247200,0],[10478226019451274148789781836830299912095065910409317756335992549818770697659147302642066494452057500069604608042249248936092325275614400000,269699777726024823954214960361781813677113145592954054496873493817649180753296993713112272629423602409914630241020444681802901847844248000,6732140348298455972642406252175456081669710028473710387613168714435471083147446019613836127698455328593833165059682229314750406508052000]],[[],[],[],[],[],[],[],[9931051063735928874320777597808411990324580853152357177198598566322786760612284645947188363083443006433057501394596668733981707697904000,-10008611088195459027348961188641128912727683833775106099673528127755813781263937419482991947009632708434409629860573662165673350727107200,-5287361635594499100114455059252528036189768642785954838895141793963302550342384293716726852043825171745475264803700931648491356870408000,0],[-7228765828975018555939208693873023407551628859890125655586671532793393172602430085665253239859207328907973917925846509316850279660184000000,-275804387749516496796089970728431328606487765967970000257649822088726690940245604078141130903150475001678582008614131046221138339010112000,0]],[[],[],[],[],[],[],[],[],[4615782450358915746543231915783129104458931724974109752636324028663501725834153717043260242221603256889958104361559535308436436950020800000,259080720144130455905608297903373873773298663496511787105861947904201824966776830392119615750147433415528287975381345650776076486649992000,0]],[[],[],[],[],[],[],[],[],[]]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper (c b : ℕ) : P := (table.getD c []).getD b []

-- Every coefficient of every scaled R polynomial is checked by kernel decide.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : ((List.range 9).all fun c => (List.range 9).all fun i => good (Rpoly 8 d upper c i))=true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_good (c i : Fin 9) : good (Rpoly 8 d upper c.val i.val)=true := by
  have hc := (List.all_eq_true.mp checked) c.val (List.mem_range.mpr c.isLt)
  exact (List.all_eq_true.mp hc) i.val (List.mem_range.mpr i.isLt)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exists_certificate : ∀ a : ℕ, 8 ≤ a → ∃ D : ℤ, ∃ L : Fin 9→Fin 9→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 8 a D L c i) :=
  all_certificates 8 d upper (by decide) (by decide) row_good

end AquilaCut8
end


/-! Development module AquilaCut9. -/
section
open AquilaDense
namespace AquilaCut9

/- Exact polynomial coefficients from Aquila §8, ancillary cut9.json. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d : P := [21653317934063129083755437197898723281959244542834065138598938781658501286043840946016018623523258711161160051263351442551404014621579006419278349959831062302898256351281543747893949873119572195244685303567354879057569280544082000516781088567119281177436877382536768094839932936383153861781483131903325902677312269848526141443466673809664,16685648267228201792187874383576747536196808633195360309131189820138893513515023645159945356952199044499570087835118207322323499014359543078608691876957587730706997953099770386102959875218849230558810832971608470912673623963578044926734759341685226535369398233007942930752985657557000120960786783601996572555062447065051732009499495742080,5115351188653658118980399514956996231754842325151769150308774246172801758304150900421835449106678776814853263890813965782773058401342938861595787188322675772051462933504959418826432242075659249500383815277581052286537568606454896015456444661088283050166998991760833071229384210657401858217736428210632582371963508453040226028522991272960,838008519263648987862246788466975657141667032355232334059741264794042492688957460681779881920649844802594909584925457015388743912633697943725764050112060986804002788704646123947145020931399113876494441488698813665683009976381263478184031186532104322959548779856379931950569950939804169078316223998524643707934785502968086568960000000000,81544813290826181419880731566262842125169735036991115343871860477907788368575063436548944841294287546718570809707908017422986909107126573308706633025579420678340044127730995569663025242508986447589524029074804219862753029911737524726556939320364625582243131795964585472274519673381201170353106743179589699514014932416575195593540618752,5022443058026611994506153191679393252025412224512491853979413500498753268442522467150568169358476437093683332731126083515706249865475509280747003316069322319405812445637579225440131831738414209487496634762164780773405449053106599759246240712439499936792538610404639144426963548773387200116724772452836465991377258161852559689678059776,231465491177627780717531783090377652305543324362348735306657813246359941337658927593937556763892576823567596291272165145626333546681077856807049333778493371058197060772862218030327725326795178327761991518652754668901102352881234709906663742995258423062801307620151406901747303541616815625948733106236593836929619854784756850562121600,11540065446887645999112268966663648440974294688660621298498474700708055963795282161229405688119465228581759937515016079345779756638737583638591964816386033658757668212598547104157282119031129378807762985796158686536186697696414983822955216324303715078859148248109482145222078630051092656003042567193313909703098434503897785757785600,584127214088688940501743195958973516260447738654238930975109550435164344467977098272144449648256619417807214228498411081642441902171965494714452253685953295117470600820265008054886194080941427483838166707083994872687638693090596029090957131559663861993167008141128767634687251416993565717053499196800840082298054434293012748384000,18170146711896308744092927329184681613173109035702300910578118714991152181929231921239034337158658151672122604302760328945916544192423897303022556344481649516945168065821263719164931425705115772583029186442103452490790936325934362250983120198903042530765595975670154990107308460084220534365774575062430180965407544513402267296000,222989303256370034202291714177003323470524351894179971354359697273895882124804934877494404880831558813754286712366253233686343875325629370667993067035679912392951288999441477078840551600094695807449959140036617627458659650096876267934197992294014894190257419703122387826749080229938958583938458738224172092284814066416126384000,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def table : List (List P) := [[[],[],[],[],[],[],[],[],[],[]],[[],[],[6900990137723078109482754583756997746516121373574283175252390750998869368654017821503810626402828857871486683426862615081529055172408258227298030187680802847037763365179428166306246691271878942166781881712029102320785819752296356884987536372048518963547860674551155592055153307408660423546087525540800002749580245778320693776388846752,6030759652988832008527342192212968617850660869340321298088745371290405736753895120004038241761730550040832395428742110275475968506960999800711571749537141781964278436333500236803864294552971770705178785301538885430726526890876566909511712102966404663782160519886453595213453338156697601474581879001060997679785283154323475306588684728,1870016560388518320838297852129224192369107397921975317507076618670285466209016663752607603119963259206472744706399625017908559491022044707201565771108483994969511528326020906640045989823654357610997062649037956885310823399719364965755066672967445917241535674031434460672039675122198565642134772888097450201479397945727553699295061128,230349050387409274600736248197586520216162479885579477738157390102518615328033032114797254573633998634897690514351265649932647846983148307540257409678176527670046534263692753750968896006243037598607078484900317108918804014049684636686872240271195066082784387721658014092945454634956982643602110380587351268319512846951069977985265352,22186791282115504504621504439388722241747326765812024185567318865527366579688903086077333187395386832629583751829331355513418284020757769619661112614898917229813717413141610862439748280629983829710361099561029954873960117541481037151220522247169962157403258074275076199126857967877671846428813379573695122255956660173287129967904552,1694655212249527169809466227576378985272311374178923847207631186761106690868819173771835609029874182183191169657454426540244810597891233407165468403623629063112005457679743577606154288636123430812609994285500698289087872762386924178161150509033586136703311713400209959893334049288063172766230061183617192829824084370103331518720096,45736481041424929980437715608696493547737527123636100176677428298188655885037964077025712212204475106877385482484778503453709478256292924086539710834328836057882164853720413495029390745965134957758979527141688922194288447746702244989781633016435950194907262682260618460357838871256309483667187586732726169675719791766208722288672,2932313661269982725553681588615868450023832801957529197245117677845309340724157931827347495203021059976612516457934694756360455235202926933861431516634811798884238836529269804149790544475998389191015565714915506902853957949705218905600578881866260843080347441397690385546236637913205565908185523896344582510723498515735304494800,167709802169752701054124358449258205161742269684185856854985467446824047275711532887789638015036049223557945844880778804053099235187824460714315914520922202475062493053285139060323467805127695655269402360385683851947975544767866818436782987169444010503220738478492727632076392599063273144510972725244946441337351296731872400000,3097073656338472697254051585791712825979504887419166268810551351026331696177846317742977845567104983524365093227309072690088109379522630148166570375495554338790990124992242737206118772223537441770138321389397467048036939584678837054641638781861317974864686384765588719815959447638041091443589704697557945726177973144668422000,0],[-809918195540525615347985572371301065284508144096509130354644025618925984561016112480214645896892026789435171019446308858301379227792143780849197639123405890771706141051747827276168610288832683207595845849929249617302028572481309170790480192170195195293146664969420406320527094130437665887000907436691080648507225342030988073254140096,-967876849228998003418292868267961273180341347777415173812946021935828175067027981832748729502488750916000015496958345486507515864467619186714152768266117508776860987523412749283839796176274842791638810489134734574378049985134905788287348043395606064987023921119090257999494515680240154765277366898677098011957300576154606286063520128,-133240147370296358500820556208177180168646832193013729620398521789316348520350978423149811282743526911389830637799241172978407591949734677418449876817134292796942597871555486931784321225086165605419315791167820960159072347995106160611726812175762075541244660123787552933377227126720580608373224219167118131462011802829101145850473336,24780889966172486559080774592205984143974744644666575915158468530550603192451095307483687868864211289594446784381650119091571604924393604126933331406090176929985956339757937296280587778272802626246029318905955309288356655638280744664580759743539349351769485181876207232697329357274327562169994777315640077340532691871899945396406884,1721104080158472715088457621980792079342883193012489334767990430103186153357117310406078080712615446998630516661380204021235176023942375905786958172900179799472038479415610009154213179022646476185935705031016361062582045757698381697287078076139201989451248765522687112804501910397965678999359148494006934866640835527974019655953832,-38987969095571583739491404689511628876836158834598119287243736600240090139717264125178108157188197880409529530183179066286159799426402875075157786145497802589038727184683800859566297487845268299287391774918572170429580292126154071921925384316697824394203625151337890704028829143657910729629612776648903429135297657135337440143596,6689401272031499823951702008092927396538536568160565864763296711462516569345262023050919995574776848148375319076141374939255651605986558079541006824266839324059325522647209726453257246615518991034159227074760466256192299904311481156946819293339246681235734583823949404906226964465000997395551867710173154755002252049831298329488,100150285031918990786258823164526685553575664505895759362187900629077693254140843865598503491758577473166031895942763037766413795519287668251052623240565734264444859265227271018873458670829426942202645622976916538284876953044232127809939880351313157584186214268945127545246016794005819061974548800163127733929101525689770494000,3981951843863750610755209181732202204830791998110356631327851737033855037942945265669542944300563550245612262720825950601541854916529095904785590482779998435588415874990026376407866992858833853704463556072082457633190350894587076213110678433821694539111739637555756925477662146963195688998901048896860215933657394043145114000,0],[491676694954696545302943926255385385891897486854273174639430213393030543857720180560599809351331016675204716793931448984352394342616984269516536281746627674368888254978206581982427739475399316809780361817672090619694249713122418835314113291109025947546712742784447297232280400989487421983712688255511013452488797398035032638898076992,417243692118979517504053702132402919513626554247001068263460280588047304494966956612661544929049101107361908210409516428937518890836705565158825470456393627016771712697869479788489355161301675368066464846290889591012069673340129348312586135109561602399088668978783648838508099540237393148936781816503202084822055140182976422698703808,119995630815618960238276795576076220067420921094210150239795240453132879258027901960559871176505331429952624848110173393095827114249510813313857852853470372881095101843001582373486465234436670426084768900858155219501775820465696880974545013920101801364231515789340647502637111069163121264858377456127579139795688885399446928916906416,19912523230916220561162491848915017476560417326204588222262989925225387394260150864379709167736666354600689702193066112798196065593334474685568291443853311647006845421525981772167733245912976054962672302471006883460244359001719097473585053566209380725295393811043831954755963662662379199992768114057674958963924388414261973116961168,2535053278709141861634311436505754516905142630886712073173266228486131291951887075769808288574903890347022677139617898790078326534553639341342829305975411690622236564568943959723899691943900890821877478409959365430918776735564562418618615495888799918110982134215524741912977472006631608748838878796175516922360016849034948559745768,16596100192150659868275059543594171465658459753838042924317900887656695431314119926642523259350406957786390178704443748794180495407310263054966854069504487560878070630912243950947887083383048409962457923860984192067440206024626112932629733205491003942746372608280446694613594545459141188098517735973839946942257587036101070769840,1316747696019487214307067054273314037719978493402096420908109060408377168829601971891690153888989498949095222461113508282960855697369797502663848885722089264465578970276933013893379688433030402974386767915159781466746099995488574016805407810708137150863336403521188378900406394654357668592995504969136011080564224808921597408952,248367381442403041297702720484558656511166255546670145083835715285337852999794917643298157529612887398974932786106840087934916172967870682484738491210710120478013672389856030585166285627241575941202122432326652461298073347453862186853504022054676232095567634111298301993581218930969214152489198953546257993681904526184616404000,3981951843863750610755209181732202204830791998110356631327851737033855037942945265669542944300563550245612262720825950601541854916529095904785590482779998435588415874990026376407866992858833853704463556072082457633190350894587076213110678433821694539111739637555756925477662146963195688998901048896860215933657394043145114000],[346109141414637691613551168465646694036576641187023234803050542387359746193864297543542996660422798516489025248074967163835080047413916304944617842340635067208039113073965779240415138849148445677850869447842573514683304500464584222127064308663348526113511236855791760471243364719295088583239680475889010567627862872059023438337537792,297041289129094221131401403497291356603946521969988452695750936008581870710655002951999000960848866638093258608655428289598268428908533558465864694580855389225646279453691438905372497111259563771635973901426060966522076100593058149512825672630056468483473900310705351143778668049786437765887538331340568339880540322872458413224901840,87467264377362811856267157842154296679189507439536998705080856329043166872298275035372699125831802813114296083477339039373403439804130266885718236984951230196218179304956824110687572486100874307862587352960633717506658257834682795196623032174432995035359714046419061525256815064640320329990836576519971948395221110029252433470375072,6191336615210169600484642839235810361009568568634267538231456043955154285041081063612216132217172457796101067706455611279497118163688202183527814785156063460537526042840983782431790745225565677036590081500890995362768548955834789476606394004656492327969023138811570339107315564374622731208042970128484644312441291761745158621253064,-331292764667867763962857651868395424912686850822474003743377877478859937943015036208947538316295674327717858363490116311765224451970563289306212058036658406917180388461181036687903019354130924123792318147735478965590069871806858450173974823226868188663166773563079812265723400181131132044181481589851383441495585400189389525087176,16982565460921273122586019194630960030387965542339790035294311392578435933093805727916727315596719018686400387896329756312761417042300317156517660609381563826913037201522382513384700263102942007074279783522918112420037053475629149586609051567267386288983603588047907076709594302276051241853603529832892768707390160492929900196464,-91144502895854579923875777889680460251127946984802680007209104321781358354419331810155747453735671666520348157768256480499366556540330654859170156744501895604606269776984311971273580377315573733839264406081181872099529169675098515130474266395262009490217125035470605706412735857823681235947678678900919693861633695268608986768,15662343919197419068970489448146662005667781859234069416556216832333163149242251378300202247582216630966074900035248739032731296005014443892156655898934660513314435774960770413870943505244746491237556653883524333357215380185375833104902001839698665187172842574385977240212137778055236376729010792327650182672385749903037448400],[477983015762599032359984518164987661353380646203069296860180925558907397144030504125556040438136622126875056215071909421218584912977471845328120689262625158996280183440737891724214756349444740791547508301736482427265452926450335948018236542900348209094205963091548781550220590952659095170574987884841674373939860050523747385384931360,313843382884295052722682873947903933034785451954401337847663133316210975595364186150528738460398179324565477197174463849602924586707276489971091482373285307032063718964516827341881766887023379350607544608488391179263761270103666470865417291757364770415950402615925794871190922656924748149986505646599694795702828939232492323197183416,70310181128453826701517227591131205495021641074454814470411694661981554902088603323813359508148999868204125930254995916508576324411289755216770559950971930216143679490354286438301823137672309226757625549245851803282237056322993067096876081635489450068432953159013463577211447459710139758251822587742285539959013395512877162018751112,4646390430338935811548639124441152675715250965808541280257920415084610543494750532456805908440630613209626426607500537599484325642110629124719751925110105949423470574870775209100800658486040749577324709810699385807119939702981461785348502720214283007250517563656983089732963841291503740724798115641237275872336305216103104048737696,-5410639373413752860013895068931067156657629231310761752485305439168405810761139091970554686349445886769161361383454801185009542618756877352967620263197731455150024696756500963609430994577843268277413727075552417986507757708544349847873637801630074355620917705458176430345990787540306840561906652519005118679740502455594419124452,2215520891864838442593633886811133230088800237910272922599656795830881636427357983131497129004055753380720277924556446482637745537614723772745441115685992721874981912270129992221067658474782459880308395729235732071548914056708460504550761599612321834287072264567239468695208372920613166640122038315113350046425532604259329492676,1462623428072115981823700708533414151252374089437764555780164016262954411094736228944838156911052157459212060602897055970170042778432079308804079545975099571691489589064851459398932887500963765044979130883028836196167548735930446093605159083420313114164189983049690340906809043703947930166154730657520811584640974614809819900576],[-170566493946021512841044592217831252717998229410526246192029117300263138271890926686406755894989244672540684422508009129461305073828573195113541437595343084356220456312195900668950795260614976186697076649912547606571350673301569215482048821066271588894893167849946819345716795929516587078947217053988121729626691775080345381153356928,-12020957654003546714654459906987057620715424329803259834472140960171960190627548078940357349448912611040439104824142596612577938716044741824152848234642785823721987187292111728686036599182401512772841178575336812239341593370288104306926306936454892295283426298857878886829631479213064251883631355797327507839444069916854065872600912,12409636422500962955508018003438642980375809540874899348434018291426871974199679160332563158791288609060915622821090603743597702784369745823944333755503001195732087057983767362583289761989133782752532928988936429614415935937646110926681756138648802677081600399839123260145369866898459869501776875040233137930895063556947927692578584,2083610551196314323433504987703969821526403166301795467037103011381188012800669066102021072275230006916507934478242850835577704422670902283026034966954020692838357627280432524907428300188765248859619810064532886932463393563592719495175937139134456753878810720971062796471994718134359484731516768924602030733577053672958723447358356,-134436396475633798237223539564411996234357284440274903868928769961496020893794143485890358441651346235750544177251759333417978039308318166821961555993737096217381212874242367948239303496760583986111253124634140471888776585613070829554637538499986781635678189664101830786400760362718082110243897018115412009465020636560122343857764,17295502442689173367680769096272273989475964931753847121842464341547469708945850052742490426052351767303694406487910345650967739608390123234695993181801945172151287607725408246975291422267352924212679591130223263090574249378826376638007112059944952984672386534681724781444256967683741198954450770550211785644806971640465868853292],[157229996536837433611681632607454433407663841376697183276447056354197687668734842983874935414485310520560559502620767267941003946822760650236929282464441708522662562658657815917497170341131524364279660466278556834641638421217129305416429547859875021707420681447563855205843259598046021600200541393865249532584818276099600896050098688,-24693817873087930519826528163754047941095438154499038529740735043160166106488596903463949891505491453031582449579057656356186229177410686663175178585030613754825761937235714996051054363780981800220901532910740007739110390332813305488254859738533379221603972346410935577741913730279299686403324993929955046349513800189299360977311360,3120854361615280823321451289539094085102891692388444744119828760516704292028854993888377673971322510451689938887132155904319175456895909218579506702249056323581829306625097696944171053804447724482291444627716797681012744859409108747489988450814357047082419401749617185321365677360405553268108965781729663975076892706163905450979872,3087764844782825326559773124060287642209295827897161578671760928369689510195420170716173124434605070677849584217544884385901082190840484371539760199206784149885878877046454366860783298618992969795970312321809468458530139215798835871160959751347860683158174125598307189232462719283367251142410094812212633163302298840159026714582512,327285153087451106721014592643348387484415757520255822902503410028610759573533963221564350787819007820728740849918923073526420944042224690933822275328809469041738765518725232610813777601392907689949767462138505892933900581343285300049741032595144640002956496391321137717549683962954453057215814786726680485896387064547766607148272],[3309855167739446498067723939727334250243879652646650454595396388253602825265153849229596611088607329941559371535689179792069961137284276276773138138297355964094088674092445888170476018960022464528806034431851321213531878418411820299397870391239584923584973105721579029102562967754469726569150366698015484103977648755417027747308261504,318757282196122408432727983734033320871824893230701553655450170715012295556999885937432936688535663984364324921804266696296962405892948472640796240228131702345781716475473852842258346731082150600120114168299913555146710305460900817768805878144906779121438118537355856845198075000699199659633627338604307233364876591392218745226236928,-50244359846394251819569255166107462091961699391424842198469236956734857789565258637969894239611901834804392962513685506026500796012016460937226503299687028602213256191495818680883230822900203663026154423935309883431509906250375161854061016919302258182694428219193993977130410487674051908117262745098972104891981325090387554736603136,5529089141666791766607901913018975673018138523139033241157953460567819586453018855097759081378576911531480448774274624679087088901507608775777822239948755183761932472218924031537813983239593835354135017303861833341694881724831105257157109862546699127987912184389956479442553834125476589814890105066077428371591216333642063111589888]],[[],[],[],[-562050371664317121504817114337593082199837959078832278860299902810700298619813308584862675226087198416925814429100756251290521665952762000075483101325646073993457365671477044783490018874472637162989011103686345065982060894648481327757443824378084568515481436809123119098504659116126482209689771618814137442028417641925687263133922624,-388907492985140830846577252658667241153484316147842247613739922705313518065277318023749927253704763671057296997301182204745683446879618321514991384903696107276578488589076592121329926665184059060104517408262588537064787912968591699327095369301315585831121476451047314083889409793692510209814251152910048475294934509402141342169200960,-68150767921960175800167304419578371629674868034525817618621402063226551359266424773652541012450363582205688226433682769079185051293581210435184644052519932415665004310100354958036821017588635625074397750497612046830402617274212174470395173334848155736011075165915664038438441225594204465874385568672192187261935553214696332596242710,-8468809895413737894973059486185171328716498770364524139877666967362016792559604038019574737722051244675011000031508827657736266453967498022913598582935855022570707406273086623830850620393448023912062973753421085526083293241145517619958157510126168751056435286027400571939021659935205860505645875571614617240597795403536965461890217,-452940839022517296405294037988477411854533899442760419909711206531612332087334737343708166908352100516628188144887664713924836629357088346478077779794244063301325978007680327886369993881586639948160923366420741689040651226542905582068189251308379879081245534996141496722447398977849967531257219689729997106768118351354082308217906,-16126271424686410573959731637101508394194595794877538022416872838771481018758708301176178898778801623901690417509359201308026963876743217595938894766967040245661146195667212904604344420399592238768992585825360103700883828125983357230679175030665689624417461023600378946558094502659239825756698432259451409959540250942965660808321,-1458695131478360935974705323494581654108803775846945113092663941278536745389853117010615881607661255339332107024648034585442358396616206440649375533959361500405346251239731338786799010657928767040685165656883477114098500630145935717803050770428793751040685097148031705021344747785978477317418820093263763938935991930953892506080,-71057583417722333310038649284670986056016686434467159480935856304260230588126676822507398958340902545266762594113401020795351830785432936365705102436562538132564932173367851851107317139427526554564266206248068179014547651761350342669600025270506033631494359481013991745515977332646113065314695348273791543526205527260865424000,-1769756375050555827002315191880978757702574221382380725034600772015046683530197895853130197466917133442494338987033755822907491074012931513238040214568888193594851499995567278403496441270592823868650469365369981170306822619816478316938079303920753128494106505580336411323405398650309195110622688398604540414958841796953384000,0],[-148528552535377103704769949140965843528875774899852547883549066396530312276076016163891855270023130421928081065803037230644649794428443569385631100790485036403174905319868710468359834180797097083962898033305638876063763983544544423914871907622726132504723262175145316103863821243122373856110254711342658054450853439774172085225521888,-36709299066351772353282524168240088604245622189737333024353365050613798713791868026834817715595300687466931368345549777124001226345676596529341410739226432253093391964987922847790637602861145450154634239614969206468154158604107107775041013066285064484682559756167333953015987997720020631136799339444961353163433032666416760422095712,2733588153799057906448311233334427668046485924484260361250518815534632749447716814584085843543446134226917636244324694494980604225299683496082863017308065061209029646600950503547921584729995972775451443219664007910825385953646655914387398000413767267029390968866444608550669924515876712497959310140730320806411563238337633649535452,2103222929958128343983931916123388305844562995675962027543937639259839720230249205333405580167438266890710473213292553804304280459262391548699072161551193692757941970697001827829131773905158280346721038637669359645021156828117119244291817336214649147842228308248379951413884219243594777153183859999477125239148205133994193491445630,-107524791341195896218283435022458351720735630281496622670632588604606407279753570562477015698436529512703949256027242876536096342185957096641843684750123464240154726752937859727098681720764633077574519660301882015502693912556674637006211345648506012998505372931721616877403971627283190538359584950876344760234385928392907661319382,-2269639963037627650525637765999601186808235749194491476758929286893000881561162391022821647146752127497362468543252786112686027677377300368615527775037024801140127222253313808162646678275991490830054330354978917294680015722315175923945689259414216158749499728208941427098684230933511619601448634045933539530729163565927204188288,242055630758375997954398118873546336183382091960628263610412567630573850773258970249305550463471321470271240889275548365919747995402398103559336268615227166939338347239074976068827823221165496470277743155605784022028622578461820714432401584966629315866097442377805285412436897535141741838820626592114407146457583543108518512000,-2654634562575833740503472787821468136553861332073571087551901158022570025295296843779695296200375700163741508480550633734361236611019397269857060321853332290392277249993350917605244661905889235802975704048054971755460233929724717475407118955881129692741159758370504616985108097975463792665934032597906810622438262695430076000,0],[-143044291009382024163257931047417080333075726325985608141775360926288110332824590266631443094961135576480846742955137810460849127080731846413689463739865321772367895677503993071838069749194825880664700710092737212120124720803028412203508252885759476682967274257685507196232135164020653193819876431783831725171030566892316872009978656,-53260129447909640162557691736583537348934923696538766929468442341532798015149501201680960833734357145476655964418628850376056703274907772696792374638471348812453423634413332241361880565330379032282707020018968300284643991572202045947183483534386088109844024673820524305485300748788795191836319614916425465526070489645930366411683104,-6897867817441778847916828706735935646750454840091421170771483702734319564919855623347333181044030593765589117164740898106408489910852107647693665502406715318032219118606700452192529779818751105711062771849787102199869594701913692019252880633260081489273214015127841022892016439693512901934558701405348355761059517508165648377688800,-1494161553529139860546243277612588838652432618251541512239050667326868089682222457985701777146454721950498326203132089279021653342151336618037707950311561381563151456256081641930246199492595982013721392389783441417060759200939327499376795308777368544019937273103471103117503156773535802035138389150677302563681871064645770897541924,-43768697698952566603057838612495923593747199410367812502638692300941082834692077304150273908793199424225292538218956931224030181324911777120668151628330738342151815284370419553705109081591846496911400121462909015875959718702978050902585572423306429029746824510162831311640242394982024217972982534224389559393085818196205348131122,-2244439962895906056061375278370064429607706468855025926764761763281959495371735373621831229200379657086823786779784518467144509550371474349696790256574801709831971305517739660818863802557018932379732728665958572341572955808988573489215321359984786729203549100368929406297467352254459218685475385332211885008446983779613270893202,-135967526249039918357838234124929864640741854304830019176745463559652210592397223430102037278013486443545590451319428706250118778081889675751684919145154030498160151736807251734615869921555019976291275812728682274505169365936108811197382379605379754184746039754904208042487316120959486070683412668266606526976334055697905573504,-5132293487646611898306714056454838397337465242008904102600342238843635382237573897974077572654059686983233583062397891886431724114637501388390316622249775761425069349987145107370139679684719189219086361159572945393889785597467787119120429981370184072632908866182975592837875656085896665820805796355953167203380641211164813600],[-51379553095467714754247723130285697038454453387384369335095277716616965363791337998983163410288826235061102835546685728859856943833849331902389074712466752651630962218959004382383616839437611646467865722366766204656974963125958293202971029440163849552182525877499430499490730049418534384864773279753267691558363940245409702605652576,-27078329299093443884080949132906203842978639519221105793616464791825740619489344823707333048828126113448263271329618566128911523501438082702787526225401085303377650835777125586796156445846058527051294300076743166357537408667957621607739030418246843161913480062755517723667873783840149242198545407314151892924013749896515779965781800,-4757868140095392876120771366168088238562124398591712730006074237302569555947376639291273065594249362649931293553709296244311547021955242106132361150311691562825189903510409959879398383137817485058655831987002782397645120516908180929180730841588480811532595995213095337728852663991055066097492684268872129415771211776054374595688446,-368558787370426577291336410487364011439529463956499334840447087394782542456594245566105571829901925656693316267886560944381751664515647513933256617162799653504887583257070486831843763270483178819623916006825972435036639511169623790210316274311163144325038445813490219856317470560028036976599963306252823819567839512119607583712441,-32749938776179361894542430998725629169711255540671343676283656006341667619919317126150452156832472505257591371216926830813221039136380488612247509740353353406531646044402091422802393835689364094822670968024468317054415918538418122419675784061318799220436761589119654249266187134322533827678369291177690240875703249729641604653441,3171994738511707661993918213296003123447622059629147520090712312975281616995334647448123279403925796882427997330567646265342564481100982844817879970118296014699687148657419592124209084131334246634049425839432398270837221388001868800202659662879106729952470424883726846854664532917162862250432308729612246922237976976199020933968,-107778163240578849864440995185551606344086770082186986154607187015716343026989051857455629025735253426647905244310355729615066206407387529156196649067245290989926456349730047254772933273379102973600813584351031853271685497546823529501529029608773865525291086189842487449595388777803829982236921723475016511270993465434461085600],[-97460803345116535394491976695422063489167150055631107569362142129032147916437476548488830955043133256528046533649940343803611028187934010339502360839743008638323755951978447537642944034844046438332084157181258843421478718188781970546060528165150087185756391597818454736892103465244063342064084826016901313263633763628391675006484832,-51832861597433069420282296974419703188417856933641563039558568463179265392891246568242271751530920185229956274840889568685615330441956379135946422740400518419561466899729081065847489540871264655172253588976475334911333241881191832638044635480145255773141404220050712185907198363708008929570647665952408294041360561015550494905121640,-5409807637036766752877467595374164886168188147528746166761317297231493582097494300896234891944809958474135155186401169100132417513791702046299522897735821280170495671664760754382875510218165167875772192773475211295540246429782395436181128636417579259607953195564614404271601342198042700365037640496236767659245546592266776700907032,-1020287636556761406743731690738500151376499504728404448816537294636345277789523777290621555184634733213849444689436934794652039510980936116557451377950264487159536265675386956668068394159741611784065298542241037725808356955751179439509334054295354751428202866534030285392732930668143258852855043081465208239107345988052787145764304,64646772622211025828449230612644625781076847546892168822893190447658155599273309347347092959475139626969882401141731800358230918697824757318442727691372041369379713787478222939371985964495203015932894282204918640595290206516783751583465721995369773585902336404777851236029119955567482774752811654837667130456275493868122007560849,-3618278409277457139984800426567875363401332142263799491587069174796976278923485173819818487932679075452627010838466825316990816959894041274403217010743210475685977652722533043905967056626998166503739215431876001293085699560846790596415806544708731145699811289307910762654396433777596138187353937467653066193537500764858227346023],[-76885194764991736401583906875583791464086852798685226026653182713030487098128131471386159569409806940059673878624208312818234447599982303405779162918226997313186556405985816546025287921049307489470580287996529775537872150640697684483081105785016517671922011537387836806935872897319732446606597068999203612838520403520093797475183104,-30263353613470556208518026857167907201560773867073662702503594842208715919185214629535852525785795375520558505692250706603819097159475509184958591077560035829260611604152393108492470813092738424145391856472042492599302546129012362413182810591159190192020245536983680074826895209553501567824369876691791047372833141786003317476626528,730025325108072169913579738779262702278085430476390824798764001115081714799161660226066365481759696578929913687220081379659203694490367020243470074567326374572425125471152853844734264948055728914727830642468949031304752881878923221253165166980171911337091712860238602685558668286197787487111002408615714126525349133941881017243968,587657109723367414040098027017552939347361157940120409560619165619181313692460549688364650709707112948767473114875180610450098830361601394953883666315622438867991297727625407430521918466423485809167789172428293855206974294592798233313232105672356423338851204849617423762963897705215793670620970192653040070895932196097746353762880,-60346593189606600481367890810587088809182927131540533110065465580665161896913975033062165246739784464745777690620522261772376154150648687113278058026560197866623442193800210175032056555855096217645186730027948126825559320513960975586880212665733653026357286465085002354563392263651914098986289454023948837228970794548919344620752],[-1126656532078123071724920067535100161299680877942712190877853627502499315769741707431864893333315861988572049241373931581785077377127237247535961942706398550433528708862173182815887236431415119149312649388399800853046111920882392037184288726174032046392254081234382712559510461010746833630497405723391766678314140938410794403707323904,-346590458120305053456739199521256430766510737462333206098671939203368932805456538262017015872787232174005697485760596350135633333270590287736784899742356370439755096611317475549423900292696304048849020072537737328564852032152488138353541744070211718592041550172933409448344392205543268553698538201468037821243007093216573249579505664,24106919865736938292636192641344645370308442701278630134903693743371498488660824414816086210455624455825006068004667025103650258768490980253757455993354422285493200728089282440450344629473827495184580302658862162391950578809268346616654010535713877571103739952321377995603591617590196050423102371244100488263967311786010378540395520,-1334696532128957403923009388726755882747486334444825929001003183640981951683414865269021251265735062695791454074109583881285251078741273925711706131725042483966931882221317480297735424435241257072307512628031145098622647280902536059277524055134976192986948908930798078057344844893424793189448533933596426170006074816229088177358336]],[[],[],[],[],[41326572039196759480310925641993025546361211108934555453258296457441978567635979480057680885822011748115866181625213240052805922440991220461138622151318214086094903627816982778578522475511058729053966392605343086074682744072343423197073490030083763035996649633303335188381747395029000078818399968586344757297100919750408740284473632,38730774875559078694815946791044804181269791076839159204433304926647286859831948896005251345936133759660430176607190638782919986031347488317919573559747943521304227177094859174886485828239773337749593414938899747026251294869489970667278743050671423948252561901583660191779494604853983089915073302965154266822277728574553813343696288,9056446479412485794733300787205326630967467392982216979661119605320364132851532046503776117051741183374908907895723085355467935348265266131317583330907545683952366276597200170053026575789371018702662085719718185451302546862953080592455756308183142141699642730113302942479681883149590425179148521619615047771032827051987263516310652,468037238367184115155225000277447380344512340677310125444132768062080399343053152654773383354542359167591053466754491016010017622909757250763973658963019581962115832843163625788141132286259889313394909619621487383740618097817345167566170776496281271787378389687250048906024581251264625900708197392847285510270497764021411086264942,23441972280605694900105987879999270661910886570983775550639453947422869470160963350416091049438176168787498547111545339907102772545347907583091767523731989480509134254531939793948173675144555970548445142029466243351740041602987943965088347473892455264319492189667890422211789727898167955660528977020783010843634582902214728112474,1168485250170523692597099899892377209937218108554334144771199976193659151337426549551414131709918421191545023271012714018901045146498004823158818814837424275115335225688719633563502074876191262806449005804112445627125813247954738051506823558710947788021258015000725256387362278099549365296303271649683732474477346576372812995680,74730760375673495079016300473148861445378693666817886170780970560119505578646453108404754883106845415935245789403493926380692906845916637310272929792603819714140071260131566765398039766270619002210690860795442607456298670485328904299514610435185494134347622121074932214452668823263604085980834631235805587820049138546137224000,2654634562575833740503472787821468136553861332073571087551901158022570025295296843779695296200375700163741508480550633734361236611019397269857060321853332290392277249993350917605244661905889235802975704048054971755460233929724717475407118955881129692741159758370504616985108097975463792665934032597906810622438262695430076000,0],[17074756628610594807545380331713031978296301577304708275502145473929040807923060869855406769862960821386738082604214299056535636253673421175762337292850747511073835639552370765517860986438314672383601889454007452431930745460022333938739885433947352944880640285039415285939863444418463854010752365974343936399854890724402683815432160,14691721866069947704384381559318718197158399709336651274699470484540577024410385120915955743559900181587547399701942134489002442734067016594587446324378900568562419758038978481580358051327293020664248904612889630609823911378372749873614781301697224550497017831064658562674008886009727041225742718082655210294103748336754834649295360,567247333376999446023434430244878898465747001110205327746508252824816012481072138281166998982101881960874678426933384760818991503515948074159322362156792153964578948612156575539309055652291790313198052560186902736424977057551531910387361476466264967250981047332457749966598140393082803524604863841276279540478864182145426377896896,73630899007627215719783403775934178557769086449873323661395466823350812029002254709020575141186518082198634400368533151543870408036439019057009756215148320080184194621064870055971489578218981772137351793496198952056858449646633410609111409926909516764683454242362251964179214646593551644162113068992816302240453254208924528492852,-7685564173164552830607128864759277759480456091232175295678524731379668835879370716715871137768023141637734243110793812519768841797320786916734472352086187280862451781067478512365009975246230354380759957528148539425994121390347963057801831456623641391710692235883385545169688784932887544843616780371503924556782068252061838446658,249813905260201581424696977757011687501644159804849596842394170042163868240194411396258951461661440911882512911647928660500258435825407931089245088104761930310021004278487029079022823605142019569148470253283881388709610596635161692194134665227773728153444563943491634115659437164183377000829686170546577209885106405336809767968,4778342212636500732906251018078642645796950397732427957593422084440626045531534318803451533160676260294734715264991140721850225899834915085742708579335998122706099049988031651689440391430600624445356267286498949159828421073504491455732814120586033446934087565066908310573194576355834826798681258676232259120388872851774136800,0],[15664466171577588371973091911706359158629664008915934018022172863396785419831619310088809237583100132826190385312983275415789151468287193408636958627128397556157059291117968001081605848212491353936195693861749649364250311409469265714468014351337338416666169519194857943958237377318556839510884556667736488251832414048327191243767456,14355798448390615415428337094229578626665151962697646100794073613025405134763047600773777275892555607933864311431173630643050191082310709823310162100875312910153502857833221154325601731596080542397896679998759515093536445528768288518369827225055719762136889759135806852148631080660740899119832753635786496459527145349099004270648984,3174265177772162560464864687135321074265858385456286292654182768537771625624456201435413237184490315509456617015176322937925743079065413407029913332448946835363312227911421345526164237258435333228554810801339869176912145315805790592390130888228806501495587677018219795053804121030703989617130689241550032128996153582562523182067154,-131754456820006847101617385260510569555350964586804679792634893320238629806881165450079646263509504731780077250011680734835559333353871487478997487402700268958245326986324499688648567520627718302858543129006262575308800265827739353281198290885350634344876020127904583609208698557766150114573320290208215284317761462628234995325241,15110541033713248907107664236433973633164597451638715565637294476331926499141049970873952550246059166006123232261518456081700549826719814059837763722330112472281050501750397184499892454656877817943355579584196826601677717570966478683588602264357157150360065774322040492063288378829067205449083994888356860596303318213102519923975,-46754611761298816991443540384634521289979273615172375250787269882899358914310721361869802224019894766109801692964328589542895475817791838061114938824330219856944697610944243960541844603850369202998554896018348383591283864575933373798518165345716155128346456398144857207148056730316983768045341113992554921926702293911612342096,15396880462939835694920142169364515192012395726026712307801026716530906146712721693922232717962179060949700749187193675659295172343912504165170949866749327284275208049961435322110419039054157567657259083478718836181669356792403361357361289944110552217898726598548926778513626968257689997462417389067859501610141923633494440800],[24799524693006548846762893210001099824746556276546766953514738251231201009818876847121884060724555792096670335716131564240175096886859259230808180937493903716945758204582644084154955418718919849168729123432711214688936193857985116788228844854984265905488986742884604492683562443467737513629984349662722340534273000877833930123459872,21125340894977436933653157038091606922657133161191202557806926976180530467698943858461316342243918815551683193950431980987003238156001814754663678449188375634117245679934651377074448639340324230614838688817112922856186071544327282926361282726337713011601836265029800664999486434303372062313883980286293100090022478477206828878416632,-1341742233525380037994363912004492499806652080943950383931127201511605404758478191755032052963815748403167426823289748273112999371914009296797352018838513273882249517302799905361711134168842987965367875683167585597866005923690276624375779450554817546612059625834919866200594015048858152115551649618395228606167534505403040593712288,261161336570124700570865684105820512793489883164006603051582699885998638943329653552553794254501803889647733022076450015216299822852252251883303251703396971137202297221229691936907202726613483509380874753970953565066079749762910621015075982880736795519373145075282002781010492183846043139307860415277519291305565609203165480232736,-11308684425731286667023013440455192322222812024484524337575146965524643534817986507233538865045093858076024884089506919926449328445451435653010965154754744962683413760773274664056155182229847849235223243926901764852919608902882190197085525884210511721111776441888455342564417387765761480096215678800661846911154808643081518585247,511070828066725348375939044970907549775970734843538887502905370592190328149745967092782399201211288521452509187259714146835038921471314842849023594147997879984598543569236800293431127228720386550754413378916948152651100456736839201884364126846377474961780449983658465523695976146169993622865201591720752869830184335715392716736],[-27488653799580517095732771453612830663059105112409729121093899318674741907876584764598086693483426793387563928257821663372359949095926017956791861727472270842041226030834880829434379478823617106932561665708248475852075864057173408519089051635429012862245318170106988945448931306372722815838691252935709463966890022629163668719250944,5285870890693951824503087559860076577230122697731489586382042153062411966978364181359279985712511221565517226927993285680120181343759303240110737310828294772400599463887596012525312688914602506986295626345957912225345870042742257669370211010012737580285137295294220703629365837682120963347577731606749129496809854402318424400540576,3076373358823258982357681551695438808672549300585095524076290389767743657991356075957078810755387004694789202788658449126774898227849432460828316382124354635811886791450976452890618014074732681436499497025725261705080710363115316334408298710904885395389052874984213342240336382977836075795922566112194618838529170805536278528000000,-248576672252055146863570032753192884407128583085985667852084441116643894961589675036210190669606150342806922676400665001747726746467783636381745666280998579195195404448025758698384331479817747948877683643355315778328268507740505630490313694517000512973699417517000215411893968692740644885107008750901086842895096242856319907840000,16033630364739033370966008839725586367202839664807881163628196823562431203990273921789649679796568559806258289964920773518905352540285206465615105967981483723558521613311087282678441255924559752693805647910471037980822393150147661832536145936724736002290086387443259745592591036274791753525232593484338206266090073936804639692560],[391225549363442774198923340814995564648102998871829866623232553572242341463544595034129011862652448251640706664136771483913768420189667568421445526592332423426975296292616409804483111080765060312295247140386650527318554995487627024410578267696476038460288312515592030654480353629499004042137304535686500354135198967573089462812106240,149676753411316788415709690277567984422714642477261144358145091971260845133760102770853281387601383684328205240801849150555380591206596770977575760076351578786922747706308357076953099411508252153214826159654332886821785246962877842916253779178249447882945763768576545061311737665695614974623696448652040181163331646904651121438678528,-5114420094137942337821117483186370361718135651493728834785557084496709023712411732557556574780868591826703849008145171734969394556732956639225041559125635931421541085274705905664860522483134336007330226694255906816743329533612218941154941325223507684411687392166561933469604881583855783178831214477165020663673780117652389231015424,439099224635545355097090782967764764358475024667679277526827751035788450987842285750077687350634908657721780188329384309052133015596592502540671028190330142692232982299583086025117748024191002325584826439300207522755994121339119934594657927766981507526701065697804744706183105381338321204373163807911599883901004071146367785318400]],[[],[],[],[],[],[-19935606180598030451209108155211956722939742197614095108037727737928697772369384579685578184500634704878982548247590853799769067689898570417812364127854789041469451633701028443498308019378722879188559983861578224913544789074437446653200818122337114405601180357311044830582680403418813773459628625743488267635976263028331277402068224,-9483440576490836533986880014414870354022990231519922228449542765705292314261627062685801756239076861209167290728281046551488665952725116468516809950316931053300504430591235340401552290357402827126285259394782100318589898186746746488257407860637536940455628946916077696339585095959590046894260864703460467872012177531231552665953536,-789431935608812811299351032413041221192783749180869338713591355309753897895074645006135618202877724353281528515289389191645719995138696202114416755024906675063056657020150844032561952328541048934538731073463287858433091186079643067194027835452277667159558673836533670970377644182786321400212825466140320688562049690716907664712448,-145070763986463937719907121481115071222824542565560791257018276198316945632070557501442251461760144049685996077013782640229122316312321501205944178406519156679891879303965974077236074942216681167978389971222091348733202231150182128339886725359665441525833815633209005002504125991431446832837333917677503529045561690867609470332320,1484049366068621709962764656231834186562930536163621279344863049297814188819541046611288177244860433482691214706669344205602407174068324601323228986897172527686621682056532382286442994594578637577821575592400741070588707700546566348349880113491762320327449419144871392483726444385069387926703419036968786141388083203994033858368,-158249463141515211044975926094237109852098103599499472791726342247563073429746304217510905915638109281911708866577015319598069888591197665297437608812883401778337806793510803925881726106485777368043758098125995072454714118722080293887535133297542752411508997572548649184197490618743699827454170358353205255967133308423343821184,-8494830600242667969611112921028698036972356262635427480166083705672224080944949900095024947841202240523972827137762027949955957155262071263542593029930663329255287199978722936336782918098845554569522252953775909617472748575119095921302780658819615016771711226785614774352345913521484136530988904313301793991802440625376243200,0],[155899806099983633429390457802261156856717692562575526013782632615327042391606680887263761372949761647006057867447026809269826963063002849925270144100096509020105139821055995076675684348783616394556360873500338177773404624073431380485217970057627148398993623064427519855261697178574525223306378965389845620406908412022880986447936,2757259891979419229289000532429162227982526656568023586031326026204114279587705135420280533276352262446308364397389889365149276373311439675189456679675824451189764482908587670559458023869808961185457250603188575501746572989526332662663777657731051257949779598026181771686283231313665890894831659863526850635146690666692498716176832,-1559906580437921023894498794352220949749699833676251237536261848845468921955113496334293165104135367867464183647427533321752281804664252678869555830994732497954608069439902064767422110072442670314209202763169460520027835887726816765732097750737698077717969286296930734524736013629200263689892388344650106964619621360671738548248976,60049361777242454750940213241499730618659618719074127520998299589120089073175575632378484902579768770199245819972652475354781824095214791628916875733213091394126151779615159708678547042058116278046155243651147949713637834943075422995825804701840334947513244833730524720399165845632726005285273145302928080852569263955100865022016,-1467173658145299101890454509760917790272195387221761017284624278717179435819653142289170322503151297037822727185108878519197334816196108966764697074914558137465869727267740841346837022384640649033132306828617853642996874721152268041761819845717155409218170071872945923203690665944909655335085917203701584069672051286845514670336,-27472073787928439616309403376845631738160097158970200474980531505258522207368919166702800378266902315418889662551440835512192855565709585646325991658135402288025394557734783104986800838510224508230429915163981175342722433514525214952468757839762562891464500371180214945737802381754199513878122318843626083153801990158613595552,0],[-14263231812753507382511774173119804454427752584653226955857495234489061029919989398164425025246782395751551162199842799438932995898891133043232815732293832159936506052357564034442948067755624330144866029740598156132374953373490087241057808584504367602268138947469025279339140511424988494179708073144845681277445335394749154015897792,-15674629149629521126658683976499678359268786085879978556509691683483113504755674882028596700577970462406709966079188112079570336783583293962433037163003573990183069691317879574563225652813717741882607241504204962432326961460678675855483088249591658739235559728511808999205982731392922573833330356088279530793015948522274102578811712,188827625505728840304093803142121927545864539944533299387819891732370290111283354122501562265077349720776889415005433820601726819657263501351029249630241838534767966302532304267173742371063930641526028814105612884590098643128022218959706331203554731343392843645920507792805779115567746967191904588115726723188980817008699430093744,-31373276667688337957928054227211065791884150223215335291028930099065153701022565251240690468269161365752222073097914307812667553795767062944695708828749976053463261935312129155220378297971776355710647229454864317843646205076180339302274837947247123737602876087733415332919122060078747806320086914282214091651255398658498361344000,924293043368423418518566471200130259778577045420870698071829834949870023693468011859518150307645527728748663390679254764465980867178666835852068094545546474865380492727370044616599529778413623268102447489812601557134408625826402448675640396759089960401136715241874397983589186029586864794753353857966944042976657660526634352640,-85178471344454224729323174161817924962661789140589814583817561765365054691624327848797066533535214753575418197876619024472506486911885807141503932357999646664099757261539466715571854538120064425125735563152824692108516742789473200314060687807729579160296741663943077587282662691028332270477533598620125478305030722619232119456],[1790112174889454228929716206646328906569360341376106842861283347101441363671555156088319851087087180773514875748122506586053080586540132405927834432748510659356246000159747533241169579479099687928780480731394910928807860698072451583461719113147055390884771521368944137306614015118969108327891171014229402652173545086615236305371136,6430275152486575109940248920695695440777477785762541817614653896265284060639459564596011003971749762782820492774242728975625153356048753666870946428784503657548902077686095284811588119674310360936192253759647416417519671564149428310407241028406697342531832784926820027867839479300780317097338310375511841253367615506351861566218240,-1201076287537497630018600134135002653719431193609238623576492594362957107560760387401332877152249029057925951211290799086585259676558043179124911626077856249534603365148681490464385430867453557867430457147960604922938508391896360680417109509772891816423020570345785709970801528704319215330106848338800756150310474986262099619840000,84138585468503585425202196247075958670095035148841635904331033720982764432683764499190299558851381255669100345193889293369067311453864296358150190693953893933070486399161014899277478384499723820463368880968167732164824518014677851150178775315829520989982768871706565188237155244960634432302783341995363566263438301414510218240000,-4076109545173695566090281915860684751834767017576152717191421198009160600505079683446386384088648072851213299715515472007707894885742640414901134838075374431806608270127336957257142876500753733981633897041062972971242906160329159323548013430704475299709210796976266735157012718511654434161112540153970093969360781383772611080000],[-325176510896822581598985130979090871083309583385546147934893052079435215434918627008694473369255726967680050392224120377352433887420884799097457218019020167026094794543442983301640597286450877477071744256422490462526978583932243916370690914834694032522448322533098163268676153164476893680258865508256053602150943088508961299504492544,-44492633027590786145014206842963694840733651326921915143228128126275956414108363796547920841979934792673282582374618754402251268283995645460349055195097928284539623719861269383319102091142690079764849859800485361647862510052083515818809676348967718312151741569739282334180374205203781695203226649366752569942458930667245608844046336,1670757821386763379414203712828482422351582710192149923709639306282133246891191775288991986488397656310668708262679083198406897475081304671587204606547233244430991295767590164962190914479316540183630952669431040344085846432860759651150962999554329885577457715329471767315210990136834111411137415571532007269844702059295461683200000,-187858652767475130981554473348558828030578666443107640290963742126352423286241728251805918465966411604498031456911294057502755095494839116301055050216308816108388255800972142540239691291630683840539241420776474533397495878287639164906891000977978070407373740939653803002604855105240957403797109837992658414924457478836470291046400]],[[],[],[],[],[],[],[16723812298381562901027285314082647825993544664226562831577601215129724446726127590947850934536486417760958502849410823642977888359212875057959458495369289837448443054480690530879130835357666336601954017516810532507067873726422595241456233482456051726756958195002686883603749686010990239300199538612667476289125479515378788824592320,57201899841880062750535127488247383873793748828982327900212354011642445331166079894632108782479700594553114337984694566781135430791254604968463464331541353237336278909695217312716350680440789282681813577690759876875698412416795064183646663170595844228566607121241068803998588153369212373018800173727209903672705112348066351636160,706240397675495055756651142107664319974709100041185802051637211702833937365794606995137446721423063722731551678001626638324530645639066964992235558843644883845435908767525953257173338150510826570767264114606712496424680109937036401559118338532434531980494844368638173157964860269486007070813619385486919590016102832736392217307120,-5986940508027933856668810388375157367108093923906462286236049258584282333584938387302170576106385197561685208157881971170329733756392956536812286372856230432465950589463708023160346954909053768040792493577959290190207152677557218478911587014733412866045660829089890262247912538753571075825810889483997874440358907131458735119440,190401299314238207728770697109059703315416904333982267577988912684458312467453253729039699986575321225484727232195999125189730604718678823504909419773417537877832790679939914054325426354992669898869102280331068125386653712119617493356456633857012620879476493871741029364970124920477455905395315805244807840659946325725722984800,53092691251516674810069455756429362731077226641471421751038023160451400505905936875593905924007514003274830169611012674687224732220387945397141206437066645807845544999867018352104893238117784716059514080961099435109204678594494349508142379117622593854823195167410092339702161959509275853318680651958136212448765253908601520000,0],[18500760822716106524286227908630697200780950690375458636691415526517179536714118159960693285058108299924348766814627362371779523231774345581724539300591822297750276693534842499226653587639917982536673163229607775459734819098755633681100435203781423144273533384603284812308645625972395913686725607135377806279506617624815299926016320,7359281651795746186004222411783470333808108857856208442943661325745352802954868865229006456868121732995403841545052653054371577474220502699304068734218620162599207254401567900611530678863577416062887621227285358988987382130015072778158017006695671015040090585167684648006503138703894530441306581645721246981523332889789121536000000,-161894355188075923057154663781581763270595484813642913094032208105843924438232875048229176123403670375689928082975555218804533350234489276964178045704608814379112463137209273057852116333579143130231318260296031337792192239260323442441809364114844006961348710307730890189462102184350324847125829881879438872176400174022461014440880,371087586532755144571365838843039146402731108840657190493882004990400874147584506583528801498990255663808958906886937102747449795866989642979169567962939746588977028541338352178883665765910535397277358122223394791282416806726049689035313501180583552573369849330276578280973426380758395779136643007957993484447211669272156866560,679162277126711937920417896705438570766165839437567745384838625593187390821740653343471567124386513520053321032147999584771673000083562291245401462143218953418963316834294717931368136435792995878825420668990163645224146353613461529426541103936916734613109924883954321086035870636513773549123342411234908238675602017588922214400,0],[11749470168348599043049803706249820688416134158440476799805750175242935142383994348026275893847505470653580713161105054157300839830929518595602878983559642514412493824342198787190338927396192862913305503604364764868204054076682999789875100655483678539082937859271936371600823825318749670542246766160088851213562374163129419776000000,-505150974229358260509877152860183364782144087203189911983184527535605951079995951482464955688731625600753418089771089424865593594157658354927118323797936855763651000871549934721942431290237331213604323829092698328626613318441475937772542877653341641703036938246151009866788104525861768316018019817564269527225306186834829834240000,183451320976271873156433880697403709613056664588910962797291972371604099704290715899797713651162263494765234531562682047908432196337699443592262257377371499612244574049044989202323808442739894393740755002603515217214494725548197002309526771873004198038115795810917186410744829672937548609149677039350819493050975556458194595840000,-5634236775830201712057890263846078854140369610174393742773550136337126965482735226809710066015681180272474573534527095646159577451876983662568276120709266538257867248575499517735377999642552631345656561424281664778842224118521065189710435810696920865009992032197064414585228807561359091057431086744661761479925967942559472128000,815221909034739113218056383172136950366953403515230543438284239601832120101015936689277276817729614570242659943103094401541578977148528082980226967615074886361321654025467391451428575300150746796326779408212594594248581232065831864709602686140895059941842159395253347031402543702330886832222508030794018793872156276754522216000],[462600584629019212529401028218534042253751475775517318912401407323212296847481185496050610244246395417810213710072070561655622859238246950694069092970439862070882629699649592422678373533584570305151434420862242831019569215243966830392374322605973540889851907444808231983773460325071581338932276612546787241740615716140877711360000000,3791267863421465124483056443317628041149065133582580136470770139497146890092089893138903223934379731056245867826797138419864267191016836420373679160466787728590514186968441234356358112788501637501331340700285695933710346123726692387983700944906569567818684718227403428584173461656771446578296036697866748523758376522630314086400000,32160742380595151032772019977339385901616442066700000917565538177709831100169418056331453105364463270596735382898692200933819867374055051050767202711194305088194727330416065544634183745903095066058798879516460259442885931040631153240807281884591421526468397747248109670759893618819300900045875673710108986285431945838502005760000,60246238938360801018297888950302720654229585402474683507015438189887412560433086574167269946850807097688055359507352731033740725704088983422073586368493471333227525107459453292753485355291186628181204696133287333578182684089314612199974225996864288356660334645330504667659818932820399581980138048370679562053551553909547868160000]],[[],[],[],[],[],[],[],[-15310722582746571454578034026834410527777203334322234464258554524211778048741830593309552366184342516003451462760529381550128656090641298063323348973984342018459308049325372883299567274224884841209195163613596880385117817813148934298962977545870616770184437017800285164006448854349400652565655807025432950763844155190769040320138880,-6135118079088067180954964157233059796510399307885738871613835488914696253210401116682764074342307374906006603668449673935399208287414656539566915661258134844450420727698333005325573512121634241821553394557604735028815646961317257246600668095953329411523650449837197200880471900629966706128072161702698994550334462196501928479334720,4929977695541224318850344121005553476553662570999767450842227971502399942397043912264000944242191265279148593344787189762965017035755936118653057389949978194074485880018416645559495772267187628222600186724977568120355065899224308575867229652694778347139073598850817889382889372797516085638135231080085404478761357730406809647680,9086737366067125522657940620120996330562841665980385568980425034361614450254857902683235675997443046600574417719052666502975207947734354802292997569546203673617194580350526001272336661074822891251591935631084983611048199266642242234273022394722397926675214256437605364167035827771173231149138610297021661544253143269167547217600,-637112295018200097720833469077152352772926719697657061012456277925416806070871242507126871088090168039297962035332152096246696786644655344765694477244799749694146539998404220225258718857413416592714168971533193221310456143133932194097708549411471126257878342008921108076425943514111310239824167823497634549385183046903218240000,0],[5131070304784250044157529775124564285062957881324365447998172600426768506049234805421571363968491880279680753623112567881072219485593065354057471471854160956805800665571304485378745771537967226633218014584698640632571053372425681137894907114520695430373029942045410976203382797874234000989413879283606973972236442130900534597662720,-3139935487803038796911438962310841192150049468685898919827135405237657504445670559077071063198468992509144508783865604001913078201010413396119368863905752932603062548810773929043240848534831468857248152526852469300804314132720547022404213545580650324613370345618712111352997781875854376113242059054456404733898609381148984217600000,463611499569136712450478704277845312260355336249822570068087990403141971990445836382086194550656146798038525655147568873687818630560805987586812410783643477654824047176805919704116529900210707729211161633772101454127380741981553017790252698091542926963755789493067467343895972385016721299186913176217482858687346866535929323520000,-19285230862248951224796305068331938356578213264111735236251063707841540634913929795938448020390728981688841788751269491077348481945791922182053450760059465064355063963192993041058883734364555316790031263031423539180375828478499612065774598444090927027794229749254729897826254991623539122248156898647330582533941867024700459008000,0],[-560009851380375592601488636783284358246423236765984116507126885660500491979806355732756168153107844293143122158790772913908265030712204805204247374473515528344646462743762751090220265440437789934713027156877751399982132448493921774009809453091185922237148198656366381813206345252896602668495532601988380821162038341117031680000000000,22881243639451265171213430418543639663951432666496261461483926936632767710304383688179003963183475429167656578962314194052644374566551643129491435571459289215455943824086378318399981279167275813878335006111408536862440287531954748858730030903204135218490532637568654120142259480411599462156987716105048972421276012083284819968000000,-1131768798664676628223313998138484797718613065073811056144452761952065180097580429068532543227954513995606407170971897028308130762664871964479001808640642666660582976370054129935449456766115676846475632825928405498966449927889217114869560903644498443245958082908387732411208232956820292123507302055767119176900398431351429703680000,-15061559734590200254574472237575680163557396350618670876753859547471853140108271643541817486712701774422013839876838182758435181426022245855518396592123367833306881276864863323188371338822796657045301174033321833394545671022328653049993556499216072089165083661332626166914954733205099895495034512092669890513387888477386967040000]],[[],[],[],[],[],[],[],[],[-9812243824810033514084511917561985484638567748613978320239340817817009674268110234612100570618960752386654999961575004504207946893556921829700538731025423652214908837246875414389013194507485271036374391928030757896767946881148526129715545816942115293013048154447805094044367523203458064746788844665919655796189365966890773023692800,6717839213559217758625721055545748785323256836552525445658647546409041609008562517952546884104081615183869426944291701752546550737308902250706783174534345318622310353667515120692253053584741031367790181630237222865634037546560692850310781491830584625941367278637361812104887774580169170363564591222460945330747082582597077504000000,-466401626961188766506470987283214224616503513601246008241514017574544809030287447531996319845049210168221363189212973639026921112258248749332350631087112336738540578327248141373826067841919048255092560424035118132146999147573167481681987227565930343215990718359914845708456578340151678913099051194264888371334323641972845958880000,15609251227945902394160419992390232642936704632592597994805178809172711748736345441424608341658209116962800069865637726358044071272794055946759514692497593867506590229960903395518838612006628706521497139802563233922106175506781338755393859460581042593318019379218567147872435616095727100875692111675692046459936984649128846880000,0],[521496839244832139638353673766849489049971601885500484319262348276253847887876976499310859331008775744445080056098950469438539340457330715442348733960419593585231326385759918447949399942669397781215057815544331432055300848946920506157991596383315812480721961623061446592164526223419777121991740660447476759910590551592262942720000000,-26768768302532496951542800078916910290034470832388961988638893700928242904072678003182353217340631077378975074186601561144166071455111047213169523757024889543605327899700143625899544409051966839610280039504114765687678904811246420901722875645337080826690071855255653365186174395159511149324755051043848953079352715107830844416000000,1259967730182155693978384619384741450281585771791537670374123769747986299972946905968800810883328380024559730788836558018666317233042549114264816447625646991208806366868617331790181146734531438239531876367095324105696852584773907361240729742492785919575617381134677912748838976933203174032831899201947757311715927499696531015680000,0]],[[],[],[],[],[],[],[],[],[],[-245735069619243044414516705324276014240476266568300181362762601939568003931008488577631519934452784668831822366952031044919424498345836979591737707350561495538047368728487696861005808909659734528530501199979580690578835049203636034048227698953372378827841606005173812592795134383290197917626733898716065274645650582900164648960000000,10744536775708324842118660240308136736657642288687011970870056238884178016429480725926972480960408642093286348350333510532276926338158200452158815893632618467874405506527765680794408859514802186139929314465194515869089415587345785271284713706603335176643712524176736550598433729499293303203304369648491955522730499053041255936000000,-998992078588537753226266879512974889147949096485926271667531443787053551919126108251174933866125383485619204471400814486914820561458819580592608940319846007520421774717497817313205671168424237217375816947364046971014795232434005680345207005477186725972353240269988297463835879430126534456044295147244290973435967017544246200320000,0]],[[],[],[],[],[],[],[],[],[],[]]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper (c b : ℕ) : P := (table.getD c []).getD b []

-- Every coefficient of every scaled R polynomial is checked by kernel decide.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : ((List.range 10).all fun c => (List.range 10).all fun i => good (Rpoly 9 d upper c i))=true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_good (c i : Fin 10) : good (Rpoly 9 d upper c.val i.val)=true := by
  have hc := (List.all_eq_true.mp checked) c.val (List.mem_range.mpr c.isLt)
  exact (List.all_eq_true.mp hc) i.val (List.mem_range.mpr i.isLt)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exists_certificate : ∀ a : ℕ, 9 ≤ a → ∃ D : ℤ, ∃ L : Fin 10→Fin 10→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 9 a D L c i) :=
  all_certificates 9 d upper (by decide) (by decide) row_good

end AquilaCut9
end


/-! Development module AquilaKnownSmall. -/
section

namespace AquilaKnownSmall
/- The published polynomial certificates, kernel-verified for every gap at
 all smaller cuts k=2,…,9. -/
theorem all_small (k a : ℕ) (hk : 2 ≤ k) (hk9 : k ≤ 9) (ha : k ≤ a) :
    ∃ D : ℤ, ∃ L : Fin (k+1)→Fin (k+1)→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R k a D L c i) := by
  interval_cases k <;> first
    | exact AquilaCut2.exists_certificate a ha
    | exact AquilaCut3.exists_certificate a ha
    | exact AquilaCut4.exists_certificate a ha
    | exact AquilaCut5.exists_certificate a ha
    | exact AquilaCut6.exists_certificate a ha
    | exact AquilaCut7.exists_certificate a ha
    | exact AquilaCut8.exists_certificate a ha
    | exact AquilaCut9.exists_certificate a ha
end AquilaKnownSmall
end


/-! Development module AquilaFiniteCompact. -/
section
open BigOperators
namespace AquilaFiniteCompact

private def freeSkew {k : ℕ} (t : Fin (k+1)→Fin (k+1)→ℤ) (c b : Fin (k+1)) : ℤ :=
  if c < b then t c b else if b < c then -t b c else 0
lemma freeSkew_symm {k : ℕ} (t : Fin (k+1)→Fin (k+1)→ℤ) (c b : Fin (k+1)) : freeSkew t c b= -freeSkew t b c := by
  unfold freeSkew
  by_cases h : c < b
  · rw [if_pos h,if_neg (not_lt_of_ge h.le),if_pos h,neg_neg]
  · by_cases h' : b < c
    · rw [if_neg h,if_pos h',if_pos h']
    · simp [h,h']

private def Lzero {k : ℕ} (a : ℕ) (D : ℤ) (t : Fin (k+1)→Fin (k+1)→ℤ) (c : Fin (k+1)) : ℤ :=
  D*(if c=Fin.last k then 1 else 0)-∑ b : Fin (k+1), if b=0 then 0 else freeSkew t c b*AquilaGeneral.V k a c c b

private def L {k : ℕ} (a : ℕ) (D : ℤ) (t : Fin (k+1)→Fin (k+1)→ℤ) (c b : Fin (k+1)) : ℤ :=
  if c=0 then if b=0 then 0 else -Lzero a D t b else if b=0 then Lzero a D t c else freeSkew t c b
lemma skew {k : ℕ} (a : ℕ) (D : ℤ) (t : Fin (k+1)→Fin (k+1)→ℤ) (c b : Fin (k+1)) : L a D t c b= -L a D t b c := by
  unfold L
  by_cases hc:c=0 <;> by_cases hb:b=0 <;> simp [hc,hb,freeSkew_symm t c b]

end AquilaFiniteCompact
end


/-! Development module AquilaFiniteK13. -/
section
open BigOperators AquilaGeneral AquilaFiniteCompact
/-! Independently checked exact finite-cut certificates. The strictly upper triangle suffices; the remaining matrix is reconstructed by the proved rule. -/

namespace AquilaFiniteN26K13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 5502489266658262815645200381341205039000202106074078098926988092028466935066356340941457701205026450007085971610371664503876042558530032229782617929067250000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 14 → Fin 14 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 109843222604584763031281157365247177871831639624703734267080367765669718907992408320716821281171648890693202046196556477532446087606410037948998040399200, -17893735914360138507448560999683745084206362328334831059064903495375186122637994659907969977680152672256449282587673259651849092751440662016828163659200, 14826269577495657486925344526441778454380989253494668236169519616836866052448631674110781891313966214958665736852255916637389761985053800606043482396000, 8565187994047566896346175286117708645984935125861268263616142642730808700355381333415073641960552171084172822709807973318945253071286822297415896124000, 6823067007097808710502308087380635390567366788926145655041297414827941455650775851207679208900992434692050325526958583872609656853054810288000282462800, 3544747591917101424820131412611627700888026735340016552300243172700973605137135067526203213345296217893763926232782948253863916475295648635733038097000, 1846547409422680162539562459131950954665183715193115864070442582484400368881403584767272004208001560783492669541065807940626371436614166404456306383200, 770783618756303668918938581915572444310379951926610619251234080847525780258512959611443367348469587292528131570812658155230080074974448031598529661600, 724411481616032868685085532148257124762628274732133738919260746984407121800545251560026530671812272332853049023983572114127972543668537523818428786000, 2572277329651953832209891670362440339403660846821594539529039475034425087185554034932610232197123909929039338448584724289379687032348853397154166304200, 3033829004227450878445984838147807932651726970371138884861161578842241665391290215507253932131249903786918951948562857913116345739278325517555364603200, 9710053064860333330709025239698752572031013105853546235653491893743045495344999238013549743793868712931138527483371238260529393392046856396022367545200],
    ![0, 0, 0, -11405853604536309421192475321837840169188950727841175974921967878575928305003475489437017473470161467241998471561101402720460067980182530082760484984800, -2342553081917221714820472073580367134129799214009628287831100589516463419436867297310508270220132762289217414960687070357203702365533770239684866117200, -488768937451282735220360384165719699600181409488486607307477714275213962450634763730568190303571927039648304996210887823513682449805052661299678996400, -239124408033013100999322561001250878326043341902485577523981741565415899142398431393457809032007255550026799738831888301172035554507237234634148226800, -165318705461429576975956321853609186026218182957673586826743819272849532964275435730045088351440168391053773789023877833654537040345426411034889978000, -101326255339916471972401818947308771244785985136718378394128332451492652947126158226250073536984188505619631485737444602889120459788132515052867465200, -44184184246614000266067696401429896129195663408021668180286462999536914914363750865341928263080126706263329469780252017984650776389332047022312813800, 32921107547866702017520865351897065767558992493242659656900976872539449811793402159666818741833702821138590139764214381779213270841412063325024431650, 68207514700170823754092459847989256457520321091687725844669879205598089633490057131565858209839059831329740387635321752907456158774675897273195844050, -324741163276225197836575440592016371431728455862162146130502410509646484246513639713403822428102767772279750788329596316512905032259124369718068563500, -3186751867138077511809757645339285901281842553691032372169716038743286090878526498205595979441026923108018614937107081230777814454238029750475157573300],
    ![0, 0, 0, 0, 143436144865447075501850627055896868703465494005186172838909867448405773684373910942309215137046951196590361054998211542066178562297141829501170930800, 214000929292042958344569700245986564667785010439749276185300735103009007108823098634024395506511673272119689469745838700230277670971140746985575302000, 133372526633382200050949136185628648454450459519750475068017129750100770022042292622940077775478365172011008885122704497213065215053589159996911982200, 78872876417219553877647702745090933373587269831880668067019552066598800750654152101114849505596123391075199206623907725156418746367942299106973767800, 53984621205746669971734002907938830833865778431697978959156098807485556700624256980305793569656531195132439033786992704208338458553861063461133397700, 37335260798902005182664788890191701370163290296173148946592490111288793206870883082240971213981505342403578069411085676883507722548116891253337492300, 21495478112925750128539002237422319946829801324483035550094402948261839337266175577576896105999256599191583017488963005590401678739083847718905558700, 37110590429698539534850699012915631640979179459688525110507914331725242487856336226799352409074886107944060109101172508678738595583461727015625182900, 256782341784439665597646320494648238763418353841856573424689220874608164291534214019883696649512804850456516897491774261872714476758580017826826531100, 1461364673716274781849275797717012403634808883935089311695575900012341769203150477066467284504969545811525793504419097132423229867741608078417050674100],
    ![0, 0, 0, 0, 0, -18622039012181291820471301439337610042881537678915975062389902287786183053997016901084876072253815425101980241006923360574297030053478507486019359520, -11133764781983267397880998966300524628600836920198621725764282266947675966021374415373312839547844942070117521586004062003543165059224227262656052740, 1988240404017417000167938505832063082970458397406474474820678538229917808972352175979710783572352845732964393241750752607333419730146254038696046860, 7049936235989969035841010726978127821327109593993070412809897633712253306304473022982435024415642544504302470932738545963991705290470426402566428600, 4440740265682797015624170246761871371757432603378066015858556483081530493364632838041570569102591935985257620422071247299815898519647618067357494888, -2512314068983870477074367635234926883776824464715882203977800065650235592427559812348411156552387477666281582490551044552124794361636963470401777760, -6473790550824779759905171284002256072885750504603036480814128629131784047335219381050945489424537710571271537528050480764614988774046173440689369120, -27960801296229818981492444808897778434554545528884476147895204548649353547799263910388057467225680009552968592933260995527855384619124240444234547120, -579044986124716529516333991521257482772293727296028556954464674591719972489830808724291124117153047089363343880033785449733392050801155280267531344720],
    ![0, 0, 0, 0, 0, 0, -4815888558847207733948884649602391915890540466237049487419833736879779333310089679032052859365169371971368863757673532331070632510840015410034708500, -998972544993033675968126802254920569005481195393935096838161236612729401226494874339866603998519667671090389409689945517569705637553371516104429200, 481568169406023847691362190082815621067463218649520276906491856651987311067337156274436065674660746026632220854563175113393544056133655519683924800, 2949418064800868564439414352447540985664327051680794731553420764859315745408400433501087357979213169257235303866782622594795886392659271317966907640, 10153887410648307311502121730447096300941335018341812785820633228729114424700406734734142989911571810289276709920011073318510626384607899462115412500, 13071787623323390309211253161582009939073912165117529300841440642754362100210247249077196195198564029812046578986827278781684062129946521233439251500, 1055194046225626577786598107675390596307109230019505938007370011563989875573580542522156034871458873957072598267446722435293257281174187520718474800, 479186843907607596795654576161400655043333599846117877788990660927819879247038046497656203505562633272256304157036256194644118436437684062716759560600],
    ![0, 0, 0, 0, 0, 0, 0, -2549564549841123931276514409332438386481759320558385893167795464431885458449839786003020063981806720044190956015427392033040286542804354515457898000, -1318618157505309953267534532723101787455723528125336702573795555120618764436861966517485990760048168517636767849308109412196889231976137091460696500, -5828044879725363519942485966841011262757683784285280562026488714963267472949034528853662671486130384151882886219419438931993156788364150019703421120, -9936616793144717414466251063021289758184795299348465233766687646513262255940876860350530257325382890504645574235574576522658890454987739992414812625, -15583511968472545378589971806706774020864718660069634470001970943877757670437661608040271731608475855647252748294628300942144682604043043651675678525, -9418448292149153241892863779957869365880632145670881261508371945761487331846051695507159602041823924137408757951119272699485985983845266062859860600, -499657903698501624417463620869557988778380932739631535920182893664364779079018372259144545665745924612971373191194739598495731953475420452984368741600],
    ![0, 0, 0, 0, 0, 0, 0, 0, 2813750253322956412370072379542584679581935231756365681552430745108463676726058129868263406339016528319999079709183878037396135972394744572136414200, 2843861772447311136652785250107238247626975378462490253874938218607837298505161180420833809401069686846011739159736468882634155126742277859073663880, 8093538001493780509414235646707395987804339105516925206756586446334726371509054993523263885228868447208445719410404024281565840885637950820154351700, 11103905918417589902564464111509830529674996730371586259345053438955252657535430953484509390479821916206267396645229972302695504762853496194803001900, 14612296387050807744223310914818487634054914964152908325417011485775717687673858460883141859047396013073065104945350012210872833193994029378057084500, 498882358455343784852874954766338525821930317230748918976487514949367092772979833177316884475906891715212953122659115553845769263986105631939522391600],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -5540147107508188550129679351007840879514572251866223579047309972515537159867055895062314158539681081804066817609981589258132323883247069140613719440, -7935212599319716964993786695043721809714105462592659159055230886429320358336196335901955773975771634868423280953998980655106811539962177863730513400, -15473681691030590710251851580418222092266906638792485613400447535486821118150151735184741569141127681393273749093669929843324946817589416891236088100, -18567266013189007767121639652382802003813270222293629841396990624114708551295785987152583508501832919858993709498566958122799808351611568864799113800, -571460600919249211704964220124771955711564284181412535319136952227235849264638888535571407224428950515634827723401197990647358468534047412719299995600],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13397656726658178713056409123980026631964989435369950287872410039545459688938299056252214452953450550665970988353878821626747404956357911902954656020, 10802572920287169096103806464504623530044535159606721074868201368287179832608926969606320529085495481728640266169994516652743170007123858666546096240, 27232040505364700991550612091608814234711561103232894331230364994196616995413629467659995116084602471540062689023403982194092193566990577299806225040, 632061392241941620165593014257182388839672719903620628898806253232720347874742882575684805653438881275703887461976462238044333694716109620337636607920],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -20931667254543751550474997716033522326959545911771728214347705632274112618018141600985092525064306172709237965979544847413098974904487514015152094000, -24786269516554212324054815178798084481287720404644819856332414465564507870996315165342253568696160101868064552723400380149100968970742481163323310400, -731018116836015720794859958995675491687278264230412116730436290165162575997098433288248588379747008217272783408710900426489245762720160705077099006200],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -112999782291476522705273662903365563381633660727229086491534360144077185000777005402941868297911992561033469133436881588408971850745486210195701890200, 443145993145692886505617805021167576420632546351398499712696277002599067098587903458985938762291780285633151479465012410174908537419561630708037144400],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2361485627480164031428049370299330449606889306623494780410227563180795380589053639233571660229333538764299172830088131177780047806672574099708604260200],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 13 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 14→Fin 14→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 13 13 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 13 d T,by decide⟩
end AquilaFiniteN26K13

namespace AquilaFiniteN27K13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 49639642149405378940043114357315274375180750397860677032797542715820568673146596727963632527632020203773947461760757709665482554246672338672930677913167741560000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 14 → Fin 14 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1099373875345376978311051261031281948333437270948800225568719969857234478128862122686613557321758636863049316576951673361620525810672440164562831960710197440, 61942780422553059533986552187681090732694721526215918298838322845771686982285765865691889605556735662251354944205032243868861956680570035147215751877605200, 93752743857281387260361178125070009141637063124525944762168401630587664892351197326020876886590305953048334437580540698881948975447703416898852792296822176, 87983045157290677246057716681524002786372028394289448736949814696753606321577194932272003712733875293087423614349806813687375537301148324110263884542108720, 55680105404967398705709046167574887785426169749358269373107511150740152071330357482326385149795694128271459841865010502541511058600292213881279220527085440, 26992173990274961540881505724991376772855832190838146077906435566336802650491448018336870217311333529383076211564925276764591963858042324443325032014728640, 13135839442891580765622293839264418588252148819505057875242539041977607565712130851219437127906517974724645903095342694785714416425265250848512684470437920, 4758788610408879133229680400538935098867699475981593635074818331844089340101303658756863356145226313917208596760332226558651713001820637809605994511479904, 5919531371167840107446395982650508135333490568610984295403615554904963591451397359254927695119893343772892045193139362968975933168070823781087679782188960, 10450920120880132139660801259384325603538125714988790996818961081241723615686900385035378222708782683740075581140172323810832263045187220274869385350812520, 28822304756085661620533418159490694335415558382003541972086984928759280862004648248550700528772685447986277787212428586206199335924413437266357186552416880, 66946687640001285013517080374891220769874325741721037243339411211574578823914640744098437328354219790264526995159784275516029545312895168902513102875211960],
    ![0, 0, 0, -135192908100733839939935176309745534829955488314805507778339987390258236698336852240824005700806808580136105231028377738885044425621744510867905737093041440, -18083964540325228446758516158115741037413562238612382133520155604685801125504690442510278141984174125379955571736399163257579193508056804120551400500584576, -2076716037011979234339728553775049293163492947091732325696320780017908926495448054448100757515349809723469466624940163242622652585097472256908785709884480, -2235152774753891010748796263303842813715323780094406802052318855485558230184035735183448326818400465384328348831079440746889714762442009072984899423802080, -1846130917367616739261477491312254918512569727068676875799932260149698937028578420382939032984617724774072627523960439500303699020090099347712724908744320, -897717597591862747881985241378540702400381752894933529597083415343469662766893067947067063362774878489341565066376441941773966565507603638965987332093440, -61844956672360389062261973519671313589961298835661130076522571551475509631385123574562920813236086866345778325946197789185288221793250003294844362647424, 500266693783344888331228911292366491197941918324174676335116698706700058431734671306861628835984752966420234598936283163932167369943783782355079013538760, 419892386878334100291815447155102822981206929929910652586137941297160022468503676918100376978041781975227575466680212956275535248592115063145244340955800, -2441019925721213427971072151699464088053870177866025426160751845657000516026952937233754940633513017717456892598242880841955911663248161215104996042400560, -17543445881988184148821249134174818491710518962247127703488774287426514199488378439305954257247583140158021034923091734427734543452050874351712374137184080],
    ![0, 0, 0, 0, 2000112755830819317455043105746190541475881348421255001651589749005102954811453192940963374107256509876912568413126391674847738619762751798054629438491072, 923637830222674848299769257131337306980763081140282377994561242338042199760686093727642818374675133875530796020820293733833858092719914503892366881492960, 876762459424956208911001900499148220889384340278636766268874324626502201500556241226604147100322747374209728767135808223114197680599081590880182761094920, 635428124762506098200354844470964073106143515442620861449193970696270437699978966992527904710023971951547794117080664531556176708159222682793671630433020, 296913196399921692486999449221971912349956509196129836218433056550433176232532403534753759250178526231560869270748916160574248629239084922493833316245760, 90302470551782477419031652810008781386094915747339545570958817286932917580026359748380093431017261778328082767519183644322932027593870138903014001977268, 190013517654026206149634945215237823920492853294064850492711431232846252800224703626276470569613561617822162655950434261581286211943960583966508393160180, 300494590228408822018725842318101064417530057781180383666440008623640704277419579857424543328120557880724073103957129809387000040029641594252014203273950, 1081117103435625448362468001993605087189091392194170766989460733470474916166936974661188061939887704390074461728045104435504128600204879513114329021393280, 10340397644922292088972617410668856915789024689734610295695618693821732720910805071983198320332809617570337330440626792128725466287566432378633904854698920],
    ![0, 0, 0, 0, 0, -8887876820311206950720670921314320319452261417263706652065461362124820733319450401287329346925125840319434413613540822702299327215299494958348905394944, 28616086635249753327903857466712238756368008587356286625356589883845602303395721321901024264357500160067950351280021500046550478324588323633929325269152, -39391709423698830169573788595528494796607542973285416349007856534696159657121028111124944402963159042818634040974747911075473710336089988047675572848096, 46996814163084203616075475100713196512016760971212913931924667269022462354396647247264684703401986839058260546951816432754976017741953861289087705100320, -27020455731699242673849128992691569160383501886326945588640337949671124141601501623255077586930026247227534014699215964137352003870129036094980358722016, 27956660662700985171304436758769156130696912655284257956149632762525764228223454661260468418875968621379979332831692626053886055233965823657665006348528, 30340504566888835556319786482572175988263013843403043769394064711493851176601314343679220064894763470242890127385515496372855970710456640963415917579696, -175262801406634927026861385097669953290212840619335732668435334328363123235511848702982644846617450210009890442179035067219371815564103860298422867314208, -3010027083654142167573315940376946342390305301208628853914371225752321397893736517674519406286466447262202229838309352814325429823097125692428421322033504],
    ![0, 0, 0, 0, 0, 0, 1028692014483941384473025301484528960844497046827862399630969344233814016381317214963354242804611835357924834828230866230568835562137837658406533188960, 12762358117008720640277782957585392404705494855975402536389054041923946525362325269541756080595309802894302327840523319032463704056935200609657655836790, 16639460192213580849819013122739151806027049819387403654763067335810729250945195084098190431902393213708394270940724255679303497623852781401783842932520, 25530747644662520423066570361201103565985346100837299947158008467647795117571561520872032342813248793605680847838645902287134089629507308568276501626412, 50493119190084438502768335975461820811930907011209707554733679886314566808795847007003294864592011322534309119961686451232525352619839073499726122379440, 90154152822189493322324691655820087941744033102413532992948951396026423352161190114748080904744338290830544674092806043307905973086845992181910883201480, 237996199359525767852644366521357400003444049704315989716822608985993620161514470034239866768862146016861848874575435849574346617215847259779682224645360, 2131727853274339366610697702145245681493026888434689283869847398153600437932856287028295143887577141852819592633932792332809690833878370787584272456567640],
    ![0, 0, 0, 0, 0, 0, 0, -29535643215390503331075212790033983271390254472116861784712919878043349418366322630288847158240836534560487818228177219589758405383044041088493458950750, -7914161660176531307042647109754216253556778611328355458323277594312590985552299276693890296440364269957205686979376993360315976445536350533491943678780, -43195751724344604192237939711487710574596716675933038990436065952524692916148053048997206751111147525143040906808437845166228113611999458130676732779468, -32381876082027048930916118074288995908215161435628385911327758146178299490620118019925724216700220036840571561966227719775083398051612677728046790610380, -62028576921244891541687128696446672800557007481061173881535065822110595112256676557618670899923392498304204137749611073553698115045083647045417308790840, -152947894022934981065367513338275359643887054526877541323628153468691441539467140136344180260269595731333918610754014100110742426293111550589613858896220, -2455476475496864373792599662927738296477099915629717571444073450544437435041298242637641725306174904119958041913468752446996979354511566626299391348261740],
    ![0, 0, 0, 0, 0, 0, 0, 0, 24253192713592267727559533096457236908606215817461553098528314684015165032167933384475069182789111270685361740812539279053309805037071859155594893959540, 16716602735183144656303864851473904457332479984050703445006655378307255866626850458644649781726620179071181118748541013711166596593029630475804040862185, 34621751575710528251813445719607874731985228472800089215353300084571700225569337478323219916524371245417101337062282124052000757808818198999236555497620, 69316643238721559353015160126224111199949765772694827820756937630671558611422810688666403390421407543324483048011849346041254627934768380589860884683170, 55094667937244050153427183380642606800741425952381775833241052303871149519599637992022196657383767739508083989566446038670609318465383651733400336231240, 2500626103080576756098637051420432912871418245720678197091520788417904355518113871906004992544530205584227638289318329859868227791864991967169095871342480],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -37902917798254581049243420091079234943513787751080342500416697053793105866713090340898186600911027097365977825491846378652016158091009556209044520095760, -26260762984258226064949467284061572535983953744320170503749213855066587037787747612688289075575000202138244074168997307027906611693116842282130777342960, -64251179933477240940101001868108777494888183586891199923836879690406352730830532329096414101829154672872980131292898782708921181212883543179113321468080, -140007177175712548504474887560079975514958033702315839442505813690802648236975656731534116036260319127145536579732716981455704961462077020789344164991280, -2378141151345194914095101709106775525093215443813719788768617605724960503872210410294229229054904115808324763955566249106368911363764548496158139783266360],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 52201099533120865181565573535306026313887207514862793625144310852508783079853995802494292429426755698635580658481397806083102951649611668659634700458144, 54967927783965555991496960950861423823292346689274364842739008573834125660234575655053328965956583603751196562568025350464482039647701548400122983596058, 274202432667381527132349841466293957330008488428455678581733550525106998266247252121514898333998961962839360850047562238638890168164876278573347960448288, 2029910823983991441851075912361904930250213946908001098209466388967561330737626888557624247996692880969758770986795377071127516278316675160160151289481540],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -106944433238771565679872376078608767745049194444314064509482326653415952028464722437485778952702954183126104143914923284392145511518379131590529167124860, -337201025809619053253248090791828087887065457085136779044592625926802836969391172028963847932939795864120382330409146165732372681503561527247133391318880, -3485559468065684293235556884674975759598352466383976530056850196999266098193732356265190075251893675914353670904430000900737495138147057667279273877839120],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 371457135960086271658601300455100669024655136785852605644640074712061093666175956648197934387033723247510994737505304030379931882760574601282750688682200, 9678825395289494916155381266000558586114420045213203344667015156227102618835339860866200745119934653039836584740328538480179898407094083323607545985032890],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24252460030181242750401422496311381431656304141022835378759454784840485340432004100657346238559175361966675028161494740038208346133939626558798092326988800],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 14 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 14→Fin 14→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 13 14 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 14 d T,by decide⟩
end AquilaFiniteN27K13

namespace AquilaFiniteN28K13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 298670825732126114044147320028822045797428704483609897652757557408651442031738907509389404794939709634183313922965281961463697396079500858115171573768121916201443687838022130495362082001600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 14 → Fin 14 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 22073308599450927839635376742207993937914504619704222314493275089439185581988743540680742338645737497183505841209078761481753071029620573930469078639919588602110380906575077285587811200, 636009975822045944548380806663460310533374743359969938152267125294323773936995970377304697518496448796652076087024941572803995354271746742392016325276803089677323281855569032802515360, 399665999387559437994631896823770481631484948312663428573340578431188142591053906368913006930738189440045195558050498997558990355462765753695579685266567112000186066859941714771409512, 425336029199265525332482581292093379589977813243819178591454695001130751177349281210409490756981617968775230880752305392257279721937371086624344005453211624878099358134963054756344840, 243803309403289340614659557656461495971737722605870863891064558043635937826196335147924157749325836991268138956831195217381356064069363677110715995826101418246911892808033294652293930, 118478940272913726170839869346176938131659623255032099927487373226671885777745775775723191557368431655838303242377508168155106990804505757460645887726989295597938880781355886180271210, 59792336003519290962456936142476305663902007670494145660869705927760760098518383220695140797667326379602599576948605737509091154379002163848184593435770157036994782005212229827043760, 34397275642995658978582152351408696170141780860734408584790218637158291734342816344228269374488205875867043556190241287575727714762265906157139945648953214926999379351997476989740848, 17947433581039369048409291723187262647965726014153145013929536047016870355617959302222488912619503705207998129676115685348329203371575976374032917663181688876067952537906230329608680, -7287678978624327392805026715841724641504985996751480770551597105594191243619028396291456576171353720219731789908372001824565079190266970252981452886691569104562311257233504008171320, -64428973515897367215107219886902932853061919907188614490306431950835265637977451456782644918602931545339345637120866395958800275411217102628643122701526084526502352095055330430704160, -202926717861680605515336835991010105161338642764495493569088999740169096955837462765292115032177093571290436690168264382398710404149578504595371233591590248230037308918691116031332640],
    ![0, 0, 0, -376054888642109795730074475477797592947866293910683433722130054819339556865310312237217901650347521635144514267980429977535230252175949797725506948685894276637895533826675657348498480, -72237635897278645504678275074791751965654199862522047690628023897721313006857927378969085268463481821954405912951563770465801100024883479996071403230321944283621554036964337846396784, -2770817943718466386114353337625411868560444275011482164479914130343185867752680921366543014855328386153702634237050332628661225121610796777025207153188837389799231694769639381979440, -1724665198277248944152384917700526514909500728797799937584862213239663936252325531014981268686999401040086245847319180339268382550584676954598720755561538961189829059012893919694190, -9507877978048096957343919776363634337082193739567449464244117203002492491631052226476596356450203899974731258193903701856255954532692585190950181813239743708121163584402666218782830, -7450605395373930637578512198070569131401951304900345950425504974469324931687444618294568552465780328897343549004846255898115643638206773898231734251160882272821135096467909415671320, -7277277192717614365603752563580674374641664581600730978495052395950033043522407493466966484614502112176285343089833637726923297398272627735991936080590986314829182290778553445188536, -1767102723491979030048342550847083283718080091114270283453022292446889673807878217576904179373081608026169388031646367237635034405189330158752513032169815291451477826574944659785520, -2516150857256707278365438105086687710181116021454023411965023960350175573514142402912719396570045239399025292684059189612789237520600734699549097643400421286031134239908030886813720, -3612168266482454869498496796346182375759224065399727946329553715200340677090053490779092494339525710592377661355721525710209682001025551490316064976781033794720109317466492659145140, -24840196087809671529104857636980375488881678839676089287769829822500782606403776582159423328831197626823121288486666644038857855772899591838084204154251382775055038526376799559849980],
    ![0, 0, 0, 0, 7121544970995298288544734795303249463778541202281181286665950411030863360603988483758981349876177285274906376461875403015612487227507994436263583425055455531193303804361855508921456, 8504142523389610169432231098035818421626349947224153272951492063856950290570786142563327927213816348905551692485123898061473017675776205307993629541282629660444225181105369007941040, 7076095093993765305430212791637220068283151360147099636432453936445986515458510166363365677518222691213406923154022916130963707522855972646529347410676956982338024431026498782895030, 4466317519870643030311744448439541224470500494311735601791238847686750213858477431109279940317202829861905129252610277198392299434437263834760620285937343143927520432012041303460690, 2154380726899245752459881951256384516662384234625551869479963228006793549643416729794024511086629703337469096944262795130883770129597034740031092682229884781028354705679573081492120, 870814708491502418935894204314531286069351649026174353434622093802236670137900061372838796872535171811984433987426216158798369410991379693805469505764844667309828977454350459341224, 518586404615998998085012385582022007850482650511174281483223457336278564131256001230149107287138663912702133854435112474858309220599301378317516100865327217956145563496222665650645, 751432951453133174447922564678987418573084872477096366574654165281598883703975117709548945130478278607250482160094710505924719198880238189637402023877958148392624889663273631304695, 2715707314121202851720971466592125316892279436339298032293799801875660657935881604530489325999005518264498511980197000733646304595004541116355036883885004788733501475556863182429250, 17773082116323639096529906244227696002759994792721876213363661309744216638919027854650549242303621029193649812598432000594213280244987677870556467561463304058172342550455095808667470],
    ![0, 0, 0, 0, 0, -475123408174733507478769512411520171934081684448473158311101784749473455291384205003796591747584679145845412282381863416440965349869347445287145865389596445677465932778433662008912, 12802549191344429343136754767106020572212619126059817378389055207143518861936306480863535185362812996676014758861708477338275302057020376371639962239169813765983713038358540753190, -127284399500935486249640078358584585229627454016519561763825009596510791258078583383028306446735767935130242565928816823558394339130302903689040328672529368381854276506911145445498, 357586047063019627939670627944240839837899333434961662327125362828899419994177366010450187412465465131096359380309282441090826559193879495363019661356549410616722515974290812883816, -198448426122192599694168796637733276045996154788674652113727377157771852981159813540006856966641838743558800526331715775018004727416168766814964457320066113665654182112314269673776, 146589212096279391913794778498064527454299351001040265562033893797251953591528079962543899727383218399470382464297398145536276108059806536926413099296855019945790177242903626442734, -235298995749433214402281295329762224621985855971288915834798874561074580447928242345392778498887707791053545455076693030061034221852785606189777166782179681807063657882043156888178, -512871809144081822607025165751645881670750521259034113655518327071550376892445602644738298422447459545013796443166226737698333433657563360852225711708779361392672703125530321403628, -8499382833770740731034229676839423475262576847627673975450181836295368369694733878697123773141886111181415128068091489730588496482316415551774091117092824508457979011279427344570036],
    ![0, 0, 0, 0, 0, 0, 106028145966270084273479951445636822498183891940051099248984136572378030096391963036397972293435628418419033492579038692426072788394468090654848822191510683337813397949163033894250, -17200759395873499038414529134332492395607187800299194626278027048756464210996198839664894604333712881837948134758301698037738463934664952162039515343777260373168030470729894208790, 113705463955159801893555429555619281426488749657984413645675913245730849631203276750425678949512664684453280964573970297335009031404435377374129643946516087355697871359558410843840, 186036293630567716225607819270641083790602151452917202515736508366169629841791829799660814810428876413794683652193478857633083185886229278969296470714137452946189452494065666944384, 112156832949848132027249586319274788606604709236176427029264971499990523701850498295520551381587673831659211318254316528016999503227640041990840931289800283980120389873631761788920, 268310845273482824109700832192288853737889085654373559972719280401881482921492425989063853489719028248843214131969649978367415342947197222128424180634302117637465822691402667041080, 214794340225710262950671549239792731010386749650377810061588722506529817697957976053664653637723622798611225922475787055378485347534155355213644863594361276701673053576185787627480, 7287007543752952383066500788322138934273770905606558219352625416535702828759456371174204850152604415522383690592599409323258364874305456712229219643144263463515499027840148627919720],
    ![0, 0, 0, 0, 0, 0, 0, -259113179474148632739007491985933407160003823610156312548959839826459711742169318184366603377934824578361109991089086083367977734423807515383013962983192814626903866975385409539860, -41285261865969556375267545039201963906888728001693586152938400824721151354559451604132483538558323812837483693277320721350284788142545035101206597356335968082195910193194282929950, -307157763945398516561483419829654384430586753141321776205963037020332606929796966500747724604353463821059888020358221260495244265649221681224434180087898811826628390182890879039490, -99267255400002269438766126787038506432211883892538415973299492190839530596468380371475317435210672748461616658228818583782381746936762468197439203758389411148552977021255881886870, -276661804365453880241921460771776058037028578904183686206427328460907832475544316174882203101924802620201421443573905324668970598491415150595988314275867489026806473338428521393030, -130027296987005879981767658729313450378778288755297805681964765908376165165394765616954062033008791943582111520182540525892377074110854402407473812903890760826389220867603632814360, -7524626782274763666921880328250126563349790830303215499716281113403347726061240225659497720107934288250422885238786510291311930141608961689726607016597306808011654861862178039543880],
    ![0, 0, 0, 0, 0, 0, 0, 0, 143539987571616871645584816142554524698976791335142314037400637694232040582078639062915704242358438619996130171030363902614344376869646770336279288387516865082597641473792210343610, 147364918792395649304141360503574601230480242720085247060766461799894751319485686985151586499938677437949565230751556302774349375183654811555927986632382972143529731395749930873526, 85486644653024366253481404145851754462170043705077574732713222653306640327931393625430918095462535948531418326512190308691691001851431454067217170062169853176632228331093501884485, 182407459142536324484973827420181185850014087574205127226334257149644308786101866481992963817246594376989448354611224793492165190814404645614181494186835270489074665017957398554215, 14341120605482168960354891554455699097806905550201349641093681370989650551048541783394051716312097337047857758751837169184155530854962429506253406130746118961307979028027557177250, 8362192183219638280097634956729534798511273437949298897368698273760100238531223680541548629634780080125445095039870272884227883862581055646502818635677581717667555975167872124403470],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -189948321298296746249492270209773557491822317665978373366712920345235972784005388924321215495797778414722012755179845695284230903491043793027180189174891865383732096195663007485872, -45241962298183352057366210627772195292187814070868866589830470955993464427955875272627501770769538957038582702674576742676191329982696463331935058594839320167159352007813683032760, -151470048436861425657545054638150688490288857238983889855684553941493716564788557316864948771751264813789955961140475386898851835344585659919495614594649149246716178564925707106680, -297094687819351655721654032858899749331377001739462731223743238530954829838431414625504147516827961889337932577965441097901255078260194286147452099016453523659665311362897530459560, -8005119359757555241284850910034852667966173769828141959910700657470499926901688930552063349183812319705715668755910709355419169025944947648364453149926953674909259604196414169087760],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 156396492727767426672291567230418936965590743536674256080100263730447546913413616014095405936159585901623136941325831501978971005933677018827368560646855293674342349609052236211396, 47809529089747112335587604159007117429424531237362563065398199854175874564197898236338951825706922174659424220827701938664358357650147183741833098529756361283475628894831612252036, 299964800933425842491957172672018449016732992065797020982432243740127137743634513850617145261643727724124338798432578613488889209285652088422822512942533893084758581392338201112912, 8577672098746099305801567009567944310779450265422724404807069705570977460928768736273446393478267719983885564914148319404922509864562181306843988511625789476095741361806144045987760],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -116691673553280657309199026873954638541174589589255684249170756379261458893600737122924886559852083771887324774510671145455899014282141500193617859238413446578895897231451748098275, -153520068788392874716552300157956808366828944366051295906745501833676191176089372681376369703997559308609442353876626046827141628655911810417796225144242180181188822253142961310110, -6262965074998033218142362352545209163780258648334012655176794420035769563194801458021096432289164324486973531068858997511143265636284088487826445711821192755320114984971424510306040],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -550952970093054636828495091958716362534199973579967230102632300538313805708006942888439163659511034569845392377394631880385386379726555611416924783685624468623583201860334950898900, 3754849122537247978653895020044243864792142281546314002587862318066762366273161801043470554899882562697686169422655422510447340291102388985259147483717422553316786370947865377274350],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3249256597074221055740377467025866567426266723192638512527643449967557324355283219623171501024944282316682980410943933742035405568055254393558348602565587827317254876595561718273700],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 15 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 14→Fin 14→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 13 15 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 15 d T,by decide⟩
end AquilaFiniteN28K13

namespace AquilaFiniteK13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_cuts (a : ℕ) (ha : 13 ≤ a) (hn : 13+a ≤ 28) :
    ∃ D : ℤ, ∃ L : Fin 14→Fin 14→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 13 a D L c i) := by
  have hm : a ≤ 15 := by omega
  interval_cases a <;> first | exact AquilaFiniteN26K13.cert | exact AquilaFiniteN27K13.cert | exact AquilaFiniteN28K13.cert
end AquilaFiniteK13
end


/-! Development module AquilaFiniteK14. -/
section
open BigOperators AquilaGeneral AquilaFiniteCompact
/-! Independently checked exact finite-cut certificates. The strictly upper triangle suffices; the remaining matrix is reconstructed by the proved rule. -/

namespace AquilaFiniteN28K14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def d : ℤ := 56725229776899017938550074606276877834361426264692325015254270027274274194183843022380086546421842638054756770388657745854785016989041191432676100746143854579122769756449813759707693926167049873075840
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def T : Fin 15 → Fin 15 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 972584160417216270676868356264291888361414931806274402574004573510574921574941239963428575547151739089930062166244760311032345124057982017576563841082039652166487094800440306212553633034654032480, -253890678449985757686692078597098384950830650619128176286693022694277497911196282743977069732758980180189807609101641541084778387194569735316571051701772938113690166242430764972269324311655587200, 97938510609447199537315563708687468162519045645997198945945959006062661496246205124842504119122044143451482585089562483275038066364046865074005618878388399641831693270590342419587065114875327360, 61471271419273304581293546678894403689185535615993030430892022536910373332065221559184705043573403775230189266363922320639056613161635038329150827525968933670378096439453159862331001209650587168, 32383588725273979540418300532475049699501574377793251771080851763109516868872764894523752411687960807060419239816430421823102238174570103690829973639662670581107095675797902868771918547009410688, 13425838029367844839577251922013971203596633553284905117421963911771064031971375096300050727530424555079091828321153266657955247172945525230718491930898684666110125819248397175097432994084559648, 8524862276954495374896742857668351896806958156442314031876986755662954722942525871585381748731044743230395696158955334879966114232756672971001417110254427989018067600130490043609848569731785008, 4848554092434840255611578729579135628242162228237115498403257683399038325997403865334028550399257107862294313200530005760511697256978379879686894815449177105066930560188534091032835336195746800, 3873196935901721817799571733920917135032621315362172290204826597887219297655166404118649558910975251192927051303755212654639826296188479670655389415163290188671835626341957027465193286460450480, 4977901610021504495254223565699811134804004640678317671154889276144909996951069645448911053815832690039122674512371206421168181180271024582073266071776370453444060080630978407591954563562783088, 523232660285944917450380403160750214652780949481047078406688408093099769250145030306567920791866791589296557912707157198466014171671860156236061544401756247499176356889147526316811487144640100, 8272585645567927580721373057086088775499935293183794494076998042864194807577037869430570245691050089046623921910918659807306225876740622356365093264111437097898669187544669756361703570166926908, 55551200038932609123540503233437319409187360147687289696627311241136733236777268266483513376372270601519930488243405318703928530836442536501756913052617542921155785426865959391711540711488640196],
    ![0, 0, 0, -120847872254881541432431317371048099697825786921042519930166048195019686468931760100760248409925390058888332569885858097007342147584959726451967955346521231892405637553497345316268138186445761888, -18050272995914481934810909292281503137027605147305012651236718994356048749906368460785077956066160912044262778807929265553185618098308741041178192780407320999519105370467095177543288146258963008, -3470073673476884074541959121752459317785032108516300198639524787758920505110749162775185466525714369879519198552097509011595438225745421637124156129417924571933083307062101792022450279265638624, -1412163751858868650557638550462528543260635464026313543585202806974805769684139704298160523226442010893391774379481121362666134827752971472091028152772029482249604980609411801354730497854313216, -1294796275034726610576705117891708426946333912331974541613077079403291642084639801449528179899078702234036599190577737263998355351028567770031563888939559296725168840633084832201585734489978976, -437418337053709757149147965053889707172364390652679273033818467614595045895358802452659412063388161440041648707577876711989079607973968205250156069596030732566869440474944618757310309956213312, -424830302507009233608306873340671031987332071543388947325568198005969303688856001632359729727772280535647270080086293509385433196923164954713541459263377482537412483888229013828670704844228448, -77412588584099652156013855044870430119542695693900096332591949558990324572901958049735350750110515691122565271290341953174094899559317618325412534244278864873900286317489850490144471631444992, 421261385699146020960693441152300549751614518209766373986649315799583800689759204554203814701712926523854152472455577386286814038288413681525925211869915739352022589139676252313862564804840352, 431079616912198630035864453166788779265211631387774374890486825660191597187590879599710198128590438077101958219468950873844212118389420077808539353030526892879328116356663092227011762186579392, -1944458145648013056860277155073203776893918135847724605159232139370678027200421366781956069768733359931563635927933612132503155976270830565673810265631009600414891240151664238679732625351431648, -21041170757947235873240848600380475434798319959554044071327579497060771379293102965329058410910377083430696658650977106183458485215361863259400294135059847516857801129684469626982081169603338496],
    ![0, 0, 0, 0, 1781333622094340507871552569942947917737183718669841437815320427476011902645193922475192379211950002290410668822400858027460127006558475616849011449553614759919056395991608232643912138422706048, 506396843465416788058444681109227881291253563299090782855739452439138919697727531804606514588951663586150353991591364533191292750332561425613297550839108693631949564069346933857050463366217888, 557339989283734714722236169535373367578791617823283604533635861461089829716064885439518582623741063800677514165531756549066549623113002819210224812875083204153517781571965002564545195665383968, 266626308131220888880579970965172417440452493178505145298970998888022186904385593985561994860337733920232490705923999268564128525776329562608686869204009822930902477547466330617033018977618496, 214673629435933403535559627235573227970053694690652999756201425141366767971660524204703064231139101021456730853279673559530024557500876894179511509659478150887936269112304009263934842063031776, 1139535350730895563547596003442718487206279586141169279581889019791674837835856924176251405079058946752190900222711454110292754981781854613173558012690132762937504408638759717519085778819824, 27416874018194035031058829795011369554603090015397455276372049731561405265188241999450795922735606052584851433306420300942814386095896777043758033310858117742097704938159008665537537911660579, 107997144516295284953579833254742433806623035321040273087179862886855721613482063535369159390248081770719957424349113865999398304527180611086287059371850693702766337135459796748536345024084111, 166042340955626142203473025162962967980372210195914093446466235111138130812421698464486697438580181138726029883333158574764244599680942518051133188069798846730816103531935663606130271586784406, 869819672949096930039358913329631944067902049428792480484852710415566339714991846467380090745765866476930358672023270382409788066198460491345692121248345560162526688854163767638529486748849534, 7468484365452263624325048377635912483148720474342282257903301103071187147032831793486869736096598767102676533060934171935165818736118905076972545281946552067035567969502052573331751806542511741],
    ![0, 0, 0, 0, 0, -27844121942376702783501122892683619581262888888320149350052278598511597550196326218358734732031258778891896403736377716787437615984658023149397931890837787587462669482682263717867294338848000, 22318756724243748068821680683818487639456264399535930285623155194142521372174575398918300858674462622863727569892701193879037697734020827782669866875941132170937023484674523052009364590470592, -16091417466692303137816341978013067244914805857139029102047819995234222128763167726953652397112935218165110140470187277739613449723110333558188423974688322940001089967472969585782227774757312, 6792636725616799810561785263861908245488343428811545723477701853959818535817720529127788505055725965209049745643624601536152994179883612906032722071977997926841422258297389068804861506750080, 9583480616254212970974986178180626626325468949899838397776205366133569032126555120964370762922743331596906271454917743958554539441357838704986376213246175041647975130057950236472369799842960, -6548599290242978545175329435193770477288443523883152948573583292574644562154565019689597220673454676125485826813026274402897425926669707500856182399715812514806864820341415608469342938110560, 17043184039743998050405208499518955900235901989263493000656263659973977887471962621735771001025265511955027264150399053606485328568524512349782829014892243742376048291500004977123055944158576, 20239888962861311495780881923275117292506802732011365673733338553085520906115217625485314955533841323663833990795480226139696061790800486717947476836549291258571411543355209519247974244593216, -172519670259327854159387419960747796961110196811335438064482709095532759528140063521525399102342314596015292382732692221018996668668302231313241758776971457283263098792503094423634399514412112, -2491998099393449634905746112287431536309135855187729870828174231610134953349886723538217207741925869369427240568967797802342715065934153551636352302121542148928163687138086517513958778348147040],
    ![0, 0, 0, 0, 0, 0, 196041180123683728362422959695584058303700486133362582603038042670495543127580061307600107279592218162142379058613370797587051567822367843227205625981705968405891829585283104837041079402112, -4379513769392565778513678766296098524977199961421609485926991282219746554981526982227415483649603578800774200203235333797408516231453689932849146687654430328170089276291465008355108510874752, 5921865161006052395952347932913667963540823536083050501240777973390373562432890206994372810255255416262443370822762097061584714088526843720386655873979196281009570047371829916343396496251276, 2251891696896357321804577679983642382206005831662498858182243964665131306114286082871281434205493326557432717639822101404174707948465298831073483829367147582919425722086030148440525965802828, 16615511456268969966672365610820933698869777881628497414556048736120693333505397533475578120631285840128098517113089429304659757413984018838250477435242309537786766072302499672040154385139784, 18919214024378929151674705444139224497138151824817185771522623422839946472701285702586198747499522364758285332831556466374860607591940618506565373589200992891529163565018106823935459200813608, 44809184424773840312768547669509740530075464263495152936876986704893638035994087903152045708330878109372032124477952099024526390798171605267442762817200672129699537511070349857837305595687112, 152173724913543207678520733562128548157743992505891938835758473591395142223722912109258184617944887817198633348108865876352752970037206591279291064501208580160116097766558391449495185631665136, 1473994410644377281895326462608714451055182427267969742380962247880020901461801579852984617646386086793162744828873384405626208085983022861096439784015615281211176465320383242773091875993159260],
    ![0, 0, 0, 0, 0, 0, 0, -8149203409531136720551246701973769420434972863660882467628179292875528839275679793676457555475005570445006148186469465101693722407735315948594238939760464563049223722530505789167580058513288, -5814088342576315702084611418714476158700219083146813407109129853929715457215126121513620763289061439138941987416398686386264011661901490168170062481265166385813176587314379915919117719075808, -7975523739592171537154715588503041095625163195902423360650650328008804914977679069918004819179688513682343598037439913571694224477448231710023456109746487510318417807453528434756366603702208, -14746639836709817784393548129592150737513378190242676132362837042013961430257397182879057156580241768431633677734247016511682210914691962132996797966948386788872424016244883328411463692598496, -14050323669562606848675265775309760658594260228645988580055341341860065999210712231089783640656199185762802193109930299264766485875636133637914249321664277403031023101671332335888275445644112, -23608954409623898443098124609552868078162522647076407758561766778801801479191522115239424101596563847113967106779964248378572540198043726165261413740480804889762095205781713000121937797003040, -59914618406010791147918424750894549085669612874166862292384498289127939240334291196390853221808046656819488228376736115266370028730396379095673896167394827031695301938427851297097579298740736, -1310361120799649201201968685890508996961773986046050495958399649798430140771992333301464880942792460506606869525215361473148866069115537647553459260837680696964901592901283744210289914431632032],
    ![0, 0, 0, 0, 0, 0, 0, 0, 7099378619629724119391928952595099776200336251025973262962692640488428741964564527034330338104704233334798255407561988876120737784677695495216246340636622092281483982796128687556165258430416, 1473278720466088882805736116720159307080592630491908274626061805504534456128188328611178170896982576034617179866693649502881284041915626137166098999081721671553653400374891652990171183004692, 11224919702571649456542862082086322098599989399534679179360666854249968628317336611087044726243972734573880085039871562288349027307238208649562110444105103259296433594205082627424920850487063, 9805568562176843506007600135862522784660351530806910025530222347052942564202559623304530417623270586595503825967612754048021782957715972681697413035328742029095727666201901077663726600259167, 26373100123689577626217464904995191984103538159580991311319401007225937750492595793026401107004893667108050927014762254606488401653735090355948042640141714611692624039067432185050049623028698, 20021754110612702871505443278834013849103148646128072745600889391204260228234407722038678101936691186954063881849995742041688858876670871305792166488984728735697133675361047729243390713334414, 1233811004047937364315003855253556454277647209363214982949365889338534292230932427518648960749500700032494718778977981147741925818035127204863935834751094034849858645001899595086268231983160185],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -6016359741794083293622722165667428918319202816279810070704471050070541567190850790877759562622076709719972992710526523865039520392334503059571831205306839595631224185968542625635280483334520, -9839019464728331867856607976715604355493419855234250228906236228633130626357074544806409524848404181830216119897861000054261337673558119877758759160874007161910869878215904534091945065253632, -16196152925527309173732797200119595521390725937456936200154043472287450807256089982727941984512435146887256764254243503618320121950255748628961302659005318098812229856499596443403025032137824, -32273590977600098325481165985820844479900847163018211646125480510308647521449187461576606178550130238509765125956809715754590067073588066273757138247390427695449054238818440230197343691826240, -38283271961877688112597924171127164557805650674348899220829719169779011549186984381866138123636948751329901443482472811633631064561930971540513541955240312314926461551721165721639450357331396, -1261620486884252418487438068240755283874170287622395044732015736680640021212850567175201191754138512901397531867275303681605011712714025544194720744531591646508232869531923105695564299730156368],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11800782221396466658000914920634078845275923634736952123317577486017908538286715581393484212251396049285712042881371277699457082977354115773431396209564515895225372301870841972484122085358456, 7965253164196089595882659236123723800989623495991343633424112766867202458471773725209895670883517093873515338215042180124744446180428356457844190019591317767306610012099507518886672499250736, 22073543428583887542806123512642203179984660561001016712166773850451785430915201809235363009965728083778022705640485960055002027399058957410732641453126186350268038580544552136528520574734340, 120710027731775253169707437871868383974905987464485428917073676989279910548749425462507793176049179367385585470269200158474077857640355205112055255296651240548260555581605861154387419879548768, 1594544991510129278750004583438177561065438039369432344830945728966068427605093871492690612162772224564095643039908028766668699432731013927565429697521510643579350537436005124532217577332024620],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -20988386811636228370528219127059741549429858072620569185362020030298842052971483901279340698317306842923039226891348149766990870513098992975273655231915741755897280094893449791909702006343769, -33528143922449248360335599727857046901696424142042506429304403485956575582925948634810166140046616720149850339590063855098383644855232589076057940271590170182789164860142210359778461111382208, -213545881591292945345065171027906595861739535642748208963909527300353354628714672785898023000132958493300918134130668214847273275709910135595864457652275228729347512020093318461434068640723376, -2482773067194355230206689468090487348613548421585366046413347972673735543305337154431355657429842977179560773716328942150843424938831016634920419419698028189559138599144899104371119859583601408],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26494256546078460245820456153247553200830974842991273408547415019739181046157375620936726322749815789150521801712964936008532121726136038653010619287894924730951362019704134562060691888560570, 120700929145069024470419432565796827799653212306002535543279907655181036586396902796224250651329740314387417481343556541607898306848576658212072035186430060452606791393753547581359561626795026, 3713378698656060867006252943387476293158814868343876174100913174276019559514915004630852782560703603757694556742425714301103228889690839414125633836878197485324903315735002322368758279152134853],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -377417001971840993787566161917502619374411804558623693070815494345628974707131321895768123265559809807450383035233659898997506933508506757407986625097162587352838874546010851359472108394908784, -5583586080431962383138012720341071299458163745653585526677074465305674342973243738776921936079988840148678128179448095155181445993768313188242291695199662836960098620293736192187941013349066784],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9607713274588781094881250143811524599751448332972153797092179557716094100852684418845842225770217870226658805268760415644314127349822345236763000360051513724954522277225255124245136443271681860],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def Lmat := AquilaFiniteCompact.L 14 d T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert : ∃ D : ℤ, ∃ L : Fin 15→Fin 15→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 14 14 D L c i) :=
  ⟨d,Lmat,by decide,AquilaFiniteCompact.skew 14 d T,by decide⟩
end AquilaFiniteN28K14

namespace AquilaFiniteK14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_cuts (a : ℕ) (ha : 14 ≤ a) (hn : 14+a ≤ 28) :
    ∃ D : ℤ, ∃ L : Fin 15→Fin 15→ℤ, 0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R 14 a D L c i) := by
  have hm : a ≤ 14 := by omega
  interval_cases a <;> first | exact AquilaFiniteN28K14.cert
end AquilaFiniteK14
end


/-! Remaining finite certificates at k=13,14 and total at most 28. -/
section
namespace AquilaKnownFinite
theorem all_finite (k a : ℕ) (hk : 13 ≤ k) (ha : k ≤ a) (hn : k+a ≤ 28) :
    ∃ D : ℤ, ∃ L : Fin (k+1)→Fin (k+1)→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧ (∀ c i,0 ≤ AquilaGeneral.R k a D L c i) := by
  have hk14 : k ≤ 14 := by omega
  interval_cases k <;> first
    | exact AquilaFiniteK13.all_cuts a ha hn
    | exact AquilaFiniteK14.all_cuts a ha hn
end AquilaKnownFinite
end

/-! Development module AquilaIntervalWeights. -/
section
open BigOperators
namespace AquilaIntervalWeights

/-- The contribution from all non-adjacent intervals crossing a given gap. -/
private def longSum (k : ℕ) (raw : ℕ→ℕ→ℝ) (p : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
    if i ≤ p ∧ p < j ∧ i+1 < j then raw i j else 0

/-- Choose adjacent weights to complete every gap to total weight one. -/
private def ω (k : ℕ) (raw : ℕ→ℕ→ℝ) (i j : ℕ) : ℝ :=
  if j=i+1 then 1-longSum k raw i else if i+1 < j then raw i j else 0

lemma gap_term (k : ℕ) (raw : ℕ→ℕ→ℝ) (p i j : ℕ) :
    (if i ≤ p ∧ p < j then ω k raw i j else 0)=
      (if i=p ∧ j=p+1 then 1-longSum k raw p else 0)+
      (if i ≤ p ∧ p < j ∧ i+1 < j then raw i j else 0) := by
  unfold ω
  by_cases hc : i ≤ p ∧ p < j
  · by_cases ha : j=i+1
    · obtain ⟨hi,hj⟩ := hc
      have he : i=p := by omega
      subst i
      simp [ha]
    · have hlong : i+1 < j := by omega
      have hne : ¬(i=p ∧ j=p+1) := by omega
      simp [hc,ha,hlong,hne]
  · have hne : ¬(i=p ∧ j=p+1) := by omega
    by_cases hi : i ≤ p
    · have hj : ¬ p < j := fun hj=>hc ⟨hi,hj⟩
      simp [hi,hj,hne]
    · simp [hi,hne]

/-- Exact crossing-gap invariant, without any assumption on the raw weights. -/
theorem gap_sum (k : ℕ) (raw : ℕ→ℕ→ℝ) (p : ℕ) (hp : p < k) :
    (∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1), if i ≤ p ∧ p < j then ω k raw i j else 0)=1 := by
  simp_rw [gap_term,Finset.sum_add_distrib]
  change (∑ i ∈ Finset.range (k+1),∑ j ∈ Finset.range (k+1),if i=p ∧ j=p+1 then 1-longSum k raw p else 0)+longSum k raw p=1
  rw [show (∑ i ∈ Finset.range (k+1),∑ j ∈ Finset.range (k+1),if i=p ∧ j=p+1 then 1-longSum k raw p else 0)=1-longSum k raw p from by
    rw [Finset.sum_eq_single p]
    · simp [Finset.mem_range.mpr (by omega : p+1 < k+1)]
    · intro i _ hi; simp [hi]
    · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim]
  ring

lemma forward_gap (k i j : ℕ) (X : ℕ→ℝ) (hij : i ≤ j) (hj : j ≤ k) :
    (∑ p ∈ Finset.range k, if i ≤ p ∧ p < j then X (p+1)-X p else 0)=X j-X i := by
  rw [← Finset.sum_filter]
  have he : (Finset.range k).filter (fun p=>i ≤ p ∧ p < j)=Finset.Ico i j := by
    ext p; simp; omega
  rw [he,Finset.sum_Ico_eq_sub _ hij,Finset.sum_range_sub,Finset.sum_range_sub]
  ring

/-- Exact weighted telescoping of Aquila §9.2. The correction of adjacent
 weights above suffices for any real sequence, regardless of weight signs. -/
theorem weighted_telescoping (k : ℕ) (raw : ℕ→ℕ→ℝ) (X : ℕ→ℝ) :
    (∑ i ∈ Finset.range (k+1),∑ j ∈ Finset.range (k+1),ω k raw i j*(X j-X i))=X k-X 0 := by
  have he : (∑ i ∈ Finset.range (k+1),∑ j ∈ Finset.range (k+1),ω k raw i j*(X j-X i)) =
      ∑ i ∈ Finset.range (k+1),∑ j ∈ Finset.range (k+1),∑ p ∈ Finset.range k,
        (if i ≤ p ∧ p < j then ω k raw i j else 0)*(X (p+1)-X p) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ k := by simpa using Finset.mem_range.mp hj
    by_cases h : i ≤ j
    · rw [← forward_gap k i j X h hj',Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs  <;> simp
    · have hw : ω k raw i j=0 := by
        have h1 : j ≠ i+1 := by omega
        have h2 : ¬ i+1 < j := by omega
        simp [ω,h1,h2]
      simp [hw]
  rw [he]
  -- Exchange the p-sum with both interval endpoints.
  calc
    _ = ∑ i ∈ Finset.range (k+1),∑ p ∈ Finset.range k,∑ j ∈ Finset.range (k+1), (if i ≤ p ∧ p < j then ω k raw i j else 0)*(X (p+1)-X p) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ p ∈ Finset.range k,∑ i ∈ Finset.range (k+1),∑ j ∈ Finset.range (k+1),(if i ≤ p ∧ p < j then ω k raw i j else 0)*(X (p+1)-X p) := Finset.sum_comm
    _ = X k-X 0 := by
      simp_rw [← Finset.sum_mul]
      rw [← Finset.sum_range_sub X k]
      apply Finset.sum_congr rfl
      intro p hp
      rw [gap_sum k raw p (Finset.mem_range.mp hp),one_mul]

end AquilaIntervalWeights
end

/-! Development module AquilaPartialBinomial. -/
section
open BigOperators
namespace AquilaPartialBinomial

lemma alternating_prefix (n p : ℕ) (hp : p < n) :
    (∑ q ∈ Finset.range (p+1), (-1:ℝ)^q*(n.choose q:ℝ)) =
      (-1:ℝ)^p*((n-1).choose p:ℝ) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hpn : p < n := by omega
    rw [Finset.sum_range_succ,ih hpn]
    have hn : n= (n-1)+1 := by omega
    have hpas : n.choose (p+1) = (n-1).choose p+(n-1).choose (p+1) := by
      conv_lhs => rw [hn,Nat.choose_succ_succ]
    rw [hpas,Nat.cast_add,pow_succ]
    ring

/-- Truncated product of two triangular binomial coefficients, in the form
used before extracting the diagonal term in (9.2). -/
theorem alternating_choose_product (r p j : ℕ) (hjp : j ≤ p) (hpr : p < r) :
    (∑ q ∈ Finset.Icc j p, (-1:ℝ)^(q+j)*(r.choose q:ℝ)*(q.choose j:ℝ)) =
      (-1:ℝ)^(p-j)*(r.choose j:ℝ)*((r-j-1).choose (p-j):ℝ) := by
  have hshift : (∑ q ∈ Finset.Icc j p, (-1:ℝ)^(q+j)*(r.choose q:ℝ)*(q.choose j:ℝ))=
      ∑ s ∈ Finset.range (p-j+1), (-1:ℝ)^(s+j+j)*(r.choose (s+j):ℝ)*((s+j).choose j:ℝ) := by
    symm
    apply Finset.sum_bij (fun s _ => s+j)
    · intro s hs
      simp only [Finset.mem_range] at hs
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro a _ b _ hab; omega
    · intro q hq
      obtain ⟨h1,h2⟩:=Finset.mem_Icc.mp hq
      exact ⟨q-j,Finset.mem_range.mpr (by omega),by omega⟩
    · intros; rfl
  rw [hshift]
  have he : (∑ s ∈ Finset.range (p-j+1), (-1:ℝ)^(s+j+j)*(r.choose (s+j):ℝ)*((s+j).choose j:ℝ)) =
      (r.choose j:ℝ)*∑ s ∈ Finset.range (p-j+1),(-1:ℝ)^s*((r-j).choose s:ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    have hc : (r.choose (s+j):ℝ)*((s+j).choose j:ℝ) =
        (r.choose j:ℝ)*((r-j).choose s:ℝ) := by
      exact_mod_cast (Nat.choose_mul (n:=r) (by omega : j ≤ s+j)).trans (by rw [show s+j-j=s by omega])
    have hsign : (-1:ℝ)^(s+j+j)=(-1:ℝ)^s := by
      rw [show s+j+j=s+2*j by omega,pow_add,pow_mul]
      norm_num
    rw [hsign,mul_assoc,hc]
    ring
  rw [he,alternating_prefix (r-j) (p-j) (by omega)]
  ring

lemma choose_ratio_partial (r p j : ℕ) (hjp : j ≤ p) (hpr : p < r) :
    (r.choose j:ℝ)*((r-j-1).choose (p-j):ℝ)/(r.choose p:ℝ)=
      (p.choose j:ℝ)*(r-p:ℕ)/(r-j:ℕ) := by
  have hC : (r.choose p:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hpr.le).ne'
  have hrj : (r-j:ℕ) ≠ 0 := by omega
  have hR : ((r-j:ℕ):ℝ) ≠ 0 := by exact_mod_cast hrj
  have hchoose : (r.choose p:ℝ)*(p.choose j:ℝ) = (r.choose j:ℝ)*((r-j).choose (p-j):ℝ) := by exact_mod_cast Nat.choose_mul (n:=r) hjp
  have hstep : ((r-j-1).choose (p-j):ℝ)*((r-j:ℕ):ℝ) =
      ((r-j).choose (p-j):ℝ)*((r-p:ℕ):ℝ) := by
    have h := Nat.choose_mul_succ_eq (r-j-1) (p-j)
    rw [show r-j-1+1=r-j by omega,show r-j-(p-j)=r-p by omega] at h
    exact_mod_cast h
  field_simp
  calc
    _ = (r.choose j:ℝ)*(((r-j-1).choose (p-j):ℝ)*((r-j:ℕ):ℝ)) := by ring
    _ = (r.choose j:ℝ)*(((r-j).choose (p-j):ℝ)*((r-p:ℕ):ℝ)) := by rw [hstep]
    _ = _ := by rw [← mul_assoc,← hchoose]

end AquilaPartialBinomial
end

/-! Development module AquilaOffDiagonal. -/
section
open BigOperators
namespace AquilaOffDiagonal

private abbrev B (r q : ℕ) : ℝ := (-1:ℝ)^q*(r.choose q:ℝ)

lemma B_mul (r q j : ℕ) :
    B r q*B q j=(-1:ℝ)^(q+j)*(r.choose q:ℝ)*(q.choose j:ℝ) := by
  unfold B
  rw [pow_add]
  ring

lemma B_zero (r q : ℕ) (h : r < q) : B r q=0 := by
  simp [B,Nat.choose_eq_zero_of_lt h]

/-- A finite triangular sum may be extended to a longer range. -/
lemma extend_triangular (p r : ℕ) (hpr : p ≤ r) (f : ℕ→ℝ)
    (hz : ∀ q, p < q→f q=0) :
    (∑ q ∈ Finset.range (p+1),f q)=∑ q ∈ Finset.range (r+1),f q := by
  apply Finset.sum_subset
  · intro q hq; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hq; omega)
  · intro q hq hn
    exact hz q (by have hh : ¬q < p+1 := fun h=>hn (Finset.mem_range.mpr h); omega)

/-- First double sum arising when the first index is inverted; the
 alternating partial-binomial formula collects each column coefficient. -/
theorem first_sum (r p : ℕ) (hpr : p < r) (T : ℕ→ℕ→ℝ) :
    (∑ q ∈ Finset.range (p+1),B r q*(∑ j ∈ Finset.range (q+1), B q j*T j p)) =
      ∑ j ∈ Finset.range (p+1),(-1:ℝ)^(p-j)*(r.choose j:ℝ)*((r-j-1).choose (p-j):ℝ)*T j p := by
  have he : (∑ q ∈ Finset.range (p+1), B r q*(∑ j ∈ Finset.range (q+1), B q j*T j p))=
      ∑ q ∈ Finset.range (p+1),∑ j ∈ Finset.range (p+1),B r q*B q j*T j p := by
    apply Finset.sum_congr rfl
    intro q hq
    have hqp : q ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
    rw [extend_triangular q p hqp (fun j=>B q j*T j p) (by intro j hj; rw [B_zero _ _ hj,zero_mul]),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hjp : j ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [← Finset.sum_mul]
  congr 1
  have hfilter : (Finset.range (p+1)).filter (fun q=>j ≤ q)=Finset.Icc j p := by
    ext q; simp; omega
  have hs : (∑ q ∈ Finset.range (p+1), B r q*B q j)=
      ∑ q ∈ Finset.Icc j p,B r q*B q j := by
    rw [←hfilter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : j ≤ q
    · simp [h]
    · simp [h,B_zero _ _ (by omega : q < j)]
  rw [hs]
  simp_rw [B_mul]
  exact AquilaPartialBinomial.alternating_choose_product r p j hjp hpr

/-- The coefficient at j=p in the collected first sum is binom(r,p). -/
lemma first_sum_diagonal (r p : ℕ) (hpr : p < r) (T : ℕ→ℕ→ℝ) :
    (∑ j ∈ Finset.range (p+1),(-1:ℝ)^(p-j)*(r.choose j:ℝ)*((r-j-1).choose (p-j):ℝ)*T j p) =
      (r.choose p:ℝ)*T p p+
      ∑ j ∈ Finset.range p,(-1:ℝ)^(p-j)*(r.choose j:ℝ)*((r-j-1).choose (p-j):ℝ)*T j p := by
  rw [Finset.sum_range_succ]
  simp
  ring

/-- Equation (9.2) with no division, expressed solely in terms of the
 triangular transform and its inverse plus symmetry. -/
theorem off_diagonal_raw (r p : ℕ) (hpr : p < r) (T Y : ℕ→ℕ→ℝ) (D : ℕ→ℝ)
    (hY : ∀ s q, Y s q=D q*(∑ j ∈ Finset.range (s+1),B s j*T j q))
    (hSym : ∀ s q, s ≤ r→q ≤ r→Y s q=Y q s)
    (hInv : D p*T r p=∑ q ∈ Finset.range (r+1), B r q*Y q p) :
    D p*(T r p-(r.choose p:ℝ)*T p p)=
      D p*(∑ j ∈ Finset.range p,(-1:ℝ)^(p-j)*(r.choose j:ℝ)*((r-j-1).choose (p-j):ℝ)*T j p)+
      ∑ q ∈ Finset.Icc (p+1) r,∑ j ∈ Finset.range (p+1),
        (-1:ℝ)^(q+j)*(r.choose q:ℝ)*(p.choose j:ℝ)*D q*T j q := by
  let f (q : ℕ) := B r q*Y q p
  have hsplit : (∑ q ∈ Finset.range (r+1),f q)=
      (∑ q ∈ Finset.range (p+1),f q)+∑ q ∈ Finset.Icc (p+1) r,f q := by
    have hI : Finset.Icc (p+1) r=Finset.Ico (p+1) (r+1) := by ext q; simp
    rw [hI,Finset.sum_Ico_eq_sub _ (by omega)]
    ring
  have hFirst : (∑ q ∈ Finset.range (p+1),f q)=
      D p*((r.choose p:ℝ)*T p p+
        ∑ j ∈ Finset.range p,(-1:ℝ)^(p-j)*(r.choose j:ℝ)*((r-j-1).choose (p-j):ℝ)*T j p) := by
    rw [← first_sum_diagonal r p hpr T,← first_sum r p hpr T,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    unfold f
    rw [hY]
    ring
  have hSecond : (∑ q ∈ Finset.Icc (p+1) r,f q)=
      ∑ q ∈ Finset.Icc (p+1) r,∑ j ∈ Finset.range (p+1),
        (-1:ℝ)^(q+j)*(r.choose q:ℝ)*(p.choose j:ℝ)*D q*T j q := by
    apply Finset.sum_congr rfl
    intro q hq
    unfold f
    rw [hSym q p (Finset.mem_Icc.mp hq).2 hpr.le,hY p q,←mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold B
    rw [pow_add]
    ring
  change D p*T r p=∑ q ∈ Finset.range (r+1),f q at hInv
  rw [hsplit,hFirst,hSecond] at hInv
  rw [mul_sub,hInv]
  ring

end AquilaOffDiagonal
end

/-! Development module AquilaOffDiagonalNormalized. -/
section
open BigOperators
namespace AquilaOffDiagonal
noncomputable section

private def A (r p j : ℕ) : ℝ :=
  (-1:ℝ)^(p-j)*(p.choose j:ℝ)*((r-p:ℕ):ℝ)/((r-j:ℕ):ℝ)

private def C (D : ℕ→ℝ) (r p q j : ℕ) : ℝ :=
  (-1:ℝ)^(q+j)*(r.choose q:ℝ)*(p.choose j:ℝ)*(D q/D p)/(r.choose p:ℝ)

lemma A_eq (r p j : ℕ) (hjp : j ≤ p) (hpr : p < r) :
    A r p j = (-1:ℝ)^(p-j)*(r.choose j:ℝ)*((r-j-1).choose (p-j):ℝ)/(r.choose p:ℝ) := by
  unfold A
  have he := AquilaPartialBinomial.choose_ratio_partial r p j hjp hpr
  calc
    _ = (-1:ℝ)^(p-j)*((p.choose j:ℝ)*((r-p:ℕ):ℝ)/((r-j:ℕ):ℝ)) := by ring
    _ = _ := by rw [←he]; ring

/-- Equation (9.2), with the two exact normalized coefficient groups. -/
theorem off_diagonal_normalized (r p : ℕ) (hpr : p < r) (T Y : ℕ→ℕ→ℝ) (D : ℕ→ℝ)
    (hD : D p ≠ 0)
    (hY : ∀ s q, Y s q=D q*(∑ j ∈ Finset.range (s+1),B s j*T j q))
    (hSym : ∀ s q, s ≤ r→q ≤ r→Y s q=Y q s)
    (hInv : D p*T r p=∑ q ∈ Finset.range (r+1), B r q*Y q p) :
    T r p/(r.choose p:ℝ)-T p p =
      (∑ j ∈ Finset.range p,A r p j*T j p)+
      ∑ q ∈ Finset.Icc (p+1) r,∑ j ∈ Finset.range (p+1),C D r p q j*T j q := by
  have hb : (r.choose p:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hpr.le).ne'
  have hd : D p*(r.choose p:ℝ) ≠ 0 := mul_ne_zero hD hb
  apply (mul_left_cancel₀ hd)
  have h1 : D p*(r.choose p:ℝ)*(T r p/(r.choose p:ℝ)-T p p) =
      D p*(T r p-(r.choose p:ℝ)*T p p) := by field_simp
  rw [h1,off_diagonal_raw r p hpr T Y D hY hSym hInv,mul_add]
  congr 1
  · simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [A_eq r p j (Nat.le_of_lt (Finset.mem_range.mp hj)) hpr]
    field_simp
  · simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro j _
    unfold C
    field_simp
end
end AquilaOffDiagonal
end

/-! Development module AquilaIntervalCollect. -/
section
open BigOperators
namespace AquilaIntervalCollect
noncomputable section
open AquilaOffDiagonal

/-- Exact expansion of each interval difference in the coefficient basis;
 the diagonal row, the first triangular sum, and the second triangular
 sum are the three groups in the paper's (9.6). -/
private def E (D : ℕ→ℝ) (t : ℕ→ℕ→ℕ→ℝ) (p r j i : ℕ) : ℝ :=
  (if j=r then t j i j - t j i p/(r.choose p:ℝ) else 0) +
  (if j < p then A r p j*t j i p else 0) +
  ∑ q ∈ Finset.Icc (p+1) r,if j ≤ p then C D r p q j*t j i q else 0

private def T (k : ℕ) (v : ℕ→ℕ→ℝ) (t : ℕ→ℕ→ℕ→ℝ) (j q : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1),v j i*t j i q

/-- Substitution of (9.2) into a single interval, then collection of
 every v_ji factor. -/
theorem interval_expand (k p r : ℕ) (hpr : p < r) (hr : r ≤ k)
    (v : ℕ→ℕ→ℝ) (t : ℕ→ℕ→ℕ→ℝ) (D : ℕ→ℝ)
    (hdiff : T k v t r p/(r.choose p:ℝ)-T k v t p p =
      (∑ j ∈ Finset.range p,A r p j*T k v t j p)+
      ∑ q ∈ Finset.Icc (p+1) r,∑ j ∈ Finset.range (p+1), C D r p q j*T k v t j q) :
    T k v t r r-T k v t p p =
      ∑ j ∈ Finset.range (k+1),∑ i ∈ Finset.range (k+1),E D t p r j i*v j i := by
  have hA : (∑ j ∈ Finset.range (k+1),∑ i ∈ Finset.range (k+1),
      (if j=r then t j i j - t j i p/(r.choose p:ℝ) else 0)*v j i) =
      T k v t r r - T k v t r p/(r.choose p:ℝ) := by
    rw [Finset.sum_eq_single r]
    · simp only [if_true]
      unfold T
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; ring
      · rw [div_eq_mul_inv,Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; ring
    · intro j _ hjr; simp [hjr]
    · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim
  have hB : (∑ j ∈ Finset.range (k+1),∑ i ∈ Finset.range (k+1),
      (if j < p then A r p j*t j i p else 0)*v j i) =
      ∑ j ∈ Finset.range p,A r p j*T k v t j p := by
    have he : (∑ j ∈ Finset.range (k+1),∑ i ∈ Finset.range (k+1),
      (if j < p then A r p j*t j i p else 0)*v j i) =
        ∑ j ∈ Finset.range (k+1),if j < p then A r p j*T k v t j p else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j < p
      · simp only [if_pos hj,T,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      · simp [hj]
    rw [he,←Finset.sum_filter]
    congr 1
    ext j
    simp
    omega
  have hC : (∑ j ∈ Finset.range (k+1),∑ i ∈ Finset.range (k+1),
      (∑ q ∈ Finset.Icc (p+1) r,if j ≤ p then C D r p q j*t j i q else 0)*v j i) =
      ∑ q ∈ Finset.Icc (p+1) r,∑ j ∈ Finset.range (p+1),C D r p q j*T k v t j q := by
    simp_rw [Finset.sum_mul]
    have he : (∑ j ∈ Finset.range (k+1),∑ i ∈ Finset.range (k+1),∑ q ∈ Finset.Icc (p+1) r,
        (if j ≤ p then C D r p q j*t j i q else 0)*v j i) =
        ∑ q ∈ Finset.Icc (p+1) r,∑ j ∈ Finset.range (k+1),∑ i ∈ Finset.range (k+1),
        (if j ≤ p then C D r p q j*t j i q else 0)*v j i := by
      calc
        _ = ∑ j ∈ Finset.range (k+1),∑ q ∈ Finset.Icc (p+1) r,∑ i ∈ Finset.range (k+1),
            (if j ≤ p then C D r p q j*t j i q else 0)*v j i := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
        _ = _ := Finset.sum_comm
    rw [he]
    apply Finset.sum_congr rfl
    intro q hq
    have hh : (∑ j ∈ Finset.range (k+1),∑ i ∈ Finset.range (k+1),
        (if j ≤ p then C D r p q j*t j i q else 0)*v j i) =
        ∑ j ∈ Finset.range (k+1),if j ≤ p then C D r p q j*T k v t j q else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ≤ p
      · simp only [if_pos hj,T,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      · simp [hj]
    rw [hh,←Finset.sum_filter]
    congr 1
    ext j
    simp
    omega
  simp only [E,add_mul,Finset.sum_add_distrib,hA,hB,hC]
  linarith only [hdiff]

/-- Collect all interval coefficients after the weighted telescoping identity.
This form of (9.5)-(9.6) deliberately retains the interval sums. -/
private def H (k : ℕ) (raw : ℕ→ℕ→ℝ) (D : ℕ→ℝ) (t : ℕ→ℕ→ℕ→ℝ) (j i : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (k+1),∑ r ∈ Finset.range (k+1),
    AquilaIntervalWeights.ω k raw p r*E D t p r j i

theorem collect (k : ℕ) (raw : ℕ→ℕ→ℝ) (D : ℕ→ℝ)
    (v : ℕ→ℕ→ℝ) (t : ℕ→ℕ→ℕ→ℝ)
    (hdiff : ∀ p r : ℕ, p < r → r ≤ k → T k v t r p/(r.choose p:ℝ)-T k v t p p =
      (∑ j ∈ Finset.range p,A r p j*T k v t j p)+
      ∑ q ∈ Finset.Icc (p+1) r,∑ j ∈ Finset.range (p+1),C D r p q j*T k v t j q) :
    T k v t k k-T k v t 0 0 =
      ∑ j ∈ Finset.range (k+1),∑ i ∈ Finset.range (k+1),H k raw D t j i*v j i := by
  rw [← AquilaIntervalWeights.weighted_telescoping k raw (fun r=>T k v t r r)]
  have he : (∑ p ∈ Finset.range (k+1),∑ r ∈ Finset.range (k+1),
      AquilaIntervalWeights.ω k raw p r*(T k v t r r-T k v t p p)) =
      ∑ p ∈ Finset.range (k+1),∑ r ∈ Finset.range (k+1),
      ∑ j ∈ Finset.range (k+1),∑ i ∈ Finset.range (k+1),
        AquilaIntervalWeights.ω k raw p r*E D t p r j i*v j i := by
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro r hr
    have hrk := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    by_cases hpr : p < r
    · rw [interval_expand k p r hpr hrk v t D (hdiff p r hpr hrk)]
      simp_rw [Finset.mul_sum,mul_assoc]
    · have hz : AquilaIntervalWeights.ω k raw p r=0 := by
        simp [AquilaIntervalWeights.ω,show r ≠ p+1 by omega,show ¬p+1 < r by omega]
      simp [hz]
  rw [he]
  unfold H
  simp_rw [Finset.sum_mul]
  calc
    _ = ∑ p ∈ Finset.range (k+1),∑ j ∈ Finset.range (k+1),
        ∑ r ∈ Finset.range (k+1),∑ i ∈ Finset.range (k+1),AquilaIntervalWeights.ω k raw p r*E D t p r j i*v j i := by
      apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_comm]
    _ = ∑ j ∈ Finset.range (k+1),∑ p ∈ Finset.range (k+1),
        ∑ r ∈ Finset.range (k+1),∑ i ∈ Finset.range (k+1),AquilaIntervalWeights.ω k raw p r*E D t p r j i*v j i := Finset.sum_comm
    _ = ∑ j ∈ Finset.range (k+1),∑ p ∈ Finset.range (k+1),
        ∑ i ∈ Finset.range (k+1),∑ r ∈ Finset.range (k+1),AquilaIntervalWeights.ω k raw p r*E D t p r j i*v j i := by
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_comm]

end
end AquilaIntervalCollect
end

/-! Development module AquilaConcreteWeights. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

private def D (k a q : ℕ) : ℝ := ((a+q).choose q:ℝ)/(k.choose q:ℝ)
private def t (a j i q : ℕ) : ℝ :=
  (i.choose q:ℝ)*((a-j+i+q).choose q:ℝ)/((a+q).choose q:ℝ)

private def W (s x : ℕ) : ℝ := ∏ u ∈ Finset.range s, ((x+u+1:ℕ):ℝ)
private def b (k s r : ℕ) : ℝ := 1/2*(1/((r-1:ℕ):ℝ)+(s:ℝ)*(2*(s:ℝ)-1)/((k-r+s:ℕ):ℝ))
private def zlong (k p r : ℕ) : ℝ :=
  if (r-p)%2=1 then 1 else b k ((r-p)/2) r-p
private def raw (k a p r : ℕ) : ℝ :=
  (r.choose p:ℝ)*W ((r-p)/2) (k-r)/((r:ℝ)*(a:ℝ)^((r-p)/2))*zlong k p r

lemma t_zero (a j i q : ℕ) (h : i < q) : t a j i q=0 := by simp [t,Nat.choose_eq_zero_of_lt h]
lemma t_diagonal (a j q : ℕ) (haj : j ≤ a) : t a j j q=(j.choose q:ℝ) := by
  have he : a-j+j=a := Nat.sub_add_cancel haj
  have hn : ((a+q).choose q:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : q ≤ a+q)).ne'
  unfold t
  rw [he]
  exact mul_div_cancel_right₀ _ hn

lemma t_at_zero (a j i : ℕ) : t a j i 0=1 := by simp [t]

lemma E_diag (k a p r j : ℕ) (hak : k ≤ a) (hpr : p < r) (hj : j ≤ k) :
    AquilaIntervalCollect.E (D k a) (t a) p r j j=0 := by
  have hja : j ≤ a := hj.trans hak
  unfold AquilaIntervalCollect.E
  have h1 : (if j=r then t a j j j-t a j j p/(r.choose p:ℝ) else 0)=0 := by
    split_ifs with h
    · subst j
      rw [t_diagonal a r r hja,t_diagonal a r p hja,Nat.choose_self,Nat.cast_one,
        div_self (by exact_mod_cast (Nat.choose_pos hpr.le).ne' : (r.choose p:ℝ) ≠ 0),sub_self]
    · rfl
  have h2 : (if j < p then AquilaOffDiagonal.A r p j*t a j j p else 0)=0 := by
    split_ifs with h
    · rw [t_zero a j j p h,mul_zero]
    · rfl
  rw [h1,h2,zero_add,zero_add]
  apply Finset.sum_eq_zero
  intro q hq
  split_ifs with h
  · have he : j < q := by have := (Finset.mem_Icc.mp hq).1; omega
    rw [t_zero _ _ _ _ he,mul_zero]
  · rfl

theorem H_diag (k a j : ℕ) (hak : k ≤ a) (hj : j ≤ k) :
    AquilaIntervalCollect.H k (raw k a) (D k a) (t a) j j=0 := by
  unfold AquilaIntervalCollect.H
  apply Finset.sum_eq_zero
  intro p _
  apply Finset.sum_eq_zero
  intro r _
  by_cases hp : p < r
  · rw [E_diag k a p r j hak hp hj,mul_zero]
  · have hz : AquilaIntervalWeights.ω k (raw k a) p r=0 := by
      simp [AquilaIntervalWeights.ω,show r ≠ p+1 by omega,show ¬p+1 < r by omega]
    rw [hz,zero_mul]

/-- Sign conditions from Lemma9.1 suffice directly; no numerical estimate is
 used here. This isolates the remaining analytic obligation. -/
theorem bound_of_sign (k a : ℕ) (hak : k ≤ a)
    (v : ℕ→ℕ→ℝ) (hv : ∀ j i,0 ≤ v j i)
    (hH : ∀ j i, j ≤ k→i ≤ k→j ≠ i→AquilaIntervalCollect.H k (raw k a) (D k a) (t a) j i ≤ 0)
    (he : AquilaIntervalCollect.T k v (t a) k k-AquilaIntervalCollect.T k v (t a) 0 0 =
      ∑ j ∈ Finset.range (k+1),∑ i ∈ Finset.range (k+1),
        AquilaIntervalCollect.H k (raw k a) (D k a) (t a) j i*v j i) :
    AquilaIntervalCollect.T k v (t a) k k ≤ AquilaIntervalCollect.T k v (t a) 0 0 := by
  apply sub_nonpos.mp
  rw [he]
  apply Finset.sum_nonpos
  intro j hj
  apply Finset.sum_nonpos
  intro i hi
  by_cases h : j=i
  · subst i
    rw [H_diag k a j hak (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),zero_mul]
  · exact mul_nonpos_of_nonpos_of_nonneg (hH j i (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) h) (hv j i)

end
end AquilaConcreteWeights
end

/-! Development module AquilaWeightsBounds. -/
section
open BigOperators
namespace AquilaConcreteWeights

lemma b_bounds (k s r : ℕ) (hs : 1 ≤ s) (hsr : 2*s ≤ r) (hr : r ≤ k) :
    1/(2*(k:ℝ)) ≤ b k s r ∧ b k s r ≤ k := by
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hr' : (0:ℝ) < ((r-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < r-1)
  have hden : (0:ℝ) < ((k-r+s:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < k-r+s)
  have hs' : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have h2s : (2:ℝ)*s ≤ k := by exact_mod_cast hsr.trans hr
  have hnum : 0 ≤ (s:ℝ)*(2*(s:ℝ)-1) := by
    have : (1:ℝ) ≤ s := by exact_mod_cast hs
    exact mul_nonneg hs'.le (by linarith)
  have hlow : 1/(k:ℝ) ≤ 1/((r-1:ℕ):ℝ) :=
    one_div_le_one_div_of_le hr' (by exact_mod_cast (by omega : r-1 ≤ k))
  have hfirst : 1/((r-1:ℕ):ℝ) ≤ 1 := by
    apply (div_le_iff₀ hr').2
    simpa only [one_mul] using (show (1:ℝ) ≤ ((r-1:ℕ):ℝ) by exact_mod_cast (by omega : 1 ≤ r-1))
  have hsecond : (s:ℝ)*(2*(s:ℝ)-1)/((k-r+s:ℕ):ℝ) ≤ 2*(s:ℝ)-1 := by
    apply (div_le_iff₀ hden).2
    have hd : (s:ℝ) ≤ ((k-r+s:ℕ):ℝ) := by exact_mod_cast (by omega : s ≤ k-r+s)
    have hn : 0 ≤ 2*(s:ℝ)-1 := by
      have : (1:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) hn]
  unfold b
  constructor
  · have hnon := div_nonneg hnum hden.le
    have he : 1/(2*(k:ℝ))=(1/2)*(1/(k:ℝ)) := by ring
    rw [he]
    linarith
  · linarith

lemma W_nonneg (s x : ℕ) : 0 ≤ W s x := by
  unfold W
  exact Finset.prod_nonneg fun _ _=>by positivity

lemma W_le (k s r : ℕ) (hsr:s ≤ r) (hr:r ≤ k) : W s (k-r) ≤ (k:ℝ)^s := by
  unfold W
  calc
    _ ≤ ∏ _u ∈ Finset.range s, (k:ℝ) := by
      apply Finset.prod_le_prod
      · intro u _; positivity
      · intro u hu
        exact_mod_cast (by have := Finset.mem_range.mp hu; omega : k-r+u+1 ≤ k)
    _ = _ := by simp

lemma zlong_abs (k p r : ℕ) (hpr : p+2 ≤ r) (hr : r ≤ k) :
    |zlong k p r| ≤ k := by
  unfold zlong
  split_ifs with h
  · rw [abs_one]
    exact_mod_cast (by omega : 1 ≤ k)
  · have hs : 1 ≤ (r-p)/2 := by omega
    have hsr : 2*((r-p)/2) ≤ r := by omega
    have hb := b_bounds k ((r-p)/2) r hs hsr hr
    have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hbn : 0 ≤ b k ((r-p)/2) r := (by positivity : 0 ≤ 1/(2*(k:ℝ))).trans hb.1
    have hp : (p:ℝ) ≤ k := by exact_mod_cast (by omega : p ≤ k)
    have hpn : (0:ℝ) ≤ p := by positivity
    apply abs_le.mpr
    constructor <;> linarith [hb.2]
end AquilaConcreteWeights
end

/-! Development module AquilaLongWeightBound. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

lemma choose_div_r_bound (k p r : ℕ) (hpr : p < r) (hr : r ≤ k) :
    (r.choose p:ℝ)/(r:ℝ) ≤ (k:ℝ)^(r-p-1) := by
  let d:=r-p
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hrp : (r:ℝ) > 0 := by exact_mod_cast (by omega : 0 < r)
  have hdp : (d:ℝ) > 0 := by exact_mod_cast (by omega : 0 < d)
  have hc : r.choose p=r.choose d := by
    dsimp [d]
    exact (Nat.choose_symm hpr.le).symm
  have he := Nat.add_one_mul_choose_eq (r-1) (d-1)
  rw [show r-1+1=r by omega,show d-1+1=d by omega] at he
  have he' : (r:ℝ)*((r-1).choose (d-1):ℝ)=(r.choose d:ℝ)*(d:ℝ) := by exact_mod_cast he
  have hratio : (r.choose p:ℝ)/(r:ℝ)=((r-1).choose (d-1):ℝ)/(d:ℝ) := by
    rw [hc]
    apply (div_eq_div_iff hrp.ne' hdp.ne').2
    linarith only [he']
  rw [hratio]
  have hchoose : ((r-1).choose (d-1):ℝ) ≤ (k:ℝ)^(d-1) := by
    exact_mod_cast (Nat.choose_le_pow (r-1) (d-1)).trans (Nat.pow_le_pow_left (by omega : r-1 ≤ k) _)
  have hnon : 0 ≤ (k:ℝ)^(d-1) := by positivity
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  apply (div_le_iff₀ hdp).2
  calc
    _ ≤ (k:ℝ)^(d-1) := hchoose
    _ ≤ (k:ℝ)^(d-1)*(d:ℝ) := by nlinarith [mul_nonneg hnon (sub_nonneg.mpr hd')]

/-- The long-interval bound |ωpr| ≤ (k³/a)^floor((r-p)/2), exactly
the geometric estimate in the first paragraph of Lemma9.1. -/
theorem raw_abs_le (k a p r : ℕ) (ha : 0 < a) (hpr : p+2 ≤ r) (hr : r ≤ k) :
    |raw k a p r| ≤ ((k:ℝ)^3/(a:ℝ))^((r-p)/2) := by
  let s:=(r-p)/2
  have hs : s ≤ r := by dsimp [s]; omega
  have hap : (0:ℝ) < a := by exact_mod_cast ha
  have hrp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hkn : (0:ℝ) ≤ k := by positivity
  have hW := W_le k s r hs hr
  have hWn := W_nonneg s (k-r)
  have hC := choose_div_r_bound k p r (by omega) hr
  have hCn : 0 ≤ (r.choose p:ℝ)/(r:ℝ) := by positivity
  have he : raw k a p r =
      ((r.choose p:ℝ)/(r:ℝ))*(W s (k-r)/(a:ℝ)^s)*zlong k p r := by
    unfold raw
    dsimp [s]
    ring
  rw [he,abs_mul,abs_mul,abs_of_nonneg hCn,abs_of_nonneg (div_nonneg hWn (by positivity))]
  have hprod : (r.choose p:ℝ)/(r:ℝ)*(W s (k-r)/(a:ℝ)^s) ≤ 
      (k:ℝ)^(r-p-1)*((k:ℝ)^s/(a:ℝ)^s) := by
    exact mul_le_mul hC (div_le_div_of_nonneg_right hW (by positivity)) (by positivity) (by positivity)
  have hprodnon : 0 ≤ (k:ℝ)^(r-p-1)*((k:ℝ)^s/(a:ℝ)^s) := by positivity
  by_cases hodd : (r-p)%2=1
  · have hz : zlong k p r=1 := by simp [zlong,hodd]
    rw [hz,abs_one,mul_one]
    refine hprod.trans_eq ?_
    rw [div_pow,←pow_mul]
    rw [←mul_div_assoc,←pow_add,show r-p-1+s=3*s by dsimp [s]; omega]
  · have hz := zlong_abs k p r hpr hr
    refine (mul_le_mul hprod hz (abs_nonneg _) hprodnon).trans_eq ?_
    rw [div_pow,←pow_mul]
    have hex : r-p-1+s+1=3*s := by dsimp [s]; omega
    calc
      _ = (k:ℝ)^(r-p-1+s+1)/(a:ℝ)^s := by
        rw [pow_add _ _ 1,pow_one,pow_add]
        ring
      _ = _ := by rw [hex]
end
end AquilaConcreteWeights
end

/-! Development module AquilaAdjacentBound. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

private def δ (k a : ℕ) : ℝ := (k:ℝ)^3/(a:ℝ)

lemma delta_nonneg (k a : ℕ) : 0 ≤ δ k a := by unfold δ; positivity

lemma delta_le (k a : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) :
    δ k a ≤ 1/(4096*(k:ℝ)^2) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have ha' : (0:ℝ) < a := by
    have h : 0 < 4096*k^5 := by positivity
    exact_mod_cast h.trans_le ha
  have he : (4096:ℝ)*(k:ℝ)^5 ≤ a := by exact_mod_cast ha
  unfold δ
  apply (div_le_div_iff₀ ha' (by positivity)).2
  calc
    _ = (4096:ℝ)*(k:ℝ)^5 := by ring
    _ ≤ _ := by simpa using he

lemma delta_le_one (k a : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) : δ k a ≤ 1 := by
  apply (delta_le k a hk ha).trans
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (4096:ℝ)*(k:ℝ)^2 := by positivity
  apply (div_le_iff₀ hp).2
  nlinarith

/-- A deliberately conservative adjacent-weight estimate sufficient for the
below-diagonal leading term. A sharper gap-count estimate is useful above
the diagonal. -/
lemma longSum_crude (k a p : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) :
    |AquilaIntervalWeights.longSum k (raw k a) p| ≤ ((k+1:ℕ):ℝ)^2 * δ k a := by
  have ha0 : 0 < a := by
    have h : 0 < 4096*k^5 := by positivity
    exact h.trans_le ha
  have hd0 := delta_nonneg k a
  have hd1 := delta_le_one k a hk ha
  unfold AquilaIntervalWeights.longSum
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), |∑ j ∈ Finset.range (k+1),
         if i ≤ p ∧ p < j ∧ i+1 < j then raw k a i j else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (k+1),∑ j ∈ Finset.range (k+1),δ k a := by
      apply Finset.sum_le_sum
      intro i hi
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro j hj
      split_ifs with hc
      · have hpr : i+2 ≤ j := by omega
        have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hs : 1 ≤ (j-i)/2 := by omega
        have hbound := raw_abs_le k a i j ha0 hpr hjk
        change |raw k a i j| ≤ δ k a ^ ((j-i)/2) at hbound
        refine hbound.trans ?_
        rw [show (j-i)/2=1+((j-i)/2-1) by omega,pow_add,pow_one]
        calc
          _ ≤ δ k a*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hd0 hd1) hd0
          _ = _ := mul_one _
      · simpa using hd0
    _ = _ := by simp [pow_two]; ring

lemma adjacent_positive (k a p : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) :
    (1:ℝ)/2 ≤ AquilaIntervalWeights.ω k (raw k a) p (p+1) := by
  have h := longSum_crude k a p hk ha
  have hδ := delta_le k a hk ha
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (4096:ℝ)*(k:ℝ)^2 := by positivity
  have hbd : ((k+1:ℕ):ℝ)^2 * δ k a ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left hδ (by positivity)).trans ?_
    rw [← mul_div_assoc,mul_one,Nat.cast_add,Nat.cast_one]
    apply (div_le_iff₀ hp).2
    nlinarith [sq_nonneg ((k:ℝ)-2)]
  unfold AquilaIntervalWeights.ω
  rw [if_pos rfl]
  have ht := (abs_le.mp (h.trans hbd)).2
  linarith
end
end AquilaConcreteWeights
end

/-! Development module AquilaWeightMass. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

lemma omega_adj_abs (k a p : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) :
    |AquilaIntervalWeights.ω k (raw k a) p (p+1)| ≤ 1+((k+1:ℕ):ℝ)^2*δ k a := by
  unfold AquilaIntervalWeights.ω
  rw [if_pos rfl]
  have h := abs_sub (1:ℝ) (AquilaIntervalWeights.longSum k (raw k a) p)
  have hh := longSum_crude k a p hk ha
  rw [abs_one] at h
  exact h.trans (add_le_add le_rfl hh)

lemma omega_pointwise (k a p r : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) (hr : r ≤ k) :
    |AquilaIntervalWeights.ω k (raw k a) p r| ≤ 
      (if r=p+1 then 1+((k+1:ℕ):ℝ)^2*δ k a else 0)+δ k a := by
  by_cases h : r=p+1
  · subst r
    rw [if_pos rfl]
    exact (omega_adj_abs k a p hk ha).trans (le_add_of_nonneg_right (delta_nonneg _ _))
  · rw [if_neg h,zero_add]
    unfold AquilaIntervalWeights.ω
    rw [if_neg h]
    by_cases hl : p+1 < r
    · rw [if_pos hl]
      have ha0 : 0 < a := by
        have h' : 0 < 4096*k^5 := by positivity
        exact h'.trans_le ha
      have hb := raw_abs_le k a p r ha0 (by omega) hr
      change |raw k a p r| ≤ δ k a^((r-p)/2) at hb
      refine hb.trans ?_
      rw [show (r-p)/2=1+((r-p)/2-1) by omega,pow_add,pow_one]
      exact mul_le_of_le_one_right (delta_nonneg _ _) (pow_le_one₀ (delta_nonneg _ _) (delta_le_one k a hk ha))
    · rw [if_neg hl,abs_zero]
      exact delta_nonneg _ _

lemma mass_bound (k a : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) :
    1+((k+1:ℕ):ℝ)^2*δ k a+((k+1:ℕ):ℝ)*δ k a ≤ 2 := by
  have h := delta_le k a hk ha
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (4096:ℝ)*(k:ℝ)^2 := by positivity
  have hh := (le_div_iff₀ hp).mp h
  have hδ := delta_nonneg k a
  push_cast
  have h1 : ((k:ℝ)+1)^2+((k:ℝ)+1) ≤ (4096:ℝ)*(k:ℝ)^2 := by nlinarith
  nlinarith [mul_nonneg hδ (sub_nonneg.mpr h1)]

theorem outgoing_mass (k a p : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) :
    (∑ r ∈ Finset.range (k+1),|AquilaIntervalWeights.ω k (raw k a) p r|) ≤ 2 := by
  calc
    _ ≤ ∑ r ∈ Finset.range (k+1),
       ((if r=p+1 then 1+((k+1:ℕ):ℝ)^2*δ k a else 0)+δ k a) :=
      Finset.sum_le_sum (fun r hr=>omega_pointwise k a p r hk ha (Nat.le_of_lt_succ (Finset.mem_range.mp hr)))
    _ ≤ 1+((k+1:ℕ):ℝ)^2*δ k a+((k+1:ℕ):ℝ)*δ k a := by
      rw [Finset.sum_add_distrib]
      by_cases h : p+1∈Finset.range (k+1)
      · rw [Finset.sum_eq_single_of_mem (p+1) h (by intro b _ hb; simp [hb])]
        simp [nsmul_eq_mul]
      · have hz : (∑ r ∈ Finset.range (k+1),if r=p+1 then 1+((k+1:ℕ):ℝ)^2*δ k a else 0)=0 := by
          apply Finset.sum_eq_zero
          intro r hr
          have he : r ≠ p+1 := by intro he; subst r; contradiction
          simp [he]
        rw [hz]
        simp only [zero_add,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        have hpos : 0 ≤ ((k+1:ℕ):ℝ)^2*δ k a := mul_nonneg (by positivity) (delta_nonneg k a)
        linarith only [hpos]
    _ ≤ _ := mass_bound k a hk ha

theorem incoming_mass (k a r : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) (hr : r ≤ k) :
    (∑ p ∈ Finset.range (k+1),|AquilaIntervalWeights.ω k (raw k a) p r|) ≤ 2 := by
  calc
    _ ≤ ∑ p ∈ Finset.range (k+1),
       ((if r=p+1 then 1+((k+1:ℕ):ℝ)^2*δ k a else 0)+δ k a) :=
      Finset.sum_le_sum (fun p _=>omega_pointwise k a p r hk ha hr)
    _ ≤ 1+((k+1:ℕ):ℝ)^2*δ k a+((k+1:ℕ):ℝ)*δ k a := by
      rw [Finset.sum_add_distrib]
      by_cases hh : r=0
      · subst r
        simp [nsmul_eq_mul]
        have hpos : 0 ≤ ((k:ℝ)+1)^2*δ k a := mul_nonneg (sq_nonneg _) (delta_nonneg k a)
        linarith only [hpos]
      · have hm : r-1∈Finset.range (k+1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single_of_mem (r-1) hm (by intro b hb hne; rw [if_neg (by omega)])]
        rw [if_pos (by omega : r=r-1+1)]
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        exact le_rfl
    _ ≤ _ := mass_bound k a hk ha
end
end AquilaConcreteWeights
end

/-! Development module AquilaBelowDiagonal. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

lemma E_below (k a p r j i : ℕ) (hij : i < j) (hpr : p < r) :
    AquilaIntervalCollect.E (D k a) (t a) p r j i=
      if j=r then -t a j i p/(r.choose p:ℝ) else 0 := by
  unfold AquilaIntervalCollect.E
  have h1 : (if j=r then t a j i j-t a j i p/(r.choose p:ℝ) else 0)=
      if j=r then -t a j i p/(r.choose p:ℝ) else 0 := by
    simp [t_zero a j i j hij,neg_div]
  have h2 : (if j < p then AquilaOffDiagonal.A r p j*t a j i p else 0)=0 := by
    split_ifs with h
    · rw [t_zero a j i p (by omega),mul_zero]
    · rfl
  rw [h1,h2,add_zero]
  have h3 : (∑ q ∈ Finset.Icc (p+1) r,
      if j ≤ p then AquilaOffDiagonal.C (D k a) r p q j*t a j i q else 0)=0 := by
    apply Finset.sum_eq_zero
    intro q hq
    split_ifs with h
    · rw [t_zero a j i q (by have := (Finset.mem_Icc.mp hq).1; omega),mul_zero]
    · rfl
  rw [h3,add_zero]

/-- Below-diagonal coefficient is a single sum over the right endpoint j,
as used in the first case of Lemma9.1. -/
theorem H_below (k a j i : ℕ) (hij : i < j) (hj : j ≤ k) :
    AquilaIntervalCollect.H k (raw k a) (D k a) (t a) j i =
      -(∑ p ∈ Finset.range (i+1),AquilaIntervalWeights.ω k (raw k a) p j/
         (j.choose p:ℝ)*t a j i p) := by
  unfold AquilaIntervalCollect.H
  have he : (∑ p ∈ Finset.range (k+1),∑ r ∈ Finset.range (k+1),
        AquilaIntervalWeights.ω k (raw k a) p r*AquilaIntervalCollect.E (D k a) (t a) p r j i)=
      ∑ p ∈ Finset.range (k+1),∑ r ∈ Finset.range (k+1),
        if j=r then -(AquilaIntervalWeights.ω k (raw k a) p r/(r.choose p:ℝ)*t a j i p) else 0 := by
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro r hr
    by_cases h : p < r
    · rw [E_below k a p r j i hij h]
      split_ifs <;> ring
    · have hz : AquilaIntervalWeights.ω k (raw k a) p r=0 := by
        simp [AquilaIntervalWeights.ω,show r ≠ p+1 by omega,show ¬p+1 < r by omega]
      rw [hz]
      split_ifs <;> simp
  rw [he]
  have hs (p : ℕ) : (∑ r ∈ Finset.range (k+1),if j=r then
      -(AquilaIntervalWeights.ω k (raw k a) p r/(r.choose p:ℝ)*t a j i p) else 0)=
      -(AquilaIntervalWeights.ω k (raw k a) p j/(j.choose p:ℝ)*t a j i p) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hne; simp [hne.symm]
    · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim
  simp_rw [hs,Finset.sum_neg_distrib]
  congr 1
  symm
  apply AquilaOffDiagonal.extend_triangular i k (by omega)
  intro p h
  rw [t_zero a j i p h,mul_zero]

/-- For a nonadjacent interval, the normalization by binom(r,p) is exactly
the selected Fpr, without a numerical approximation. -/
lemma F_long (k a p r : ℕ) (hpr : p+2 ≤ r) :
    AquilaIntervalWeights.ω k (raw k a) p r/(r.choose p:ℝ)=
      W ((r-p)/2) (k-r)/((r:ℝ)*(a:ℝ)^((r-p)/2))*zlong k p r := by
  have hn : (r.choose p:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : p ≤ r)).ne'
  unfold AquilaIntervalWeights.ω raw
  rw [if_neg (by omega : r ≠ p+1),if_pos (by omega : p+1 < r)]
  field_simp
end
end AquilaConcreteWeights
end

/-! Development module AquilaRatioProduct. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

private def R (n a q : ℕ) : ℝ := ((n+q).choose q:ℝ)/((a+q).choose q:ℝ)

lemma R_zero (n a : ℕ) : R n a 0=1 := by simp [R]

lemma choose_rising_succ (n q : ℕ) :
    ((n+q+1).choose (q+1):ℝ)=((n+q+1:ℕ):ℝ)*((n+q).choose q:ℝ)/(q+1:ℕ) := by
  have hn : ((q+1:ℕ):ℝ) ≠ 0 := by positivity
  apply (eq_div_iff hn).2
  exact_mod_cast (Nat.add_one_mul_choose_eq (n+q) q).symm

lemma R_succ (n a q : ℕ) :
    R n a (q+1)=R n a q*((n+q+1:ℕ):ℝ)/((a+q+1:ℕ):ℝ) := by
  unfold R
  change ((n+q+1).choose (q+1):ℝ)/((a+q+1).choose (q+1):ℝ)=_
  rw [choose_rising_succ,choose_rising_succ]
  have ha : ((a+q).choose q:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_add_left q a)).ne'
  have hq : ((q+1:ℕ):ℝ) ≠ 0 := by positivity
  have haq : ((a+q+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp

theorem R_product (n a q : ℕ) :
    R n a q=∏ v ∈ Finset.range q, ((n+v+1:ℕ):ℝ)/((a+v+1:ℕ):ℝ) := by
  induction q with
  | zero => simp [R]
  | succ q ih => rw [R_succ,ih,Finset.prod_range_succ]; ring

lemma R_pos (n a q : ℕ) : 0 < R n a q := by
  unfold R
  exact div_pos (by exact_mod_cast Nat.choose_pos (Nat.le_add_left q n)) (by exact_mod_cast Nat.choose_pos (Nat.le_add_left q a))

lemma R_le_one (n a q : ℕ) (hna : n ≤ a) : R n a q ≤ 1 := by
  rw [R_product]
  calc
    _ ≤ ∏ _v ∈ Finset.range q, (1:ℝ) := by
      apply Finset.prod_le_prod
      · intro v _; positivity
      · intro v _
        apply (div_le_iff₀ (by positivity : 0 < ((a+v+1:ℕ):ℝ))).2
        simpa using (show ((n+v+1:ℕ):ℝ) ≤ ((a+v+1:ℕ):ℝ) by exact_mod_cast (by omega : n+v+1 ≤ a+v+1))
    _ = _ := by simp

/-- Elementary Bernoulli bound on the below-diagonal correction product
(no exponential estimates are needed for this direction). -/
lemma R_lower (n a q : ℕ) (ha : 0 < a) (hna : n ≤ a) :
    1-(q:ℝ)*((a-n:ℕ):ℝ)/(a:ℝ) ≤ R n a q := by
  have hap : (0:ℝ) < a := by exact_mod_cast ha
  let e : ℝ := ((a-n:ℕ):ℝ)/(a:ℝ)
  have he : 0 ≤ e := by positivity
  have he1 : e ≤ 1 := by
    apply (div_le_iff₀ hap).2
    simp
  rw [mul_div_assoc]
  change 1-(q:ℝ)*e ≤ R n a q
  induction q with
  | zero => simp [R]
  | succ q ih =>
    have hfactor : 1-e ≤ ((n+q+1:ℕ):ℝ)/((a+q+1:ℕ):ℝ) := by
      have hden : (0:ℝ) < ((a+q+1:ℕ):ℝ) := by positivity
      have hdiff : ((a+q+1:ℕ):ℝ)-((n+q+1:ℕ):ℝ)=((a-n:ℕ):ℝ) := by push_cast [Nat.cast_sub hna]; ring
      have he' : ((a-n:ℕ):ℝ)/((a+q+1:ℕ):ℝ) ≤ e := by
        apply div_le_div_of_nonneg_left (by positivity) hap
        exact_mod_cast (by omega : a ≤ a+q+1)
      rw [← hdiff,sub_div,div_self hden.ne'] at he'
      linarith
    have hh : R n a q*(1-e) ≤ R n a q*(((n+q+1:ℕ):ℝ)/((a+q+1:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left hfactor (R_pos n a q).le
    have hi : (1-(q:ℝ)*e)*(1-e) ≤ R n a q*(1-e) :=
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr he1)
    rw [R_succ,Nat.cast_succ,mul_div_assoc]
    have hex : (1:ℝ)-(↑q+1)*e ≤ (1-(q:ℝ)*e)*(1-e) := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ (q:ℝ)) (sq_nonneg e)]
    exact hex.trans (hi.trans hh)

lemma t_eq_R (a j i q : ℕ) : t a j i q=(i.choose q:ℝ)*R (a-j+i) a q := by
  unfold t R
  ring
end
end AquilaConcreteWeights
end

/-! Development module AquilaBelowTerms. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

lemma W_succ (s x : ℕ) : W (s+1) x=W s x*((x+s+1:ℕ):ℝ) := by
  unfold W
  rw [Finset.prod_range_succ]

lemma W_pos (s x : ℕ) : 0 < W s x := by
  unfold W
  exact Finset.prod_pos fun _ _=>by positivity

lemma W_extend (k s h r : ℕ) (hsr : s+h ≤ r) (hr : r ≤ k) :
    W (s+h) (k-r) ≤ W s (k-r)*(k:ℝ)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hprev : s+h ≤ r := by omega
    rw [show s+(h+1)=s+h+1 by omega,W_succ,pow_succ,←mul_assoc]
    apply mul_le_mul (ih hprev)
    · exact_mod_cast (by omega : k-r+(s+h)+1 ≤ k)
    · positivity
    · exact mul_nonneg (W_pos _ _).le (by positivity)

lemma t_below_nonneg (a j i q : ℕ) : 0 ≤ t a j i q := by rw [t_eq_R]; exact mul_nonneg (by positivity) (R_pos _ _ _).le

lemma t_below_le_choose (a j i q : ℕ) (hij : i < j) (hja : j ≤ a) :
    t a j i q ≤ (i.choose q:ℝ) := by
  rw [t_eq_R]
  exact mul_le_of_le_one_right (by positivity) (R_le_one _ _ _ (by omega))

lemma t_last_lower (k a j i : ℕ) (hij : i < j) (hj : j ≤ k) (hka : k ≤ a)
    (ha : 0 < a) : 1-(k:ℝ)^2/(a:ℝ) ≤ t a j i i := by
  rw [t_eq_R,Nat.choose_self,Nat.cast_one,one_mul]
  have h := R_lower (a-j+i) a i ha (by omega)
  refine le_trans ?_ h
  have hi : (i:ℝ) ≤ k := by exact_mod_cast (by omega : i ≤ k)
  have hdiff : ((a-(a-j+i):ℕ):ℝ) ≤ k := by exact_mod_cast (by omega : a-(a-j+i) ≤ k)
  have hh : (i:ℝ)*((a-(a-j+i):ℕ):ℝ) ≤ (k:ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul hi hdiff (by positivity) (by positivity)
  have hf := div_le_div_of_nonneg_right hh (by positivity : (0:ℝ) ≤ a)
  linarith

/-- The two leading terms at an even gap cancel the negative -i contribution
exactly or better: the coefficient for p=i-1 is at least i times p=i. -/
lemma t_previous_lower (a j i : ℕ) (hi : 0 < i) (hij : i < j) (hja : j ≤ a) :
    (i:ℝ)*t a j i i ≤ t a j i (i-1) := by
  rw [t_eq_R,t_eq_R,Nat.choose_self,Nat.cast_one,one_mul]
  have hc : i.choose (i-1)=i := by
    exact (Nat.choose_symm (by omega : 1 ≤ i)).trans (Nat.choose_one_right i)
  rw [hc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := R_succ (a-j+i) a (i-1)
  rw [show i-1+1=i by omega] at he
  rw [he,mul_div_assoc]
  apply mul_le_of_le_one_right (R_pos _ _ _).le
  apply (div_le_iff₀ (by positivity : 0 < ((a+(i-1)+1:ℕ):ℝ))).2
  simpa using (show ((a-j+i+(i-1)+1:ℕ):ℝ) ≤ ((a+(i-1)+1:ℕ):ℝ) by exact_mod_cast (by omega : a-j+i+(i-1)+1 ≤ a+(i-1)+1))
end
end AquilaConcreteWeights
end

/-! Development module AquilaRatioUpper. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

lemma pow_one_add_bound (ε : ℝ) (hε : 0 ≤ ε) (q : ℕ) (hq : (q:ℝ)*ε < 1) :
    (1+ε)^q ≤ 1/(1-(q:ℝ)*ε) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hq' : (q:ℝ)*ε < 1 := by push_cast at hq; linarith
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right (ih hq') (by linarith)).trans ?_
    have hd : 0 < 1-(q:ℝ)*ε := by linarith
    have hd' : 0 < 1-((q+1:ℕ):ℝ)*ε := by linarith
    rw [←mul_div_right_comm,one_mul]
    apply (div_le_div_iff₀ hd hd').2
    push_cast
    nlinarith [mul_nonneg (by positivity : 0 ≤ (q:ℝ)) (sq_nonneg ε)]

lemma R_upper (n a q : ℕ) (ha : 0 < a) (hna : a ≤ n)
    (hq : (q:ℝ)*((n-a:ℕ):ℝ)/(a:ℝ) < 1) :
    R n a q ≤ 1/(1-(q:ℝ)*((n-a:ℕ):ℝ)/(a:ℝ)) := by
  let ε : ℝ := ((n-a:ℕ):ℝ)/(a:ℝ)
  have hε : 0 ≤ ε := by positivity
  have hap : (0:ℝ) < a := by exact_mod_cast ha
  have hq' : (q:ℝ)*ε < 1 := by unfold ε; rw [←mul_div_assoc]; exact hq
  rw [R_product]
  have hp : (∏ v ∈ Finset.range q, ((n+v+1:ℕ):ℝ)/((a+v+1:ℕ):ℝ)) ≤ (1+ε)^q := by
    calc
      _ ≤ ∏ _v ∈ Finset.range q, (1+ε) := by
        apply Finset.prod_le_prod
        · intro v _; positivity
        · intro v _
          have hd : 0 < ((a+v+1:ℕ):ℝ) := by positivity
          have he : ((n+v+1:ℕ):ℝ)=((a+v+1:ℕ):ℝ)+((n-a:ℕ):ℝ) := by push_cast [Nat.cast_sub hna]; ring
          rw [he,add_div,div_self hd.ne']
          unfold ε
          have hn : (0:ℝ) ≤ ((n-a:ℕ):ℝ) := by positivity
          have hv : (a:ℝ) ≤ ((a+v+1:ℕ):ℝ) := by exact_mod_cast (by omega : a ≤ a+v+1)
          exact add_le_add le_rfl (div_le_div_of_nonneg_left hn hap hv)
      _ = _ := by simp
  refine hp.trans (by simpa only [ε,←mul_div_assoc] using pow_one_add_bound ε hε q hq')

lemma R_near_one_upper (k a n q : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a)
    (h1 : a ≤ n) (h2 : n-a ≤ k) (hq : q ≤ k) :
    R n a q ≤ 1+2*(k:ℝ)^2/(a:ℝ) := by
  have ha0 : 0 < a := by
    have h : 0 < 4096*k^5 := by positivity
    exact h.trans_le ha
  have hap : (0:ℝ) < a := by exact_mod_cast ha0
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have he : (4096:ℝ)*(k:ℝ)^5 ≤ a := by exact_mod_cast ha
  have hpow : (k:ℝ)^2 ≤ (k:ℝ)^5 := pow_le_pow_right₀ (by linarith) (by omega)
  have hs : (k:ℝ)^2/(a:ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ hap).2
    linarith
  have hprod : (q:ℝ)*((n-a:ℕ):ℝ) ≤ (k:ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul (by exact_mod_cast hq) (by exact_mod_cast h2) (by positivity) (by positivity)
  have hdiv := div_le_div_of_nonneg_right hprod hap.le
  have hsmall : (q:ℝ)*((n-a:ℕ):ℝ)/(a:ℝ) < 1 := by linarith
  have hr:=R_upper n a q ha0 h1 hsmall
  refine hr.trans ?_
  let z : ℝ := (q:ℝ)*((n-a:ℕ):ℝ)/(a:ℝ)
  have hz : 0 ≤ z := by positivity
  have hz' : z ≤ 1/2 := hdiv.trans hs
  change 1/(1-z) ≤ 1+2*(k:ℝ)^2/(a:ℝ)
  have hh : 1/(1-z) ≤ 1+2*z := by
    apply (div_le_iff₀ (by linarith : 0 < 1-z)).2
    nlinarith [mul_nonneg hz (by linarith : 0 ≤ 1-2*z)]
  refine hh.trans ?_
  calc
    _ ≤ 1+2*((k:ℝ)^2/(a:ℝ)) := by unfold z; linarith only [hdiv]
    _ = _ := by ring
end
end AquilaConcreteWeights
end

/-! Development module AquilaUpperFirst. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

lemma t_upper_le_two (k a j i q : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) (hji : j < i) (hi : i ≤ k) (hq : q ≤ i) :
    t a j i q ≤ 2*(i.choose q:ℝ) := by
  have hka : k ≤ a := by
    have hh : k ≤ k^5 := by calc
      k = k^1 := by simp
      _ ≤ k^5 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [t_eq_R]
  have hR:=R_near_one_upper k a (a-j+i) q hk ha (by omega) (by omega) (hq.trans hi)
  have hap : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hpow : (k:ℝ)^2 ≤ (k:ℝ)^5 := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ k)) (by omega)
  have hA : (4096:ℝ)*(k:ℝ)^5 ≤ a := by exact_mod_cast ha
  have hbound : 2*(k:ℝ)^2/(a:ℝ) ≤ 1 := by
    apply (div_le_iff₀ hap).2
    linarith
  have h2 : R (a-j+i) a q ≤ 2 := by linarith
  calc
    _ ≤ (i.choose q:ℝ)*2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := mul_comm _ _

lemma choose_quot_le (i j p : ℕ) (hpj : p ≤ j) (hji : j ≤ i) :
    (i.choose p:ℝ)/(j.choose p:ℝ) ≤ (i.choose j:ℝ) := by
  have hpos : 0 < (j.choose p:ℝ) := by exact_mod_cast Nat.choose_pos hpj
  apply (div_le_iff₀ hpos).2
  have he : (i.choose j:ℝ)*(j.choose p:ℝ)=(i.choose p:ℝ)*((i-p).choose (j-p):ℝ) := by
    exact_mod_cast Nat.choose_mul (n:=i) hpj
  rw [he]
  have hC : (1:ℝ) ≤ ((i-p).choose (j-p):ℝ) := by exact_mod_cast (Nat.choose_pos (by omega : j-p ≤ i-p))
  exact le_mul_of_one_le_right (by positivity) hC

/-- First line of (9.6), before its normalization by L₊. -/
private def upperFirst (k a j i : ℕ) : ℝ :=
  ∑ p ∈ Finset.range j, AquilaIntervalWeights.ω k (raw k a) p j *
    (t a j i j-t a j i p/(j.choose p:ℝ))

theorem upper_first_abs (k a j i : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) (hji : j < i) (hi : i ≤ k) :
    |upperFirst k a j i| ≤ 8*(i.choose j:ℝ) := by
  unfold upperFirst
  have hjk : j ≤ k := by omega
  have ht:=t_upper_le_two k a j i j hk ha hji hi hji.le
  have htn : 0 ≤ t a j i j:=t_below_nonneg _ _ _ _
  have hterm (p : ℕ) (hp : p < j) : |t a j i j-t a j i p/(j.choose p:ℝ)| ≤ 4*(i.choose j:ℝ) := by
    have hpj := hp.le
    have hc : 0 < (j.choose p:ℝ) := by exact_mod_cast Nat.choose_pos hpj
    have hupper := t_upper_le_two k a j i p hk ha hji hi (by omega)
    have hp2 : t a j i p/(j.choose p:ℝ) ≤ 2*(i.choose j:ℝ) := by
      calc
        _ ≤ (2*(i.choose p:ℝ))/(j.choose p:ℝ) := div_le_div_of_nonneg_right hupper hc.le
        _ = 2*((i.choose p:ℝ)/(j.choose p:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (choose_quot_le i j p hpj hji.le) (by norm_num)
    have hn:=div_nonneg (t_below_nonneg a j i p) hc.le
    apply abs_le.mpr
    constructor <;> linarith
  have hmass : (∑ p ∈ Finset.range j,|AquilaIntervalWeights.ω k (raw k a) p j|) ≤ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t:=Finset.range (k+1)) ?_ (by intros; exact abs_nonneg _)).trans (incoming_mass k a j hk ha hjk)
    intro p hp
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega)
  calc
    _ ≤ ∑ p ∈ Finset.range j,|AquilaIntervalWeights.ω k (raw k a) p j*(t a j i j-t a j i p/(j.choose p:ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Finset.range j,|AquilaIntervalWeights.ω k (raw k a) p j| *(4*(i.choose j:ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hterm p (Finset.mem_range.mp hp)) (abs_nonneg _)
    _ = (∑ p ∈ Finset.range j,|AquilaIntervalWeights.ω k (raw k a) p j|)*(4*(i.choose j:ℝ)) := by rw [Finset.sum_mul]
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hmass) (by positivity : 0 ≤ (i.choose j:ℝ))]
end
end AquilaConcreteWeights
end

/-! Development module AquilaUpperSecond. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

lemma A_abs_le (r p j : ℕ) (hjp : j < p) (hpr : p < r) :
    |AquilaOffDiagonal.A r p j| ≤ (p.choose j:ℝ) := by
  unfold AquilaOffDiagonal.A
  rw [abs_div,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (p.choose j:ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ ((r-p:ℕ):ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ ((r-j:ℕ):ℝ))]
  apply (div_le_iff₀ (by exact_mod_cast (by omega : 0 < r-j) : 0 < ((r-j:ℕ):ℝ))).2
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : r-p ≤ r-j)) (by positivity)

private def upperSecond (k a j i : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc (j+1) i,∑ r ∈ Finset.Icc (p+1) k,
    AquilaIntervalWeights.ω k (raw k a) p r*AquilaOffDiagonal.A r p j*t a j i p

lemma choose_interval_sum (i j : ℕ) (hji : j ≤ i) :
    (∑ p ∈ Finset.Icc (j+1) i,((i-j).choose (p-j):ℝ)) ≤ (2:ℝ)^(i-j) := by
  have he : (∑ p ∈ Finset.Icc (j+1) i,((i-j).choose (p-j):ℝ))=
      ∑ b ∈ Finset.Icc 1 (i-j),((i-j).choose b:ℝ) := by
    apply Finset.sum_bij (fun p _=>p-j)
    · intro p hp
      have := Finset.mem_Icc.mp hp
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro p hp q hq he
      have := Finset.mem_Icc.mp hp
      have := Finset.mem_Icc.mp hq
      omega
    · intro q hq
      have := Finset.mem_Icc.mp hq
      exact ⟨q+j,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intros; rfl
  rw [he]
  calc
    _ ≤ ∑ b ∈ Finset.range (i-j+1),((i-j).choose b:ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro b hb
        exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hb).2; omega)
      · intros; positivity
    _ = _ := by exact_mod_cast Nat.sum_range_choose (i-j)

theorem upper_second_abs (k a j i : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) (hji : j < i) (hi : i ≤ k) :
    |upperSecond k a j i| ≤ 4*(i.choose j:ℝ)*2^(i-j) := by
  unfold upperSecond
  calc
    _ ≤ ∑ p ∈ Finset.Icc (j+1) i,|∑ r ∈ Finset.Icc (p+1) k,
      AquilaIntervalWeights.ω k (raw k a) p r*AquilaOffDiagonal.A r p j*t a j i p| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Finset.Icc (j+1) i,4*(i.choose j:ℝ)*((i-j).choose (p-j):ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hjp,hpi⟩:=Finset.mem_Icc.mp hp
      have hchosen : (i.choose p:ℝ)*(p.choose j:ℝ) = (i.choose j:ℝ)*((i-j).choose (p-j):ℝ) := by
        exact_mod_cast Nat.choose_mul (n:=i) (by omega : j ≤ p)
      have ht := t_upper_le_two k a j i p hk ha hji hi hpi
      have htn:=t_below_nonneg a j i p
      have hm : (∑ r ∈ Finset.Icc (p+1) k,|AquilaIntervalWeights.ω k (raw k a) p r|) ≤ 2 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (t:=Finset.range (k+1)) ?_ (by intros; exact abs_nonneg _)).trans (outgoing_mass k a p hk ha)
        intro r hr
        exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hr).2; omega)
      calc
        _ ≤ ∑ r ∈ Finset.Icc (p+1) k,|AquilaIntervalWeights.ω k (raw k a) p r*AquilaOffDiagonal.A r p j*t a j i p| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.Icc (p+1) k,
          |AquilaIntervalWeights.ω k (raw k a) p r| *((p.choose j:ℝ)*(2*(i.choose p:ℝ))) := by
          apply Finset.sum_le_sum
          intro r hr
          rw [abs_mul,abs_mul,abs_of_nonneg htn,mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact mul_le_mul (A_abs_le _ _ _ (by omega) (by have := (Finset.mem_Icc.mp hr).1; omega)) ht htn (by positivity)
        _ = (∑ r ∈ Finset.Icc (p+1) k,|AquilaIntervalWeights.ω k (raw k a) p r|)*((p.choose j:ℝ)*(2*(i.choose p:ℝ))) := by rw [Finset.sum_mul]
        _ ≤ 2*((p.choose j:ℝ)*(2*(i.choose p:ℝ))) := mul_le_mul_of_nonneg_right hm (by positivity)
        _ = _ := by rw [show 2*((p.choose j:ℝ)*(2*(i.choose p:ℝ)))=4*((i.choose p:ℝ)*(p.choose j:ℝ)) by ring,hchosen]; ring
    _ = 4*(i.choose j:ℝ)*(∑ p ∈ Finset.Icc (j+1) i,((i-j).choose (p-j):ℝ)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (choose_interval_sum i j hji.le) (by positivity)
end
end AquilaConcreteWeights
end

/-! Development module AquilaUpperSplit. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

private def upperThird (k a j i : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (k+1),∑ r ∈ Finset.range (k+1),
    AquilaIntervalWeights.ω k (raw k a) p r*
      (∑ q ∈ Finset.Icc (p+1) r,if j ≤ p then AquilaOffDiagonal.C (D k a) r p q j*t a j i q else 0)

lemma omega_zero (k a p r : ℕ) (h : ¬p < r) : AquilaIntervalWeights.ω k (raw k a) p r=0 := by
  simp [AquilaIntervalWeights.ω,show r ≠ p+1 by omega,show ¬p+1 < r by omega]

lemma upper_first_eq (k a j i : ℕ) (hj : j ≤ k) :
    (∑ p ∈ Finset.range (k+1),∑ r ∈ Finset.range (k+1),
      AquilaIntervalWeights.ω k (raw k a) p r*(if j=r then t a j i j-t a j i p/(r.choose p:ℝ) else 0)) =
      upperFirst k a j i := by
  have he (p : ℕ) :
      (∑ r ∈ Finset.range (k+1),AquilaIntervalWeights.ω k (raw k a) p r*(if j=r then t a j i j-t a j i p/(r.choose p:ℝ) else 0)) =
      AquilaIntervalWeights.ω k (raw k a) p j*(t a j i j-t a j i p/(j.choose p:ℝ)) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hr; simp [hr.symm]
    · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim
  simp_rw [he]
  unfold upperFirst
  symm
  apply Finset.sum_subset
  · intro p hp; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega)
  · intro p hp hnp
    have hn : ¬p < j := fun h=>hnp (Finset.mem_range.mpr h)
    rw [omega_zero k a p j hn,zero_mul]

lemma upper_second_eq (k a j i : ℕ) (hi : i ≤ k) :
    (∑ p ∈ Finset.range (k+1),∑ r ∈ Finset.range (k+1),
      AquilaIntervalWeights.ω k (raw k a) p r*(if j < p then AquilaOffDiagonal.A r p j*t a j i p else 0)) =
      upperSecond k a j i := by
  unfold upperSecond
  have he (p : ℕ) :
      (∑ r ∈ Finset.range (k+1),AquilaIntervalWeights.ω k (raw k a) p r*(if j < p then AquilaOffDiagonal.A r p j*t a j i p else 0)) =
      if j < p ∧ p ≤ i then
        ∑ r ∈ Finset.Icc (p+1) k,AquilaIntervalWeights.ω k (raw k a) p r*AquilaOffDiagonal.A r p j*t a j i p else 0 := by
    by_cases h : j < p ∧ p ≤ i
    · rw [if_pos h]
      simp only [if_pos h.1,←mul_assoc]
      symm
      apply Finset.sum_subset
      · intro r hr; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hr).2; omega)
      · intro r hr hnr
        have hn : ¬p < r := by
          intro hpr
          exact hnr (Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_lt_succ (Finset.mem_range.mp hr)⟩)
        rw [omega_zero k a p r hn,zero_mul,zero_mul]
    · rw [if_neg h]
      by_cases hjp : j < p
      · have hpi : i < p := by omega
        simp [hjp,t_zero a j i p hpi]
      · simp [hjp]
  simp_rw [he]
  rw [←Finset.sum_filter]
  congr 1
  ext p
  simp
  omega

theorem H_upper_split (k a j i : ℕ) (hji : j < i) (hi : i ≤ k) :
    AquilaIntervalCollect.H k (raw k a) (D k a) (t a) j i =
      upperFirst k a j i + upperSecond k a j i + upperThird k a j i := by
  unfold AquilaIntervalCollect.H AquilaIntervalCollect.E upperThird
  simp_rw [mul_add,Finset.sum_add_distrib]
  rw [upper_first_eq k a j i (by omega),upper_second_eq k a j i hi]
end
end AquilaConcreteWeights
end

/-! Development module AquilaTailGeometric. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

lemma pair_series (x : ℝ) (n : ℕ) :
    (∑ α ∈ Finset.range (2*n),x^((α+2)/2))=
      2*(∑ h ∈ Finset.range n,x^(h+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
    rw [show (2*n+2)/2=n+1 by omega,show (2*n+1+2)/2=n+1 by omega]
    ring

lemma geom_bound (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (∑ h ∈ Finset.range n,x^(h+1)) ≤ x/(1-x) := by
  have he : (1-x)*(∑ h ∈ Finset.range n,x^(h+1))=x-x^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,mul_add,ih,pow_succ x (n+1)]
      ring
  apply (le_div_iff₀ (sub_pos.mpr hx1)).2
  rw [mul_comm,he]
  exact sub_le_self _ (pow_nonneg hx _)

theorem tail_series (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (∑ α ∈ Finset.range n,x^((α+2)/2)) ≤ 2*x/(1-x) := by
  have hsub : Finset.range n⊆Finset.range (2*n) := by
    intro α hα
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hα; omega)
  calc
    _ ≤ ∑ α ∈ Finset.range (2*n),x^((α+2)/2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun α _ _=>pow_nonneg hx _)
    _ = 2*(∑ h ∈ Finset.range n,x^(h+1)) := pair_series x n
    _ ≤ 2*(x/(1-x)) := mul_le_mul_of_nonneg_left (geom_bound x hx hx1 n) (by norm_num)
    _ = _ := by ring

/-- Uniform numerical margin used for tails in the below-diagonal case. -/
lemma tail_small (k a : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) :
    (k:ℝ)*(2*δ k a/(1-δ k a)) ≤ 1/(16*(k:ℝ)) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0:ℝ) < k := by positivity
  have hδ := delta_le k a hk ha
  have hδ0 := delta_nonneg k a
  have hδ1 : δ k a ≤ 1/2 := by
    refine hδ.trans ?_
    apply (div_le_iff₀ (by positivity : 0 < (4096:ℝ)*(k:ℝ)^2)).2
    nlinarith
  have hden : 0 < 1-δ k a := by linarith
  have hb : δ k a*(4096*(k:ℝ)^2) ≤ 1 := (le_div_iff₀ (by positivity)).mp hδ
  have h1 : 2*δ k a/(1-δ k a) ≤ 4*δ k a := by
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg hδ0 (by linarith : 0 ≤ 1/2-δ k a)]
  refine (mul_le_mul_of_nonneg_left h1 hkpos.le).trans ?_
  apply (le_div_iff₀ (by positivity : 0 < 16*(k:ℝ))).2
  nlinarith [mul_nonneg hδ0 (sq_nonneg (k:ℝ))]
end
end AquilaConcreteWeights
end

/-! Development module AquilaGapCounting. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

/-- At most d intervals of length d cross gap p. -/
lemma crossing_count (k p d : ℕ) :
    ((Finset.range (k+1)).filter (fun i=>i ≤ p ∧ p < i+d ∧ i+d ≤ k)).card ≤ d := by
  conv_rhs => rw [←Finset.card_range d]
  apply Finset.card_le_card_of_injOn (fun i : ℕ=>p-i)
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    change p-i∈Finset.range d
    exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj he
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    change p-i=p-j at he
    omega

lemma distance_reindex (k p i : ℕ) (f : ℕ→ℝ) :
    (∑ j ∈ Finset.range (k+1),if i ≤ p ∧ p < j ∧ i+1 < j then f (j-i) else 0)=
    ∑ d ∈ Finset.range (k+1),if i ≤ p ∧ p < i+d ∧ i+d ≤ k ∧ 2 ≤ d then f d else 0 := by
  simp only [←Finset.sum_filter]
  apply Finset.sum_bij (fun j _=>j-i)
  · intro j hj
    obtain ⟨hj,hc⟩:=Finset.mem_filter.mp hj
    have hjk := Finset.mem_range.mp hj
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega),by omega⟩
  · intro x hx y hy he
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    omega
  · intro d hd
    obtain ⟨hd,hc⟩:=Finset.mem_filter.mp hd
    exact ⟨i+d,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩,by omega⟩
  · intros; rfl

lemma crossing_sum (k p : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (∑ i ∈ Finset.range (k+1),∑ j ∈ Finset.range (k+1),
      if i ≤ p ∧ p < j ∧ i+1 < j then x^((j-i)/2) else 0) ≤ 
      ∑ d ∈ Finset.range (k+1),if 2 ≤ d then (d:ℝ)*x^(d/2) else 0 := by
  rw [show (∑ i ∈ Finset.range (k+1),∑ j ∈ Finset.range (k+1),if i ≤ p ∧ p < j ∧ i+1 < j then x^((j-i)/2) else 0)=
      ∑ i ∈ Finset.range (k+1),∑ d ∈ Finset.range (k+1),if i ≤ p ∧ p < i+d ∧ i+d ≤ k ∧ 2 ≤ d then x^(d/2) else 0 from by
    apply Finset.sum_congr rfl
    intro i _
    exact distance_reindex k p i (fun d=>x^(d/2))]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro d _
  by_cases hd : 2 ≤ d
  · simp only [hd,and_true,if_true]
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast crossing_count k p d) (pow_nonneg hx _)
  · simp [hd]

lemma pair_weighted_series (x : ℝ) (n : ℕ) :
    (∑ d ∈ Finset.range (2*n),if 2 ≤ d then (d:ℝ)*x^(d/2) else 0)=
      ∑ h ∈ Finset.range n,if 1 ≤ h then (4*(h:ℝ)+1)*x^h else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
    by_cases h : 1 ≤ n
    · simp only [if_pos h,if_pos (by omega : 2 ≤ 2*n),if_pos (by omega : 2 ≤ 2*n+1),
        show (2*n)/2=n by omega,show (2*n+1)/2=n by omega]
      push_cast
      ring
    · have he : n=0 := by omega
      simp [he]

lemma weighted_geometric (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1/12) (n : ℕ) :
    (∑ h ∈ Finset.range n,if 1 ≤ h then (4*(h:ℝ)+1)*x^h else 0) ≤ 6*x := by
  have hterm (h : ℕ) : (4*((h+1:ℕ):ℝ)+1) ≤ 5*(2:ℝ)^h := by
    induction h with
    | zero => norm_num
    | succ h ih =>
      rw [pow_succ]
      push_cast at *
      have hpow : (1:ℝ) ≤ (2:ℝ)^h := one_le_pow₀ (by norm_num)
      linarith
  cases n with
  | zero => simp; linarith
  | succ n =>
    rw [Finset.sum_range_succ']
    try simp only [show ¬1 ≤ (0:ℕ) by omega,if_false,add_zero,zero_add] <;> try rfl
    have he : (∑ h ∈ Finset.range n,if 1 ≤ h+1 then (4*((h+1:ℕ):ℝ)+1)*x^(h+1) else 0) ≤ 
        ∑ h ∈ Finset.range n,5*x*(2*x)^h := by
      apply Finset.sum_le_sum
      intro h _
      rw [if_pos (by omega : 1 ≤ h+1)]
      calc
        _ ≤ 5*(2:ℝ)^h*x^(h+1) := mul_le_mul_of_nonneg_right (hterm h) (pow_nonneg hx _)
        _ = _ := by rw [mul_pow,pow_succ x h]; ring
    refine he.trans ?_
    have h : 0 ≤ 2*x := by linarith
    have hy : 2*x < 1 := by linarith
    have hg : (∑ h ∈ Finset.range n,(2*x)^h) ≤ 1/(1-2*x) := by
      have hh : (1-2*x)*(∑ h ∈ Finset.range n,(2*x)^h)=1-(2*x)^n := by
        clear he
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ,mul_add,ih,pow_succ]; ring
      apply (le_div_iff₀ (by linarith : 0 < 1-2*x)).2
      rw [mul_comm,hh]
      exact sub_le_self _ (pow_nonneg h _)
    rw [←Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
    rw [←mul_div_assoc,mul_one]
    apply (div_le_iff₀ (by linarith : 0 < 1-2*x)).2
    nlinarith [mul_nonneg hx (by linarith : 0 ≤ 1-12*x)]

end
end AquilaConcreteWeights
end

/-! Development module AquilaSharpGap. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

lemma delta_tiny (k a : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) :
    δ k a ≤ 1/16384 := by
  refine (delta_le k a hk ha).trans ?_
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  apply (div_le_div_iff₀ (by positivity : 0 < (4096:ℝ)*(k:ℝ)^2) (by norm_num : 0 < (16384:ℝ))).2
  nlinarith

theorem sharp_gap (k a p : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) :
    |AquilaIntervalWeights.longSum k (raw k a) p| ≤ 6*δ k a := by
  have ha0 : 0 < a := by
    have h : 0 < 4096*k^5 := by positivity
    exact h.trans_le ha
  have hd0:=delta_nonneg k a
  have hd1:=delta_tiny k a hk ha
  unfold AquilaIntervalWeights.longSum
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1),|∑ j ∈ Finset.range (k+1),if i ≤ p ∧ p < j ∧ i+1 < j then raw k a i j else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (k+1),∑ j ∈ Finset.range (k+1),
      if i ≤ p ∧ p < j ∧ i+1 < j then δ k a^((j-i)/2) else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro j hj
      split_ifs with h
      · exact raw_abs_le k a i j ha0 (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      · simp
    _ ≤ ∑ d ∈ Finset.range (k+1),if 2 ≤ d then (d:ℝ)*δ k a^(d/2) else 0 :=
      crossing_sum k p (δ k a) hd0
    _ ≤ ∑ d ∈ Finset.range (2*(k+1)),if 2 ≤ d then (d:ℝ)*δ k a^(d/2) else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega)
      · intro d _ _
        split_ifs
        · positivity
        · exact le_rfl
    _ = ∑ h ∈ Finset.range (k+1),if 1 ≤ h then (4*(h:ℝ)+1)*δ k a^h else 0 :=
      pair_weighted_series (δ k a) (k+1)
    _ ≤ _ := weighted_geometric (δ k a) hd0 (by linarith) _

theorem adjacent_sharp (k a p : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) :
    |AquilaIntervalWeights.ω k (raw k a) p (p+1)-1| ≤ 6*δ k a := by
  unfold AquilaIntervalWeights.ω
  rw [if_pos rfl,sub_sub_cancel_left,abs_neg]
  exact sharp_gap k a p hk ha
end
end AquilaConcreteWeights
end

/-! Development module AquilaUpperLowOrder. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

private def Lplus (k a j i : ℕ) : ℝ :=
  (a:ℝ)^((i-j)-((i-j)/2))/((i:ℝ)*W ((i-j)-((i-j)/2)) (k-i+(i-j)/2))

lemma Lplus_pos (k a j i : ℕ) (ha : 0 < a) (hji : j < i) : 0 < Lplus k a j i := by
  unfold Lplus
  exact div_pos (pow_pos (by exact_mod_cast ha) _) (mul_pos (by exact_mod_cast (by omega : 0 < i)) (W_pos _ _))

/-- First two lines of (9.6) cost at most 48kδ after normalization.
The remaining third-line leading cancellation and tail are separate. -/
theorem upper_low_order (k a j i : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) (hji : j < i) (hi : i ≤ k) :
    |upperFirst k a j i+upperSecond k a j i|/Lplus k a j i ≤ 48*(k:ℝ)*δ k a := by
  let d:=i-j
  let s:=d/2
  let w:=d-s
  have hdw : d ≤ 2*w := by dsimp [w,s,d]; omega
  have hw : 1 ≤ w := by dsimp [w,s,d]; omega
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have ha0 : 0 < a := by
    have hh : 0 < 4096*k^5 := by positivity
    exact hh.trans_le ha
  have ha' : (0:ℝ) < a := by exact_mod_cast ha0
  have hLp:=Lplus_pos k a j i ha0 hji
  have hc : (i.choose j:ℝ) ≤ (k:ℝ)^d := by
    rw [←Nat.choose_symm hji.le]
    exact_mod_cast (Nat.choose_le_pow i d).trans (Nat.pow_le_pow_left hi _)
  have hlow : |upperFirst k a j i+upperSecond k a j i| ≤ 12*((2:ℝ)*k)^d := by
    calc
      _ ≤ |upperFirst k a j i|+|upperSecond k a j i| := abs_add_le _ _
      _ ≤ 8*(i.choose j:ℝ)+4*(i.choose j:ℝ)*2^d :=
        add_le_add (upper_first_abs k a j i hk ha hji hi) (upper_second_abs k a j i hk ha hji hi)
      _ ≤ 8*(k:ℝ)^d+4*(k:ℝ)^d*2^d := by
        exact add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity))
      _ ≤ _ := by
        rw [mul_pow]
        have H : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
        nlinarith [mul_nonneg (pow_nonneg hk'.le d) (sub_nonneg.mpr H)]
  have hW : W w (k-i+s) ≤ (k:ℝ)^w := by
    have hr : i-s ≤ k := by omega
    have hwr : w ≤ i-s := by dsimp [w,s,d]; omega
    have he : k-i+s=k-(i-s) := by dsimp [s,d]; omega
    rw [he]
    exact W_le k w (i-s) hwr hr
  have hI : (i:ℝ) ≤ k := by exact_mod_cast hi
  have hLinv : 1/Lplus k a j i ≤ (k:ℝ)*((k:ℝ)/(a:ℝ))^w := by
    unfold Lplus
    change 1/((a:ℝ)^w/((i:ℝ)*W w (k-i+s))) ≤ _
    rw [one_div_div,div_pow,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul hI hW (W_pos _ _).le hk'.le
  have hpow : ((2:ℝ)*k)^d ≤ ((2:ℝ)*k)^(2*w) := pow_le_pow_right₀ (by linarith) hdw
  have hδ := delta_tiny k a hk ha
  have hδ0:=delta_nonneg k a
  calc
    _ = |upperFirst k a j i+upperSecond k a j i| *(1/Lplus k a j i) := by ring
    _ ≤ (12*((2:ℝ)*k)^d)*((k:ℝ)*((k:ℝ)/(a:ℝ))^w) :=
      mul_le_mul hlow hLinv (by positivity) (by positivity)
    _ ≤ (12*((2:ℝ)*k)^(2*w))*((k:ℝ)*((k:ℝ)/(a:ℝ))^w) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)
    _ = 12*(k:ℝ)*(4*δ k a)^w := by
      unfold δ
      rw [pow_mul]
      have he : ((2:ℝ)*k)^2*((k:ℝ)/(a:ℝ))=4*((k:ℝ)^3/(a:ℝ)) := by ring
      rw [←he,mul_pow]
      ring
    _ ≤ _ := by
      have hsmall : 4*δ k a ≤ 1 := by linarith
      have hp : (4*δ k a)^w ≤ 4*δ k a := by
        rw [show w=1+(w-1) by omega,pow_add,pow_one]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hsmall)
      nlinarith [mul_nonneg (by positivity : 0 ≤ (k:ℝ)) (sub_nonneg.mpr hp)]
end
end AquilaConcreteWeights
end

/-! Development module AquilaDRatio. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

lemma D_pos (k a q : ℕ) (hq : q ≤ k) : 0 < D k a q := by
  unfold D
  exact div_pos (by exact_mod_cast Nat.choose_pos (Nat.le_add_left q a)) (by exact_mod_cast Nat.choose_pos hq)

lemma D_succ (k a q : ℕ) (hq : q < k) :
    D k a (q+1)=D k a q*((a+q+1:ℕ):ℝ)/((k-q:ℕ):ℝ) := by
  have hk : (k.choose q:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hq.le).ne'
  have hd : ((k-q:ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : k-q ≠ 0)
  have hq' : ((q+1:ℕ):ℝ) ≠ 0 := by positivity
  have he : (k.choose (q+1):ℝ)=(k.choose q:ℝ)*((k-q:ℕ):ℝ)/((q+1:ℕ):ℝ) := by
    apply (eq_div_iff hq').2
    exact_mod_cast Nat.choose_succ_right_eq k q
  unfold D
  rw [show a+(q+1)=a+q+1 by omega,choose_rising_succ,he]
  field_simp

/-- Exact rising-factor form of Dq/Dp; the product is the correction θ₂
in equation (9.7). -/
theorem D_ratio_product (k a p n : ℕ) (ha : 0 < a) (hpn : p+n ≤ k) :
    D k a (p+n)/D k a p=
      ((a:ℝ)^n/ W n (k-p-n))*
        (∏ v ∈ Finset.range n, (1+((p+v+1:ℕ):ℝ)/(a:ℝ))) := by
  have hap : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hp : p ≤ k := by omega
  induction n with
  | zero =>
    simp [W,(D_pos k a p hp).ne']
  | succ n ih =>
    have h : p+n < k := by omega
    have hW : W (n+1) (k-p-(n+1))=W n (k-p-n)*((k-p-n:ℕ):ℝ) := by
      unfold W
      rw [Finset.prod_range_succ']
      simp only [add_zero,zero_add]
      have hn : k-p-(n+1)+1=k-p-n := by omega
      have hf : ∀ v : ℕ, k-p-(n+1)+(v+1)+1=k-p-n+v+1 := by intro v; omega
      simp_rw [hf,hn]
    rw [show p+(n+1)=p+n+1 by omega,D_succ k a (p+n) h]
    have he : D k a (p+n)*((a+(p+n)+1:ℕ):ℝ)/((k-(p+n):ℕ):ℝ)/D k a p=
        (D k a (p+n)/D k a p)*((a+(p+n)+1:ℕ):ℝ)/((k-(p+n):ℕ):ℝ) := by ring
    rw [he,ih (by omega),hW,pow_succ,Finset.prod_range_succ]
    rw [show k-(p+n)=k-p-n by omega,show a+(p+n)+1=a+(p+n+1) by omega,Nat.cast_add]
    have hw : W n (k-p-n) ≠ 0 := (W_pos _ _).ne'
    have hkn : ((k-p-n:ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : k-p-n ≠ 0)
    field_simp
end
end AquilaConcreteWeights
end

/-! Development module AquilaDUpper. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

private def Dcor (p n a : ℕ) : ℝ :=∏ v ∈ Finset.range n,(1+((p+v+1:ℕ):ℝ)/(a:ℝ))

lemma Dcor_lower (p n a : ℕ) : 1 ≤ Dcor p n a := by
  unfold Dcor
  apply Finset.one_le_prod
  intro v _
  have h : 0 ≤ ((p+v+1:ℕ):ℝ)/(a:ℝ) := by positivity
  linarith

lemma Dcor_upper (k a p n : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) (hpn : p+n ≤ k) :
    Dcor p n a ≤ 1+2*(k:ℝ)^2/(a:ℝ) := by
  have ha0 : 0 < a := by
    have h : 0 < 4096*k^5 := by positivity
    exact h.trans_le ha
  have hap : (0:ℝ) < a := by exact_mod_cast ha0
  let ε : ℝ := (k:ℝ)/(a:ℝ)
  have hε : 0 ≤ ε := by positivity
  have hpow : (k:ℝ)^2 ≤ (k:ℝ)^5 := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ k)) (by omega)
  have hA : (4096:ℝ)*(k:ℝ)^5 ≤ a := by exact_mod_cast ha
  have hsmall : (k:ℝ)^2/(a:ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ hap).2
    linarith
  have hn : (n:ℝ)*ε ≤ (k:ℝ)^2/(a:ℝ) := by
    unfold ε
    rw [← mul_div_assoc,pow_two]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n ≤ k)) (by positivity)) hap.le
  have hne : (n:ℝ)*ε < 1 := by linarith
  have hp : Dcor p n a ≤ (1+ε)^n := by
    unfold Dcor
    calc
      _ ≤ ∏ _v ∈ Finset.range n,(1+ε) := by
        apply Finset.prod_le_prod
        · intro v _; positivity
        · intro v hv
          unfold ε
          exact add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast (by have := Finset.mem_range.mp hv; omega : p+v+1 ≤ k)) hap.le)
      _ = _ := by simp
  refine hp.trans ((pow_one_add_bound ε hε n hne).trans ?_)
  let z : ℝ := (n:ℝ)*ε
  have hz : 0 ≤ z := by positivity
  have hz' : z ≤ 1/2 := hn.trans hsmall
  change 1/(1-z) ≤ 1+2*(k:ℝ)^2/(a:ℝ)
  have hh : 1/(1-z) ≤ 1+2*z := by
    apply (div_le_iff₀ (by linarith : 0 < 1-z)).2
    nlinarith [mul_nonneg hz (by linarith : 0 ≤ 1-2*z)]
  refine hh.trans ?_
  calc
    _ ≤ 1+2*((k:ℝ)^2/(a:ℝ)) := by unfold z; linarith only [hn]
    _ = _ := by ring
end
end AquilaConcreteWeights
end

/-! Development module AquilaUpperThirdTerm. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

private def z (k a p r : ℕ) : ℝ :=
  if r=p+1 then AquilaIntervalWeights.ω k (raw k a) p r else zlong k p r

lemma F_all (k a p r : ℕ) (hpr : p < r) :
    AquilaIntervalWeights.ω k (raw k a) p r/(r.choose p:ℝ)=
      W ((r-p)/2) (k-r)/((r:ℝ)*(a:ℝ)^((r-p)/2))*z k a p r := by
  by_cases h : r=p+1
  · have hch : r.choose p=r := by
      rw [←Nat.choose_symm hpr.le,show r-p=1 by omega,Nat.choose_one_right]
    rw [hch,z,if_pos h,show (r-p)/2=0 by omega]
    simp [W]
    ring
  · rw [z,if_neg h]
    exact F_long k a p r (by omega)

private def upperThirdTerm (k a j i p q r : ℕ) : ℝ :=
  AquilaIntervalWeights.ω k (raw k a) p r*AquilaOffDiagonal.C (D k a) r p q j*t a j i q

/-- Exact normalized third-line term, equivalent to (9.9), keeping rising
products instead of factorials. The exponent deficit h is nonnegative. -/
theorem upper_third_term (k a j i p q r : ℕ) (ha : 0 < a)
    (hji : j < i) (hi : i ≤ k) (hjp : j ≤ p) (hpq : p < q) (hqi : q ≤ i)
    (hqr : q ≤ r) (hr : r ≤ k) :
    let d:=i-j
    let s:=d/2
    let w:=d-s
    let l:=(r-p)/2
    let h:=(i-q)+(p-j)+l-s
    upperThirdTerm k a j i p q r/Lplus k a j i =
      (-1:ℝ)^(q+j)*((i:ℝ)/(r:ℝ))*(i.choose q:ℝ)*(p.choose j:ℝ)*(r.choose q:ℝ)*
      (W l (k-r)*W w (k-i+s)/W (q-p) (k-q))*
      z k a p r*Dcor p (q-p) a*R (a-j+i) a q/(a:ℝ)^h := by
  intro d s w l h
  have hp' : p ≤ k := by omega
  have he : q-p+h=l+w := by dsimp [h,l,w,s,d]; omega
  have hpq' : p+(q-p)=q := by omega
  have hW : W (q-p) (k-q) ≠ 0 := (W_pos _ _).ne'
  have hWl : W l (k-r) ≠ 0 := (W_pos _ _).ne'
  have hWw : W w (k-i+s) ≠ 0 := (W_pos _ _).ne'
  have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hi' : (i:ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  have hC : (r.choose p:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : p ≤ r)).ne'
  have hD := D_ratio_product k a p (q-p) ha (by omega)
  rw [hpq',show k-p-(q-p)=k-q by omega] at hD
  change D k a q/D k a p=(a:ℝ)^(q-p)/W (q-p) (k-q)*Dcor p (q-p) a at hD
  have hF:=F_all k a p r (by omega)
  change AquilaIntervalWeights.ω k (raw k a) p r/(r.choose p:ℝ)=
    W l (k-r)/((r:ℝ)*(a:ℝ)^l)*z k a p r at hF
  unfold upperThirdTerm AquilaOffDiagonal.C
  rw [hD,t_eq_R]
  have hreg : AquilaIntervalWeights.ω k (raw k a) p r*
      ((-1:ℝ)^(q+j)*(r.choose q:ℝ)*(p.choose j:ℝ)*
       ((a:ℝ)^(q-p)/W (q-p) (k-q)*Dcor p (q-p) a)/(r.choose p:ℝ))*
      ((i.choose q:ℝ)*R (a-j+i) a q) =
      (AquilaIntervalWeights.ω k (raw k a) p r/(r.choose p:ℝ))*
      ((-1:ℝ)^(q+j)*(r.choose q:ℝ)*(p.choose j:ℝ))*
      ((a:ℝ)^(q-p)/W (q-p) (k-q)*Dcor p (q-p) a)*
      ((i.choose q:ℝ)*R (a-j+i) a q) := by ring
  rw [hreg,hF]
  unfold Lplus
  change _ / ((a:ℝ)^w/((i:ℝ)*W w (k-i+s))) = _
  have hpow : (a:ℝ)^(q-p)*(a:ℝ)^h=(a:ℝ)^l*(a:ℝ)^w := by rw [←pow_add,←pow_add,he]
  field_simp
  calc
    _ = (z k a p r*(r.choose q:ℝ)*(p.choose j:ℝ)*Dcor p (q-p) a*(i.choose q:ℝ)*R (a-j+i) a q)*
      ((a:ℝ)^(q-p)*(a:ℝ)^h) := by ring
    _ = _ := by rw [hpow]; ring
end
end AquilaConcreteWeights
end

/-! Development module AquilaThirdIndex. -/
section
namespace AquilaConcreteWeights
/-- Exact index bookkeeping for the third line in (9.6). -/
theorem third_index (k j i p q r : ℕ)
    (hji : j < i) (hi : i ≤ k) (hjp : j ≤ p) (hpq : p < q)
    (hqi : q ≤ i) (hqr : q ≤ r) (hr : r ≤ k) :
    let d:=i-j
    let s:=d/2
    let t:=k-i
    let α:=i-q
    let β:=p-j
    let γ:=r-q
    let τ:=α+β+γ
    let l:=(r-p)/2
    let h:=α+β+l-s
    α+β ≤ d-1 ∧ γ ≤ t+α ∧
      h=(d+τ)/2-s ∧ τ ≤ 2*h+1 ∧
      (τ=2*h+1→d%2=0 ∧ (r-p)%2=1) ∧
      (h=0→if d%2=1 then τ=0 else τ ≤ 1) ∧
      k-r=t+α-γ ∧ k-r+l=t+s+h-β-γ := by
  dsimp
  refine ⟨by omega,by omega,by omega,by omega,?_,?_,by omega,by omega⟩
  · intro h
    constructor <;> omega
  · intro h
    split_ifs <;> omega

/-- The factorial-ratio expression of the paper can be computed from these
three rising products, avoiding any signed factorial argument. -/
lemma W_factorial (s x : ℕ) :
    W s x=(Nat.factorial (x+s):ℝ)/(Nat.factorial x:ℝ) := by
  induction s with
  | zero => simp [W,(by exact_mod_cast Nat.factorial_ne_zero x : (Nat.factorial x:ℝ) ≠ 0)]
  | succ s ih =>
    rw [W_succ,ih,show x+(s+1)=x+s+1 by omega,Nat.factorial_succ,Nat.cast_mul]
    ring
end AquilaConcreteWeights
end

/-! Development module AquilaUpperCorrections. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

lemma R_ge_one (n a q : ℕ) (hna : a ≤ n) : 1 ≤ R n a q := by
  rw [R_product]
  apply Finset.one_le_prod
  intro v _
  apply (le_div_iff₀ (by positivity : 0 < ((a+v+1:ℕ):ℝ))).2
  simpa using (show ((a+v+1:ℕ):ℝ) ≤ ((n+v+1:ℕ):ℝ) by exact_mod_cast (by omega : a+v+1 ≤ n+v+1))

lemma x_le_delta (k a : ℕ) (hk : 2 ≤ k) :
    (k:ℝ)^2/(a:ℝ) ≤ δ k a/2 := by
  unfold δ
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (k:ℝ)^2*2 ≤ (k:ℝ)^3 := by nlinarith [mul_nonneg (sq_nonneg (k:ℝ)) (sub_nonneg.mpr h)]
  have hd := div_le_div_of_nonneg_right hp (by positivity : (0:ℝ) ≤ a)
  have he : (k:ℝ)^2*2/(a:ℝ)=2*((k:ℝ)^2/(a:ℝ)) := by ring
  rw [he] at hd
  linarith

/-- The product of the two correction factors in (9.7) is between one and
one plus 5k²/a, using only elementary finite product inequalities. -/
theorem correction_product_bound (k a j i p q : ℕ) (hk : 2 ≤ k)
    (ha : 4096*k^5 ≤ a) (hji : j < i) (hi : i ≤ k) (hpq : p ≤ q) (hqi : q ≤ i) :
    1 ≤ R (a-j+i) a q*Dcor p (q-p) a ∧
    R (a-j+i) a q*Dcor p (q-p) a ≤ 1+5*(k:ℝ)^2/(a:ℝ) := by
  have hka : k ≤ a := by
    have hh : k ≤ k^5 := by calc
      k = k^1 := by simp
      _ ≤ k^5 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hR:=R_ge_one (a-j+i) a q (by omega)
  have hD:=Dcor_lower p (q-p) a
  have h2:=R_near_one_upper k a (a-j+i) q hk ha (by omega) (by omega) (by omega)
  have h3:=Dcor_upper k a p (q-p) hk ha (by omega)
  let x : ℝ := (k:ℝ)^2/(a:ℝ)
  have hx : 0 ≤ x := by positivity
  have hx' : x ≤ 1/4 := (x_le_delta k a hk).trans (by have := delta_tiny k a hk ha; linarith)
  have h2' : R (a-j+i) a q ≤ 1+2*x := by unfold x; convert h2 using 1; ring
  have h3' : Dcor p (q-p) a ≤ 1+2*x := by unfold x; convert h3 using 1; ring
  constructor
  · exact one_le_mul_of_one_le_of_one_le hR hD
  · calc
      _ ≤ (1+2*x)*(1+2*x) := mul_le_mul h2' h3' (by linarith) (by linarith)
      _ ≤ 1+5*x := by nlinarith [mul_nonneg hx (by linarith : 0 ≤ 1-4*x)]
      _ = _ := by unfold x; ring

/-- Replacing an adjacent weight by its leading value incurs at most the
12δ relative correction used in the above-diagonal estimate. -/
theorem adjacent_correction_bound (k a j i p q u : ℕ) (hk : 2 ≤ k)
    (ha : 4096*k^5 ≤ a) (hji : j < i) (hi : i ≤ k) (hpq : p ≤ q) (hqi : q ≤ i) :
    |(R (a-j+i) a q*Dcor p (q-p) a)*AquilaIntervalWeights.ω k (raw k a) u (u+1)-1| ≤ 12*δ k a := by
  let C := R (a-j+i) a q*Dcor p (q-p) a
  let ω := AquilaIntervalWeights.ω k (raw k a) u (u+1)
  obtain ⟨hC1,hC2⟩:=correction_product_bound k a j i p q hk ha hji hi hpq hqi
  have hω : |ω-1| ≤ 6*δ k a := adjacent_sharp k a u hk ha
  have hδ:=delta_tiny k a hk ha
  have hd0:=delta_nonneg k a
  have hx:=x_le_delta k a hk
  have hc : C ≤ 1+3*δ k a := by
    change C ≤ _ at hC2
    calc
      C ≤ 1+5*((k:ℝ)^2/(a:ℝ)) := by convert hC2 using 1; ring
      _ ≤ _ := by linarith
  have hc1 : 1 ≤ C := hC1
  have hc0 : 0 ≤ C := by linarith
  change |C*ω-1| ≤ _
  rw [show C*ω-1=C*(ω-1)+(C-1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hc0,abs_of_nonneg (sub_nonneg.mpr hc1)]
  calc
    _ ≤ C*(6*δ k a)+(C-1) := add_le_add (mul_le_mul_of_nonneg_left hω hc0) le_rfl
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hc) hd0,mul_nonneg hd0 (by linarith : 0 ≤ 1-6*δ k a)]
end
end AquilaConcreteWeights
end

/-! Development module AquilaUpperOddLeading. -/
section
namespace AquilaConcreteWeights
noncomputable section

lemma W_concat (s w t : ℕ) : W s t*W w (t+s)=W (s+w) t := by
  induction w with
  | zero => simp [W]
  | succ w ih =>
    rw [W_succ,←mul_assoc,ih,show s+(w+1)=s+w+1 by omega,W_succ]
    congr 1
    push_cast
    ring

lemma odd_sign (n : ℕ) (h : n%2=1) : (-1:ℝ)^n=-1 := by
  rw [show n=2*(n/2)+1 by omega,pow_add,pow_mul]
  norm_num

/-- Unique h=0 contribution at odd gap, exactly including correction
factors (adjacent gap uses its actual weight). -/
theorem upper_odd_leading_exact (k a j i : ℕ) (ha : 0 < a) (hji : j < i) (hi : i ≤ k)
    (hodd : (i-j)%2=1) :
    upperThirdTerm k a j i j i i/Lplus k a j i =
      -(z k a j i*Dcor j (i-j) a*R (a-j+i) a i) := by
  have he := upper_third_term k a j i j i i ha hji hi le_rfl hji le_rfl le_rfl hi
  dsimp at he
  rw [he]
  simp only [Nat.sub_self,zero_add,add_zero,Nat.choose_self,Nat.cast_one,mul_one,one_mul,pow_zero,div_one]
  rw [odd_sign (i+j) (by omega)]
  have hi' : (i:ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  rw [div_self hi']
  rw [W_concat,show (i-j)/2+(i-j-(i-j)/2)=i-j by omega,div_self (W_pos _ _).ne']
  ring

end
end AquilaConcreteWeights
end

/-! Development module AquilaEvenCancellation. -/
section
namespace AquilaConcreteWeights

/-- Exact arithmetic behind the four leading even-gap terms of (9.9).
Each term's correspondence with the normalized third-line expression must
be established separately. -/
lemma even_leading_cancellation (i j s t b : ℝ)
    (he : i=j+2*s) (hi : i-1 ≠ 0) (ht : t+s ≠ 0)
    (hb : b=1/2*(1/(i-1)+s*(2*s-1)/(t+s))) :
    b-j-i^2/(i-1)+(j+1)*(t+2*s)/(t+s)+i*t/(t+s) = -b := by
  rw [hb]
  field_simp
  rw [he]
  ring
end AquilaConcreteWeights
end

/-! Development module AquilaUpperEvenLeading. -/
section
namespace AquilaConcreteWeights
noncomputable section

lemma even_sign (n : ℕ) (h : n%2=0) : (-1:ℝ)^n=1 := by
  rw [show n=2*(n/2) by omega,pow_mul]
  norm_num

lemma W_shift (t s : ℕ) :
    W s (t+1)*((t+1:ℕ):ℝ)=W s t*((t+s+1:ℕ):ℝ) := by
  induction s with
  | zero => simp [W]
  | succ s ih =>
    rw [W_succ,W_succ]
    have h : t+1+s+1=t+(s+1)+1 := by omega
    rw [h]
    calc
      _ = W s (t+1)*((t+1:ℕ):ℝ)*((t+(s+1)+1:ℕ):ℝ) := by ring
      _ = _ := by rw [ih]

lemma even_leading_000 (k a j i : ℕ) (ha : 0 < a) (hji : j < i) (hi : i ≤ k)
    (hev : (i-j)%2=0) :
    upperThirdTerm k a j i j i i/Lplus k a j i =
      (b k ((i-j)/2) i-(j:ℝ))*Dcor j (i-j) a*R (a-j+i) a i := by
  have he := upper_third_term k a j i j i i ha hji hi le_rfl hji le_rfl le_rfl hi
  dsimp at he
  rw [he]
  simp only [Nat.sub_self,zero_add,add_zero,Nat.choose_self,Nat.cast_one,mul_one,pow_zero,div_one]
  rw [even_sign (i+j) (by omega)]
  rw [div_self (by exact_mod_cast (by omega : i ≠ 0) : (i:ℝ) ≠ 0)]
  rw [W_concat,show (i-j)/2+(i-j-(i-j)/2)=i-j by omega,div_self (W_pos _ _).ne',z,if_neg (by omega),zlong,if_neg (by omega)]
  ring

lemma even_leading_100 (k a j i : ℕ) (ha : 0 < a) (hji : j < i) (hi : i ≤ k)
    (hev : (i-j)%2=0) :
    upperThirdTerm k a j i j (i-1) (i-1)/Lplus k a j i =
      -((i:ℝ)^2/((i-1:ℕ):ℝ))*z k a j (i-1)*Dcor j (i-1-j) a*R (a-j+i) a (i-1) := by
  have he := upper_third_term k a j i j (i-1) (i-1) ha hji hi le_rfl (by omega) (by omega) le_rfl (by omega)
  dsimp at he
  rw [he]
  rw [show i-(i-1)+(j-j)+(i-1-j)/2-(i-j)/2=0 by omega,pow_zero,div_one,
    odd_sign (i-1+j) (by omega), Nat.choose_symm (by omega : 1 ≤ i)]
  simp only [Nat.choose_one_right,Nat.choose_self,Nat.cast_one,mul_one]
  rw [←show k-(i-1)+(i-1-j)/2=k-i+(i-j)/2 by omega]
  rw [W_concat,show (i-1-j)/2+(i-j-(i-j)/2)=i-1-j by omega,div_self (W_pos _ _).ne']
  ring

lemma even_leading_010 (k a j i : ℕ) (ha : 0 < a) (hji : j < i) (hi : i ≤ k)
    (hev : (i-j)%2=0) :
    upperThirdTerm k a j i (j+1) i i/Lplus k a j i =
      ((j:ℝ)+1)*((k-j:ℕ):ℝ)/((k-i+(i-j)/2:ℕ):ℝ)*
        z k a (j+1) i*Dcor (j+1) (i-(j+1)) a*R (a-j+i) a i := by
  have he := upper_third_term k a j i (j+1) i i ha hji hi (by omega) (by omega) le_rfl le_rfl hi
  dsimp at he
  rw [he]
  rw [show i-i+(j+1-j)+(i-(j+1))/2-(i-j)/2=0 by omega,pow_zero,div_one,even_sign (i+j) (by omega)]
  have hch : (j+1).choose j=j+1 := by rw [←Nat.choose_symm (by omega : j ≤ j+1),show j+1-j=1 by omega,Nat.choose_one_right]
  rw [hch,div_self (by exact_mod_cast (by omega : i ≠ 0) : (i:ℝ) ≠ 0)]
  simp only [Nat.choose_self,Nat.cast_one,mul_one,one_mul,Nat.cast_add]
  let t:=k-i
  let s:=(i-j)/2
  have hs : 0 < s := by dsimp [s]; omega
  have hh : W (s-1) t * W s (t+s) / W (2*s-1) t =
      ((t+2*s:ℕ):ℝ)/((t+s:ℕ):ℝ) := by
    have hnum : W (s-1) t * W s (t+s) * ((t+s:ℕ):ℝ)= W (2*s) t := by
      have hc : W (s-1) t * ((t+s:ℕ):ℝ)=W s t := by
        conv_rhs => rw [show s=s-1+1 by omega,W_succ,show t+(s-1)+1=t+s by omega]
      calc
        _ = (W (s-1) t*((t+s:ℕ):ℝ))*W s (t+s) := by ring
        _ = _ := by rw [hc,W_concat,show s+s=2*s by omega]
    have hden : W (2*s-1) t*((t+2*s:ℕ):ℝ)=W (2*s) t := by
      conv_rhs => rw [show 2*s=2*s-1+1 by omega,W_succ,show t+(2*s-1)+1=t+2*s by omega]
    apply (div_eq_div_iff (W_pos _ _).ne' (by exact_mod_cast (by omega : t+s ≠ 0))).2
    rw [hnum]
    exact hden.symm.trans (by ring)
  have hh' : W ((i-(j+1))/2) (k-i)*W (i-j-(i-j)/2) (k-i+(i-j)/2)/W (i-(j+1)) (k-i)=
      ((k-j:ℕ):ℝ)/((k-i+(i-j)/2:ℕ):ℝ) := by
    change W _ t*W _ (t+s)/W _ t=_
    rw [show (i-(j+1))/2=s-1 by dsimp [s]; omega,show i-j-(i-j)/2=s by dsimp [s]; omega,show i-(j+1)=2*s-1 by dsimp [s]; omega,hh,show t+2*s=k-j by dsimp [t,s]; omega]
  rw [hh']
  push_cast
  ring

lemma even_leading_001 (k a j i : ℕ) (ha : 0 < a) (hji : j < i) (hi : i < k)
    (hev : (i-j)%2=0) :
    upperThirdTerm k a j i j i (i+1)/Lplus k a j i =
      (i:ℝ)*((k-i:ℕ):ℝ)/((k-i+(i-j)/2:ℕ):ℝ)*
        z k a j (i+1)*Dcor j (i-j) a*R (a-j+i) a i := by
  have he := upper_third_term k a j i j i (i+1) ha hji hi.le le_rfl hji le_rfl (by omega) (by omega)
  dsimp at he
  rw [he]
  rw [show i-i+(j-j)+(i+1-j)/2-(i-j)/2=0 by omega,pow_zero,div_one,even_sign (i+j) (by omega)]
  have hch : (i+1).choose i=i+1 := by rw [←Nat.choose_symm (by omega : i ≤ i+1),show i+1-i=1 by omega,Nat.choose_one_right]
  rw [hch]
  simp only [Nat.choose_self,Nat.cast_one,mul_one,one_mul]
  have h_i : ((i+1:ℕ):ℝ) ≠ 0 := by positivity
  have hi_prod : (i:ℝ)/((i+1:ℕ):ℝ)*((i+1:ℕ):ℝ)=i := div_mul_cancel₀ _ h_i
  rw [hi_prod]
  let t:=k-i
  let s:=(i-j)/2
  have hs : 0 < s := by dsimp [s]; omega
  have ht : 0 < t := by dsimp [t]; omega
  have hnum : W s (t-1)*((t+s:ℕ):ℝ)=W s t*(t:ℝ) := by
    have hh := W_shift (t-1) s
    rw [show t-1+1=t by omega,show t-1+s+1=t+s by omega] at hh
    exact hh.symm
  have hh : W s (t-1)*W s (t+s)/W (2*s) t =
      (t:ℝ)/((t+s:ℕ):ℝ) := by
    apply (div_eq_div_iff (W_pos _ _).ne' (by exact_mod_cast (by omega : t+s ≠ 0))).2
    calc
      _ = (W s (t-1)*((t+s:ℕ):ℝ))*W s (t+s) := by ring
      _ = _ := by rw [hnum]; rw [←show s+s=2*s by omega,←W_concat]; ring
  have hh' : W ((i+1-j)/2) (k-(i+1))*W (i-j-(i-j)/2) (k-i+(i-j)/2)/W (i-j) (k-i)=
      ((k-i:ℕ):ℝ)/((k-i+(i-j)/2:ℕ):ℝ) := by
    change W _ _*W _ (t+s)/W _ t=_
    rw [show (i+1-j)/2=s by dsimp [s]; omega,show k-(i+1)=t-1 by dsimp [t]; omega,show i-j-(i-j)/2=s by dsimp [s]; omega,show i-j=2*s by dsimp [s]; omega,hh]
    simp [t]
  rw [hh']
  ring
end
end AquilaConcreteWeights
end

/-! Development module AquilaUpperRatioIdentity. -/
section
namespace AquilaConcreteWeights
noncomputable section

private def thirdRR (k j i p q r : ℕ) : ℝ :=
    W ((r-p)/2) (k-r)*W (i-j-(i-j)/2) (k-i+(i-j)/2)/W (q-p) (k-q)

/-- The ratio of three rising products is nonnegative and is precisely
the factorial ratio in (9.9). -/
lemma thirdRR_pos (k j i p q r : ℕ) : 0 < thirdRR k j i p q r := by
  unfold thirdRR
  exact div_pos (mul_pos (W_pos _ _) (W_pos _ _)) (W_pos _ _)

theorem thirdRR_rewrite (k j i p q r : ℕ)
    (hji : j < i) (hi : i ≤ k) (hjp : j ≤ p) (hpq : p < q) (hqi : q ≤ i)
    (hqr : q ≤ r) (hr : r ≤ k) :
    let A:=k-i+(i-j)/2
    let β:=p-j
    let γ:=r-q
    let h:=i-q+β+(r-p)/2-(i-j)/2
    let m:=β+γ
    thirdRR k j i p q r=
      W β (k-p)*W γ (k-r)*(if m ≤ h then W (h-m) A else 1/W (m-h) (A-(m-h))) := by
  intro A β γ h m
  have h1 : k-i+(i-j)/2+(i-j-(i-j)/2)=k-j := by omega
  have h2 : k-q+(q-p)=k-p := by omega
  have h3 : k-p+β=k-j := by dsimp [β]; omega
  have h4 : k-r+γ=k-q := by dsimp [γ]; omega
  unfold thirdRR
  rw [W_factorial,W_factorial,W_factorial,h1,h2,W_factorial,W_factorial,h3,h4]
  change _ = _ * (if m ≤ h then W (h-m) A else _)
  by_cases hm : m ≤ h
  · rw [if_pos hm,W_factorial,show k-r+(r-p)/2=A+(h-m) by dsimp [A,h,m,β,γ]; omega]
    field_simp [Nat.factorial_ne_zero]
    <;> ring
  · rw [if_neg hm,W_factorial,show A-(m-h)+(m-h)=A by dsimp [A,h,m,β,γ] at *; omega,
      show k-r+(r-p)/2=A-(m-h) by dsimp [A,h,m,β,γ] at *; omega]
    field_simp [Nat.factorial_ne_zero]
    <;> ring
end
end AquilaConcreteWeights
end

/-! Development module AquilaFactorialBounds. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

lemma factorial_lower_three (n : ℕ) : ((n:ℝ)/3)^n ≤ (n.factorial:ℝ) := by
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h := Real.pow_div_factorial_le_exp (n:ℝ) (show (0:ℝ) ≤ n by positivity) n
  have he : Real.exp (n:ℝ)=(Real.exp 1)^n := by simpa only [mul_one] using Real.exp_nat_mul 1 n
  rw [he] at h
  have h3 : (Real.exp 1)^n ≤ (3:ℝ)^n :=
    pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hh := (div_le_iff₀ hf).mp (h.trans h3)
  rw [div_pow]
  exact (div_le_iff₀ (by positivity : 0 < (3:ℝ)^n)).2 (by simpa only [mul_comm] using hh)

/-- Falling product of n factors ending at A, where n ≤ A. -/
lemma falling_lower_three (A n : ℕ) (hn : n ≤ A) :
    ((A:ℝ)/3)^n ≤ W n (A-n) := by
  by_cases hn0 : n=0
  · subst n
    simp [W]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
  have hprod : ((A:ℝ)/n)^n*(n.factorial:ℝ) ≤ W n (A-n) := by
    have he : ((A:ℝ)/n)^n*(n.factorial:ℝ)=
      ∏ u ∈ Finset.range n, ((A:ℝ)/n)*((u+1:ℕ):ℝ) := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]
      congr 1
      simpa [W] using (W_factorial n 0).symm
    rw [he]
    unfold W
    apply Finset.prod_le_prod
    · intro u _; positivity
    · intro u hu
      have h' : (u+1:ℕ) ≤ n := by simpa using Nat.succ_le_of_lt (Finset.mem_range.mp hu)
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hn').2
      have hcast : ((A-n+u+1:ℕ):ℝ)=(A:ℝ)-(n:ℝ)+(u:ℝ)+1 := by push_cast [Nat.cast_sub hn]; ring
      rw [hcast,Nat.cast_add,Nat.cast_one]
      have hA : (n:ℝ) ≤ A := by exact_mod_cast hn
      have hu' : (u:ℝ)+1 ≤ n := by exact_mod_cast h'
      nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hu')]
  calc
    _ = ((A:ℝ)/n)^n*((n:ℝ)/3)^n := by
      rw [←mul_pow]
      congr 1
      field_simp
    _ ≤ ((A:ℝ)/n)^n*(n.factorial:ℝ) := mul_le_mul_of_nonneg_left (factorial_lower_three n) (by positivity)
    _ ≤ _ := hprod
end
end AquilaConcreteWeights
end

/-! Development module AquilaUpperRatioBound. -/
section
namespace AquilaConcreteWeights
noncomputable section

lemma W_le_endpoint (n x : ℕ) (M : ℝ) (hM : (x+n:ℕ) ≤ M) : W n x ≤ M^n := by
  unfold W
  calc
    _ ≤ ∏ _u ∈ Finset.range n,M := by
      apply Finset.prod_le_prod
      · intro u _; positivity
      · intro u hu
        exact (show ((x+u+1:ℕ):ℝ) ≤ (x+n:ℕ) by exact_mod_cast (by have := Finset.mem_range.mp hu; omega : x+u+1 ≤ x+n)).trans hM
    _ = _ := by simp

lemma thirdRR_base_bounds (k j i p q r : ℕ)
    (hji : j < i) (hi : i ≤ k) (hjp : j ≤ p) (hpq : p < q) (hqi : q ≤ i)
    (hqr : q ≤ r) (hr : r ≤ k) :
    let A:=k-i+(i-j)/2
    let β:=p-j
    let γ:=r-q
    let m:=β+γ
    let X:=min (k:ℝ) (2*(A:ℝ)+1)
    W β (k-p)*W γ (k-r) ≤ X^m := by
  intro A β γ m X
  have hβ : k-p+β=k-j := by dsimp [β]; omega
  have hγ : k-r+γ=k-q := by dsimp [γ]; omega
  have hb : (k-p+β:ℕ) ≤ X := by
    rw [hβ]
    apply le_min
    · exact_mod_cast (by omega : k-j ≤ k)
    · have he : k-j ≤ 2*A+1 := by dsimp [A]; omega
      exact_mod_cast he
  have hg : (k-r+γ:ℕ) ≤ X := by
    rw [hγ]
    apply le_min
    · exact_mod_cast (by omega : k-q ≤ k)
    · have he : k-q ≤ 2*A+1 := by dsimp [A]; omega
      exact_mod_cast he
  have hX : 0 ≤ X := by
    unfold X
    positivity
  rw [pow_add]
  exact mul_le_mul (W_le_endpoint β (k-p) X hb) (W_le_endpoint γ (k-r) X hg) (W_pos _ _).le (pow_nonneg hX _)

/-- General factorial-ratio tail bound: R ≤ 9^(h+1) k^h. -/
theorem thirdRR_tail (k j i p q r : ℕ)
    (hji : j < i) (hi : i ≤ k) (hjp : j ≤ p) (hpq : p < q) (hqi : q ≤ i)
    (hqr : q ≤ r) (hr : r ≤ k) :
    let h:=i-q+(p-j)+(r-p)/2-(i-j)/2
    thirdRR k j i p q r ≤ (9:ℝ)^(h+1)*(k:ℝ)^h := by
  intro h
  let A:=k-i+(i-j)/2
  let β:=p-j
  let γ:=r-q
  let m:=β+γ
  let X:=min (k:ℝ) (2*(A:ℝ)+1)
  have hX : 0 ≤ X := by unfold X; positivity
  have hXk : X ≤ k := min_le_left _ _
  have hXA : X ≤ 2*(A:ℝ)+1 := min_le_right _ _
  have hb : W β (k-p)*W γ (k-r) ≤ X^m := thirdRR_base_bounds k j i p q r hji hi hjp hpq hqi hqr hr
  have he := thirdRR_rewrite k j i p q r hji hi hjp hpq hqi hqr hr
  change thirdRR k j i p q r=W β (k-p)*W γ (k-r)*(if m ≤ h then W (h-m) A else 1/W (m-h) (A-(m-h))) at he
  rw [he]
  have hh : k-r+(r-p)/2=A+h-m := by dsimp [A,h,m,β,γ]; omega
  have hm' : m ≤ 2*h+1 := by dsimp [m,β,γ,h]; omega
  by_cases hm : m ≤ h
  · rw [if_pos hm]
    have hA : A+(h-m) ≤ k := by dsimp [A,h,m,β,γ] at *; omega
    calc
      _ ≤ X^m*(k:ℝ)^(h-m) := mul_le_mul hb (W_le_endpoint _ _ _ (by exact_mod_cast hA)) (W_pos _ _).le (pow_nonneg hX _)
      _ ≤ (k:ℝ)^m*(k:ℝ)^(h-m) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hX hXk _) (by positivity)
      _ = (k:ℝ)^h := by rw [←pow_add,show m+(h-m)=h by omega]
      _ ≤ _ := by
        have h9 : (1:ℝ) ≤ 9^(h+1) := one_le_pow₀ (by norm_num)
        exact le_mul_of_one_le_left (by positivity) h9
  · rw [if_neg hm]
    let n:=m-h
    have hn : 0 < n := by dsimp [n]; omega
    have hnA : n ≤ A := by dsimp [A,h,m,β,γ,n] at *; omega
    have hn' : n ≤ h+1 := by dsimp [n]; omega
    have hA : 0 < (A:ℝ) := by exact_mod_cast (by omega : 0 < A)
    have hXA' : X ≤ 3*(A:ℝ) := by
      have h1 : (1:ℝ) ≤ A := by exact_mod_cast (by omega : 1 ≤ A)
      linarith
    have hmul : W β (k-p)*W γ (k-r) ≤ (k:ℝ)^h*(3*(A:ℝ))^n := by
      refine hb.trans ?_
      rw [show m=h+n by dsimp [n]; omega,pow_add]
      exact mul_le_mul (pow_le_pow_left₀ hX hXk _) (pow_le_pow_left₀ hX hXA' _) (pow_nonneg hX _) (by positivity)
    have hden := falling_lower_three A n hnA
    rw [mul_one_div]
    apply (div_le_iff₀ (W_pos _ _)).2
    calc
      _ ≤ (k:ℝ)^h*(3*(A:ℝ))^n := hmul
      _ = (9:ℝ)^n*(k:ℝ)^h*((A:ℝ)/3)^n := by
        calc
          _ = (k:ℝ)^h*(9*((A:ℝ)/3))^n := by congr 1; ring
          _ = _ := by rw [mul_pow]; ring
      _ ≤ (9:ℝ)^(h+1)*(k:ℝ)^h*W n (A-n) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn') (by positivity)) hden (by positivity) (by positivity)
end
end AquilaConcreteWeights
end

/-! Development module AquilaRatioOne. -/
section
namespace AquilaConcreteWeights
noncomputable section

lemma thirdRR_base_exact (k j i p q r : ℕ)
    (hji : j < i) (hi : i ≤ k) (hjp : j ≤ p) (hpq : p < q) (hqi : q ≤ i)
    (hqr : q ≤ r) (hr : r ≤ k) :
    let β:=p-j
    let γ:=r-q
    W β (k-p)*W γ (k-r) ≤ ((k-j:ℕ):ℝ)^(β+γ) := by
  intro β γ
  have hβ : k-p+β=k-j := by dsimp [β]; omega
  have hγ : k-r+γ=k-q := by dsimp [γ]; omega
  have hb : (k-p+β:ℕ) ≤ ((k-j:ℕ):ℝ) := by rw [hβ]
  have hg : (k-r+γ:ℕ) ≤ ((k-j:ℕ):ℝ) := by rw [hγ]; exact_mod_cast (by omega : k-q ≤ k-j)
  rw [pow_add]
  exact mul_le_mul (W_le_endpoint β (k-p) _ hb) (W_le_endpoint γ (k-r) _ hg) (W_pos _ _).le (by positivity)

/-- Special sharp ratio R ≤ 8k for the first non-leading shell h=1. -/
theorem thirdRR_one (k j i p q r : ℕ)
    (hji : j < i) (hi : i ≤ k) (hjp : j ≤ p) (hpq : p < q) (hqi : q ≤ i)
    (hqr : q ≤ r) (hr : r ≤ k) (hh : i-q+(p-j)+(r-p)/2-(i-j)/2=1) :
    thirdRR k j i p q r ≤ 8*(k:ℝ) := by
  let A:=k-i+(i-j)/2
  let β:=p-j
  let γ:=r-q
  let m:=β+γ
  let X:=((k-j:ℕ):ℝ)
  have hX : 0 ≤ X := by positivity
  have hXk : X ≤ k := by dsimp [X]; exact_mod_cast Nat.sub_le k j
  have hXA : X ≤ 2*(A:ℝ)+1 := by dsimp [X]; exact_mod_cast (by dsimp [A]; omega : k-j ≤ 2*A+1)
  have hb : W β (k-p)*W γ (k-r) ≤ X^m := thirdRR_base_exact k j i p q r hji hi hjp hpq hqi hqr hr
  have he := thirdRR_rewrite k j i p q r hji hi hjp hpq hqi hqr hr
  change thirdRR k j i p q r=W β (k-p)*W γ (k-r)*(if m ≤ (i-q+(p-j)+(r-p)/2-(i-j)/2) then _ else _) at he
  rw [hh] at he
  rw [he]
  have hAeq : k-r+(r-p)/2=A+1-m := by dsimp [A,m,β,γ] at *; omega
  have hm : m ≤ 3 := by dsimp [m,β,γ]; omega
  by_cases hm1 : m ≤ 1
  · rw [if_pos hm1]
    have hA : A+(1-m) ≤ k := by dsimp [A,m,β,γ] at *; omega
    calc
      _ ≤ X^m*(k:ℝ)^(1-m) := mul_le_mul hb (W_le_endpoint _ _ _ (by exact_mod_cast hA)) (W_pos _ _).le (pow_nonneg hX _)
      _ ≤ (k:ℝ)^m*(k:ℝ)^(1-m) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hX hXk _) (by positivity)
      _ = (k:ℝ) := by rw [←pow_add,show m+(1-m)=1 by omega,pow_one]
      _ ≤ _ := by nlinarith only [show 0 ≤ (k:ℝ) by positivity]
  · rw [if_neg hm1,mul_one_div]
    have hnA : m-1 ≤ A := by dsimp [m,β,γ,A] at *; omega
    have hA : 0 < (A:ℝ) := by exact_mod_cast (by omega : 0 < A)
    have hX3 : X ≤ 3*(A:ℝ) := by
      have h1 : (1:ℝ) ≤ A := by exact_mod_cast (by omega : 1 ≤ A)
      linarith
    apply (div_le_iff₀ (W_pos _ _)).2
    by_cases hm2 : m=2
    · have hd : W (m-1) (A-(m-1))=(A:ℝ) := by
        rw [hm2,show 2-1=1 by omega,show W 1 (A-1)=W 0 (A-1)*((A-1+0+1:ℕ):ℝ) from W_succ 0 _,show A-1+0+1=A by omega]
        simp [W]
      rw [hd]
      calc
        _ ≤ X^m := hb
        _ = X*X := by rw [hm2,pow_two]
        _ ≤ (k:ℝ)*(3*(A:ℝ)) := mul_le_mul hXk hX3 hX (by positivity)
        _ ≤ _ := by nlinarith
    · have hm3 : m=3 := by omega
      have hdE : (i-j)%2=0 := by
        dsimp [m,β,γ] at hm3
        omega
      have hX2 : X ≤ 2*(A:ℝ) := by dsimp [X]; exact_mod_cast (by dsimp [A]; omega : k-j ≤ 2*A)
      have hd : W (m-1) (A-(m-1))=((A-1:ℕ):ℝ)*(A:ℝ) := by
        rw [hm3,show 3-1=2 by omega,show W 2 (A-2)=W 1 (A-2)*((A-2+1+1:ℕ):ℝ) from W_succ 1 _,show W 1 (A-2)=W 0 (A-2)*((A-2+0+1:ℕ):ℝ) from W_succ 0 _,show A-2+1+1=A by omega,show A-2+0+1=A-1 by omega]
        simp [W]
      rw [hd]
      have hA2 : (2:ℝ) ≤ A := by exact_mod_cast (by omega : 2 ≤ A)
      have hAc : ((A-1:ℕ):ℝ)=(A:ℝ)-1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ A)
      calc
        _ ≤ X^m := hb
        _ = X*X^2 := by rw [hm3,pow_succ']
        _ ≤ (k:ℝ)*(2*(A:ℝ))^2 := mul_le_mul hXk (pow_le_pow_left₀ hX hX2 _) (by positivity) (by positivity)
        _ ≤ _ := by
          rw [hAc]
          nlinarith [mul_nonneg (by positivity : 0 ≤ (k:ℝ)*(A:ℝ)) (sub_nonneg.mpr hA2)]
end
end AquilaConcreteWeights
end

/-! Development module AquilaThirdAbs. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

lemma z_abs_le_k (k a p r : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) (hpr : p < r) (hr : r ≤ k) :
    |z k a p r| ≤ k := by
  unfold z
  split_ifs with h
  · subst r
    have hh := adjacent_sharp k a p hk ha
    have hδ:=delta_tiny k a hk ha
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    calc
      _ = |(AquilaIntervalWeights.ω k (raw k a) p (p+1)-1)+1| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  · exact zlong_abs k p r (by omega) hr

lemma z_odd_abs_le_two (k a p r : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) (hodd : (r-p)%2=1) :
    |z k a p r| ≤ 2 := by
  unfold z
  split_ifs with h
  · subst r
    have hh := adjacent_sharp k a p hk ha
    have hδ:=delta_tiny k a hk ha
    calc
      _ = |(AquilaIntervalWeights.ω k (raw k a) p (p+1)-1)+1| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  · simp [zlong,hodd]

private def tripleWeight (α β γ : ℕ) : ℝ :=
  (1+(α:ℝ))/((α.factorial:ℝ)*(β.factorial:ℝ)*(γ.factorial:ℝ))

lemma tripleWeight_nonneg (α β γ : ℕ) : 0 ≤ tripleWeight α β γ := by unfold tripleWeight; positivity

lemma choose_bound_k (k n u : ℕ) (hn : n ≤ k) :
    (n.choose u:ℝ) ≤ (k:ℝ)^u/(u.factorial:ℝ) := by
  refine (Nat.choose_le_pow_div (α:=ℝ) u n).trans ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _) (by positivity)

/-- Pointwise upper-tail bound after grouping binomial factors by shell index.
Constant B is 8 for h=1 or 9^(h+1) for h ≥ 2. -/
theorem third_normalized_abs (k a j i p q r : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a)
    (hji : j < i) (hi : i ≤ k) (hjp : j ≤ p) (hpq : p < q) (hqi : q ≤ i)
    (hqr : q ≤ r) (hr : r ≤ k) (B : ℝ) (hB : 0 ≤ B)
    (hRR : thirdRR k j i p q r ≤ B*(k:ℝ)^(i-q+(p-j)+(r-p)/2-(i-j)/2)) :
    |upperThirdTerm k a j i p q r/Lplus k a j i| ≤ 4*B*(k:ℝ)*δ k a^(i-q+(p-j)+(r-p)/2-(i-j)/2)*tripleWeight (i-q) (p-j) (r-q) := by
  let α:=i-q
  let β:=p-j
  let γ:=r-q
  let τ:=α+β+γ
  let h:=i-q+(p-j)+(r-p)/2-(i-j)/2
  have hka : k ≤ a := by
    have hh : k ≤ k^5 := by calc
      k = k^1 := by simp
      _ ≤ k^5 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have ha0 : 0 < a := by omega
  have ha' : (0:ℝ) < a := by exact_mod_cast ha0
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hr' : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hIR : (i:ℝ)/(r:ℝ) ≤ 1+(α:ℝ) := by
    apply (div_le_iff₀ hr').2
    have h1 : (i:ℝ) ≤ (r:ℝ)+(α:ℝ) := by exact_mod_cast (by dsimp [α]; omega : i ≤ r+α)
    have h2 : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    nlinarith [mul_nonneg (by positivity : 0 ≤ (α:ℝ)) (sub_nonneg.mpr h2)]
  have hI : (i.choose q:ℝ) ≤ (k:ℝ)^α/(α.factorial:ℝ) := by
    rw [←Nat.choose_symm hqi]
    exact choose_bound_k k i α hi
  have hP : (p.choose j:ℝ) ≤ (k:ℝ)^β/(β.factorial:ℝ) := by
    rw [←Nat.choose_symm hjp]
    exact choose_bound_k k p β (by omega)
  have hR : (r.choose q:ℝ) ≤ (k:ℝ)^γ/(γ.factorial:ℝ) := by
    rw [←Nat.choose_symm hqr]
    exact choose_bound_k k r γ hr
  have hτ : τ ≤ 2*h+1 := by dsimp [τ,α,β,γ,h]; omega
  have hzPow : (k:ℝ)^τ*|z k a p r| ≤ 2*(k:ℝ)^(2*h+1) := by
    by_cases ht : τ ≤ 2*h
    · have hz:=z_abs_le_k k a p r hk ha (by omega) hr
      refine (mul_le_mul (pow_le_pow_right₀ hk1 ht) hz (abs_nonneg _) (by positivity)).trans ?_
      rw [pow_succ]
      nlinarith [mul_nonneg (pow_nonneg hk'.le (2*h)) hk'.le]
    · have he : τ=2*h+1 := by omega
      have ho : (r-p)%2=1 := by dsimp [τ,α,β,γ,h] at *; omega
      rw [he]
      exact (mul_le_mul_of_nonneg_left (z_odd_abs_le_two k a p r hk ha ho) (by positivity)).trans_eq (mul_comm _ _)
  obtain ⟨hc1,hc2⟩:=correction_product_bound k a j i p q hk ha hji hi hpq.le hqi
  have hc0 : 0 ≤ R (a-j+i) a q*Dcor p (q-p) a := by linarith
  have hc : Dcor p (q-p) a*R (a-j+i) a q ≤ 2 := by
    have hx := x_le_delta k a hk
    have hd := delta_tiny k a hk ha
    rw [mul_comm]
    calc
      _ ≤ 1+5*(k:ℝ)^2/(a:ℝ) := hc2
      _ ≤ _ := by rw [mul_div_assoc]; linarith
  have ht := upper_third_term k a j i p q r ha0 hji hi hjp hpq hqi hqr hr
  dsimp at ht
  change upperThirdTerm k a j i p q r/Lplus k a j i =
      (-1:ℝ)^(q+j)*((i:ℝ)/(r:ℝ))*(i.choose q:ℝ)*(p.choose j:ℝ)*(r.choose q:ℝ)*
      thirdRR k j i p q r*z k a p r*Dcor p (q-p) a*R (a-j+i) a q/(a:ℝ)^h at ht
  rw [ht,abs_div,abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,
    abs_pow,abs_neg,abs_one,one_pow,one_mul]
  rw [abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)/r),abs_of_nonneg (by positivity : 0 ≤ (i.choose q:ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (p.choose j:ℝ)),abs_of_nonneg (by positivity : 0 ≤ (r.choose q:ℝ)),
    abs_of_pos (thirdRR_pos _ _ _ _ _ _),abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans (Dcor_lower p (q-p) a)),
    abs_of_pos (R_pos _ _ _),abs_of_nonneg (pow_nonneg ha'.le _)]
  have hbin : (i:ℝ)/(r:ℝ)*(i.choose q:ℝ)*(p.choose j:ℝ)*(r.choose q:ℝ) ≤ (k:ℝ)^τ*tripleWeight α β γ := by
    have hb := mul_le_mul (mul_le_mul (mul_le_mul hIR hI (by positivity) (by positivity)) hP (by positivity) (by positivity)) hR (by positivity) (by positivity)
    refine hb.trans_eq ?_
    unfold tripleWeight τ
    rw [pow_add,pow_add]
    ring
  change thirdRR k j i p q r ≤ B*(k:ℝ)^h at hRR
  have htw := tripleWeight_nonneg α β γ
  have hz0 : 0 ≤ |z k a p r| := abs_nonneg _
  calc
    _ = (((i:ℝ)/(r:ℝ)*(i.choose q:ℝ)*(p.choose j:ℝ)*(r.choose q:ℝ))*|z k a p r|)*
        thirdRR k j i p q r*(Dcor p (q-p) a*R (a-j+i) a q)/(a:ℝ)^h := by ring
    _ ≤ (((k:ℝ)^τ*tripleWeight α β γ)*|z k a p r|)*(B*(k:ℝ)^h)*2/(a:ℝ)^h := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hbin hz0) hRR (thirdRR_pos _ _ _ _ _ _).le (by positivity)) hc (by linarith [hc0]) (by positivity)
    _ = ((k:ℝ)^τ*|z k a p r|)*(tripleWeight α β γ*(B*(k:ℝ)^h)*2)/(a:ℝ)^h := by ring
    _ ≤ (2*(k:ℝ)^(2*h+1))*(tripleWeight α β γ*(B*(k:ℝ)^h)*2)/(a:ℝ)^h := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hzPow (by positivity)
    _ = _ := by
      unfold δ
      rw [div_pow,←pow_mul,show 3*h=2*h+h by omega,pow_add,pow_succ]
      ring
end
end AquilaConcreteWeights
end

/-! Development module AquilaVandermonde. -/
section
open BigOperators Polynomial
namespace AquilaVandermonde
variable {R : Type*} [CommRing R]

lemma vandermonde (N q : ℕ) : (N+q).choose q = ∑ l ∈ Finset.range (q+1), N.choose l * q.choose l := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro l hl
  have h : l ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  rw [Nat.choose_symm h]

lemma vandermonde_extended (N q i : ℕ) (hqi : q ≤ i) :
    (N+q).choose q = ∑ l ∈ Finset.range (i+1), N.choose l * q.choose l := by
  rw [vandermonde]
  have hsub : Finset.range (q+1) ⊆ Finset.range (i+1) := by
    intro l hl
    apply Finset.mem_range.mpr
    have h := Finset.mem_range.mp hl
    omega
  apply Finset.sum_subset hsub
  intro l hli hnl
  have h : q < l := by simpa using hnl
  simp [Nat.choose_eq_zero_of_lt h]

/-- A weighted binomial moment, valid over any commutative ring. -/
lemma weighted_moment (i l : ℕ) (hli : l ≤ i) (x y : R) :
    (∑ q ∈ Finset.range (i+1), (q.choose l:R)*(i.choose q:R)*x^q*y^(i-q)) =
       (i.choose l:R)*x^l*(x+y)^(i-l) := by
  classical
  have hsub : Finset.Ico l (i+1) ⊆ Finset.range (i+1) := by
    intro q hq; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hq).2
  rw [← Finset.sum_subset hsub (by
    intro q hq hn
    have hql : q < l := by have hi := Finset.mem_range.mp hq; simpa [Finset.mem_Ico,hi] using hn
    simp [Nat.choose_eq_zero_of_lt hql])]
  rw [Finset.sum_Ico_eq_sum_range]
  have hlen : i+1-l=i-l+1 := by omega
  rw [hlen]
  rw [add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hchoose := Nat.choose_mul (n:=i) (k:=l+r) (s:=l) (by omega)
  have he : ((l+r).choose l:R)*(i.choose (l+r):R)=(i.choose l:R)*((i-l).choose r:R) := by
    rw [mul_comm]
    have hc := congrArg (fun n : ℕ => (n:R)) (show i.choose (l+r)*(l+r).choose l=i.choose l*(i-l).choose r by simpa using hchoose)
    simpa only [Nat.cast_mul] using hc
  simp only [Nat.add_comm r l, he, pow_add, show i-(l+r)=i-l-r by omega]
  ring

/-- Change basis from ordinary powers to the binomial basis using the exact
 Vandermonde identity, the algebraic ingredient of Aquila §9.1. -/
theorem binomial_transform (i N : ℕ) (x y : R) :
    (∑ q ∈ Finset.range (i+1), (i.choose q:R)*((N+q).choose q:R)*x^q*y^(i-q)) =
     ∑ l ∈ Finset.range (i+1), (i.choose l:R)*(N.choose l:R)*x^l*(x+y)^(i-l) := by
  classical
  have step : (∑ q ∈ Finset.range (i+1), (i.choose q:R)*((N+q).choose q:R)*x^q*y^(i-q)) =
      ∑ q ∈ Finset.range (i+1), ∑ l ∈ Finset.range (i+1),
        (N.choose l:R)*((q.choose l:R)*(i.choose q:R)*x^q*y^(i-q)) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hqi : q ≤ i := by simpa using Finset.mem_range.mp hq
    rw [vandermonde_extended N q i hqi]
    push_cast
    rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [step,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  have hli : l ≤ i := by simpa using Finset.mem_range.mp hl
  rw [← Finset.mul_sum,weighted_moment i l hli]
  ring

/-- Polynomial form of the same identity, with no division by 1+X. -/
theorem polynomial_transform (i N : ℕ) :
    (∑ q ∈ Finset.range (i+1), (i.choose q:ℝ[X])*((N+q).choose q:ℝ[X])*(-X)^q*(1+X)^(i-q)) =
    ∑ l ∈ Finset.range (i+1), (i.choose l:ℝ[X])*(N.choose l:ℝ[X])*(-X)^l := by
  rw [binomial_transform]
  have he : -(X:ℝ[X])+(1+X)=1 := by ring
  simp [he]

end AquilaVandermonde
end

/-! Development module AquilaTripleSum. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

lemma choose_factorial_div (n r : ℕ) (hr : r ≤ n) :
    (n.choose r:ℝ)=(n.factorial:ℝ)/((r.factorial:ℝ)*((n-r).factorial:ℝ)) := by
  apply (eq_div_iff (by positivity)).2
  rw [←mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr

lemma inv_factorial_binomial_sum (n : ℕ) :
    (∑ b ∈ Finset.range (n+1),1/((b.factorial:ℝ)*((n-b).factorial:ℝ)))=
      (2:ℝ)^n/(n.factorial:ℝ) := by
  have he : ∀ b ∈ Finset.range (n+1),1/((b.factorial:ℝ)*((n-b).factorial:ℝ))=
      (n.choose b:ℝ)/(n.factorial:ℝ) := by
    intro b hb
    rw [choose_factorial_div n b (Nat.le_of_lt_succ (Finset.mem_range.mp hb))]
    field_simp
  rw [Finset.sum_congr rfl he]
  simp_rw [div_eq_mul_inv]
  rw [←Finset.sum_mul]
  congr 1
  exact_mod_cast Nat.sum_range_choose n

private def tripleSum (n : ℕ) : ℝ :=
  ∑ α ∈ Finset.range (n+1),∑ β ∈ Finset.range (n-α+1),tripleWeight α β (n-α-β)

lemma tripleSum_binomial (n : ℕ) :
    tripleSum n=(∑ α ∈ Finset.range (n+1),(1+(α:ℝ))*(n.choose α:ℝ)*(2:ℝ)^(n-α))/(n.factorial:ℝ) := by
  unfold tripleSum
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro α hα
  have hle : α ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hα)
  calc
    _ = ((1+(α:ℝ))/(α.factorial:ℝ))*(∑ β ∈ Finset.range (n-α+1),
        1/((β.factorial:ℝ)*((n-α-β).factorial:ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro β _
      unfold tripleWeight
      ring
    _ = _ := by rw [inv_factorial_binomial_sum,choose_factorial_div n α hle]; field_simp

theorem tripleSum_formula (n : ℕ) :
    tripleSum n=(1+(n:ℝ)/3)*(3:ℝ)^n/(n.factorial:ℝ) := by
  by_cases h : n=0
  · subst n; norm_num [tripleSum,tripleWeight]
  rw [tripleSum_binomial]
  have h1 : 1 ≤ n := Nat.pos_of_ne_zero h
  have he0 : (∑ α ∈ Finset.range (n+1),(n.choose α:ℝ)*(2:ℝ)^(n-α))=(3:ℝ)^n := by
    have hh := add_pow (1:ℝ) 2 n
    simp only [one_pow,one_mul] at hh
    norm_num at hh
    simpa only [mul_comm] using hh.symm
  have he1 : (∑ α ∈ Finset.range (n+1),(α:ℝ)*(n.choose α:ℝ)*(2:ℝ)^(n-α))=(n:ℝ)*(3:ℝ)^(n-1) := by
    have hh := AquilaVandermonde.weighted_moment n 1 h1 (1:ℝ) 2
    simp only [Nat.choose_one_right,one_pow,mul_one] at hh
    norm_num at hh
    exact hh
  have he : (∑ α ∈ Finset.range (n+1),(1+(α:ℝ))*(n.choose α:ℝ)*(2:ℝ)^(n-α))=
      (∑ α ∈ Finset.range (n+1),(n.choose α:ℝ)*(2:ℝ)^(n-α))+
      ∑ α ∈ Finset.range (n+1),(α:ℝ)*(n.choose α:ℝ)*(2:ℝ)^(n-α) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intros; ring
  rw [he,he0,he1]
  rw [show (3:ℝ)^n=3^(n-1)*3 by conv_lhs => rw [show n=n-1+1 by omega,pow_succ]]
  ring

lemma tripleSum_decreasing (n : ℕ) (hn : 3 ≤ n) :
    tripleSum (n+1) ≤ tripleSum n := by
  rw [tripleSum_formula,tripleSum_formula,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  have hp : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  apply (div_le_div_iff₀ (by positivity) hp).2
  push_cast
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have he : (1+((n:ℝ)+1)/3)*3 ≤ (1+(n:ℝ)/3)*((n:ℝ)+1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by positivity : 0 ≤ (n:ℝ))]
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (by positivity : 0 ≤ (3:ℝ)^n*(n.factorial:ℝ))]

theorem tripleSum_le_nine (n : ℕ) : tripleSum n ≤ 9 := by
  induction n with
  | zero => norm_num [tripleSum_formula]
  | succ n ih =>
    by_cases hn : 3 ≤ n
    · exact (tripleSum_decreasing n hn).trans ih
    · have : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num [tripleSum_formula,Nat.factorial]
end
end AquilaConcreteWeights
end

/-! Development module AquilaUpperShells. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

private def Valid (k j i p r q : ℕ) : Prop := j ≤ p ∧ p < q ∧ q ≤ i ∧ q ≤ r ∧ r ≤ k
private instance (k j i p r q : ℕ) : Decidable (Valid k j i p r q) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

private def S (k j i : ℕ) : Finset (ℕ×ℕ×ℕ) :=
  (Finset.range (k+1) ×ˢ (Finset.range (k+1) ×ˢ Finset.range (k+1))).filter
    (fun x=>Valid k j i x.1 x.2.1 x.2.2)

private def ShellValid (k j i τ α β : ℕ) : Prop :=
  α+β ≤ τ ∧ α ≤ i ∧ Valid k j i (j+β) (i-α+(τ-α-β)) (i-α)
private instance (k j i τ α β : ℕ) : Decidable (ShellValid k j i τ α β) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private def U (k j i : ℕ) : Finset (ℕ×ℕ×ℕ) :=
  (Finset.range (2*k+1) ×ˢ (Finset.range (2*k+1) ×ˢ Finset.range (2*k+1))).filter
    (fun x=>ShellValid k j i x.1 x.2.1 x.2.2)

private def shellTerm (k a j i τ α β : ℕ) : ℝ :=
  if ShellValid k j i τ α β then
    upperThirdTerm k a j i (j+β) (i-α) (i-α+(τ-α-β))/Lplus k a j i else 0

private def shellSum (k a j i τ : ℕ) : ℝ :=
  ∑ α ∈ Finset.range (τ+1),∑ β ∈ Finset.range (τ-α+1),shellTerm k a j i τ α β

lemma third_normalized_flat (k a j i : ℕ) (hi : i ≤ k) :
    upperThird k a j i/Lplus k a j i =
      ∑ x ∈ S k j i,upperThirdTerm k a j i x.1 x.2.2 x.2.1/Lplus k a j i := by
  unfold upperThird S
  simp_rw [Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
  rw [Finset.sum_filter,Finset.sum_product]
  simp_rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro r hr
  have hqsub : Finset.Icc (p+1) r ⊆ Finset.range (k+1) := by
    intro q hq
    exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hq).2; have := Finset.mem_range.mp hr; omega)
  let f (q : ℕ) : ℝ := if Valid k j i p r q then upperThirdTerm k a j i p q r*(Lplus k a j i)⁻¹ else 0
  change _ = ∑ q ∈ Finset.range (k+1),f q
  rw [←Finset.sum_subset hqsub (f:=f) (by
    intro q hq hn
    have hnV : ¬Valid k j i p r q := by
      intro hv
      unfold Valid at hv
      exact hn (Finset.mem_Icc.mpr (by omega))
    simp [f,hnV])]
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨hpq,hqr⟩:=Finset.mem_Icc.mp hq
  have hrk := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  unfold f Valid upperThirdTerm
  by_cases hjp : j ≤ p
  · simp only [if_pos hjp,true_and]
    by_cases hqi : q ≤ i
    · simp [hjp,hqi,show p < q by omega,hqr,hrk,mul_assoc]
    · simp [hqi,t_zero a j i q (by omega)]
  · simp [hjp]

lemma S_to_U (k a j i : ℕ) (hji : j < i) (hi : i ≤ k) :
    (∑ x ∈ S k j i,upperThirdTerm k a j i x.1 x.2.2 x.2.1/Lplus k a j i)=
    ∑ y ∈ U k j i,upperThirdTerm k a j i (j+y.2.1*0+y.2.2) (i-y.2.1)
      (i-y.2.1+(y.1-y.2.1-y.2.2))/Lplus k a j i := by
  -- Map p,r,q to τ,α,β, recovering γ=τ-α-β.
  apply Finset.sum_bij (fun x _=>(i-x.2.2+(x.1-j)+(x.2.1-x.2.2),i-x.2.2,x.1-j))
  · intro x hx
    rcases x with ⟨p,r,q⟩
    obtain ⟨hx,hv⟩:=Finset.mem_filter.mp hx
    unfold Valid at hv
    dsimp at hv
    apply Finset.mem_filter.mpr
    constructor
    · simp only [Finset.mem_product,Finset.mem_range]
      omega
    · unfold ShellValid Valid
      dsimp
      omega
  · intro x hx y hy he
    rcases x with ⟨p,r,q⟩
    rcases y with ⟨p',r',q'⟩
    have hxv := (Finset.mem_filter.mp hx).2
    have hyv := (Finset.mem_filter.mp hy).2
    unfold Valid at hxv hyv
    dsimp at hxv hyv
    simp only [Prod.mk.injEq] at he ⊢
    omega
  · intro y hy
    rcases y with ⟨τ,α,β⟩
    have hv := (Finset.mem_filter.mp hy).2
    unfold ShellValid Valid at hv
    dsimp at hv
    refine ⟨(j+β,i-α+(τ-α-β),i-α),?_,?_⟩
    · apply Finset.mem_filter.mpr
      constructor
      · simp only [Finset.mem_product,Finset.mem_range]
        omega
      · unfold Valid
        exact hv.2.2
    · simp only [Prod.mk.injEq]
      omega
  · intro x hx
    rcases x with ⟨p,r,q⟩
    have hv := (Finset.mem_filter.mp hx).2
    unfold Valid at hv
    dsimp at hv
    dsimp
    rw [show j+(p-j)=p by omega,show i-(i-q)=q by omega,
      show i-q+(p-j)+(r-q)-(i-q)-(p-j)=r-q by omega,show q+(r-q)=r by omega]

lemma U_sum (k a j i : ℕ) :
    (∑ y ∈ U k j i,upperThirdTerm k a j i (j+y.2.1*0+y.2.2) (i-y.2.1)
      (i-y.2.1+(y.1-y.2.1-y.2.2))/Lplus k a j i)=
    ∑ τ ∈ Finset.range (2*k+1),shellSum k a j i τ := by
  unfold U
  rw [Finset.sum_filter,Finset.sum_product]
  simp_rw [Finset.sum_product,mul_zero,add_zero]
  change _=_
  unfold shellSum
  apply Finset.sum_congr rfl
  intro τ hτ
  have hτk := Finset.mem_range.mp hτ
  have hsub : Finset.range (τ+1) ⊆ Finset.range (2*k+1) := by
    intro α hα
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hα; omega)
  change (∑ α ∈ Finset.range (2*k+1),∑ β ∈ Finset.range (2*k+1),shellTerm k a j i τ α β)=_
  rw [←Finset.sum_subset hsub (f:=fun α=>∑ β ∈ Finset.range (2*k+1),shellTerm k a j i τ α β) (by
    intro α hα hn
    have hα' : τ < α := by have : ¬α < τ+1 := fun h=>hn (Finset.mem_range.mpr h); omega
    apply Finset.sum_eq_zero
    intro β _
    simp [shellTerm,ShellValid,show ¬α+β ≤ τ by omega])]
  apply Finset.sum_congr rfl
  intro α hα
  have hβsub : Finset.range (τ-α+1) ⊆ Finset.range (2*k+1) := by
    intro β hβ
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hβ; omega)
  symm
  apply Finset.sum_subset hβsub
  intro β hβ hn
  have hn' : τ-α < β := by have : ¬β < τ-α+1 := fun h=>hn (Finset.mem_range.mpr h); omega
  simp [shellTerm,ShellValid,show ¬α+β ≤ τ by omega]

theorem upper_third_shells (k a j i : ℕ) (hji : j < i) (hi : i ≤ k) :
    upperThird k a j i/Lplus k a j i=∑ τ ∈ Finset.range (2*k+1),shellSum k a j i τ := by
  rw [third_normalized_flat k a j i hi,S_to_U k a j i hji hi,U_sum]
end
end AquilaConcreteWeights
end

/-! Development module AquilaShellLeading. -/
section
namespace AquilaConcreteWeights
noncomputable section

lemma corr_plain (k a j i p q : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a)
    (hji : j < i) (hi : i ≤ k) (hpq : p ≤ q) (hqi : q ≤ i) :
    |Dcor p (q-p) a*R (a-j+i) a q-1| ≤ 12*δ k a := by
  obtain ⟨h1,h2⟩:=correction_product_bound k a j i p q hk ha hji hi hpq hqi
  have hx:=x_le_delta k a hk
  have hδ:=delta_nonneg k a
  rw [mul_comm,abs_of_nonneg (sub_nonneg.mpr h1)]
  rw [mul_div_assoc] at h2
  linarith

lemma corr_odd (k a j i p q r : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a)
    (hji : j < i) (hi : i ≤ k) (hpq : p < q) (hqi : q ≤ i) (hqr : q ≤ r)
    (hodd : (r-p)%2=1) :
    |z k a p r*Dcor p (q-p) a*R (a-j+i) a q-1| ≤ 12*δ k a := by
  unfold z
  split_ifs with h
  · subst r
    have he := adjacent_correction_bound k a j i p q p hk ha hji hi hpq.le hqi
    rw [show AquilaIntervalWeights.ω k (raw k a) p (p+1)*Dcor p (q-p) a*R (a-j+i) a q-1=
      R (a-j+i) a q*Dcor p (q-p) a*AquilaIntervalWeights.ω k (raw k a) p (p+1)-1 by ring]
    exact he
  · simp only [zlong,if_pos hodd,one_mul]
    exact corr_plain k a j i p q hk ha hji hi hpq.le hqi

lemma leading_error (k a : ℕ) (c f : ℝ) (hc : |c| ≤ 2*(k:ℝ)) (hf : |f-1| ≤ 12*δ k a) :
    c*f ≤ c+24*(k:ℝ)*δ k a := by
  have he : |c*(f-1)| ≤ 24*(k:ℝ)*δ k a := by
    rw [abs_mul]
    exact (mul_le_mul hc hf (abs_nonneg _) (by positivity)).trans_eq (by ring)
  linarith [(abs_le.mp he).2]

lemma shell0 (k a j i : ℕ) (hji : j < i) (hi : i ≤ k) :
    shellSum k a j i 0=upperThirdTerm k a j i j i i/Lplus k a j i := by
  unfold shellSum shellTerm
  simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,Nat.zero_sub,Nat.sub_zero,add_zero]
  rw [if_pos (by unfold ShellValid Valid; omega)]

lemma shell1_even (k a j i : ℕ) (hji : j < i) (hi : i ≤ k) (hev : (i-j)%2=0) :
    shellSum k a j i 1 =
      (if i < k then upperThirdTerm k a j i j i (i+1)/Lplus k a j i else 0)+
      upperThirdTerm k a j i (j+1) i i/Lplus k a j i+
      upperThirdTerm k a j i j (i-1) (i-1)/Lplus k a j i := by
  unfold shellSum
  rw [show 1+1=2 by omega,Finset.sum_range_succ,Finset.range_one,Finset.sum_singleton]
  simp only [Nat.sub_zero,Nat.sub_self,zero_add,show 1+1=2 by omega,Finset.range_one,Finset.sum_singleton]
  rw [Finset.sum_range_succ,Finset.range_one,Finset.sum_singleton]
  unfold shellTerm
  have h0 : ShellValid k j i 1 0 0 ↔ i < k := by unfold ShellValid Valid; omega
  have h1 : ShellValid k j i 1 0 1 := by unfold ShellValid Valid; omega
  have h2 : ShellValid k j i 1 1 0 := by unfold ShellValid Valid; omega
  rw [if_pos h1,if_pos h2]
  simp only [Nat.sub_zero,Nat.sub_self,zero_add,add_zero,h0]

lemma odd_leading_shell (k a j i : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) (hji : j < i) (hi : i ≤ k)
    (hodd : (i-j)%2=1) :
    shellSum k a j i 0 ≤ -1+12*δ k a := by
  have ha0 : 0 < a := by
    have hh : 0 < 4096*k^5 := by positivity
    exact hh.trans_le ha
  rw [shell0 k a j i hji hi,upper_odd_leading_exact k a j i ha0 hji hi hodd]
  have he := corr_odd k a j i j i i hk ha hji hi hji le_rfl le_rfl hodd
  linarith [(abs_le.mp he).1]

theorem even_leading_shells (k a j i : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) (hji : j < i) (hi : i ≤ k)
    (hev : (i-j)%2=0) :
    shellSum k a j i 0+shellSum k a j i 1 ≤ -b k ((i-j)/2) i+96*(k:ℝ)*δ k a := by
  have ha0 : 0 < a := by
    have hh : 0 < 4096*k^5 := by positivity
    exact hh.trans_le ha
  let s:=(i-j)/2
  let A:=k-i+s
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hsi : 2*s ≤ i := by dsimp [s]; omega
  have hki : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hA : 0 < (A:ℝ) := by exact_mod_cast (by dsimp [A]; omega : 0 < A)
  have hip : 2 ≤ i := by omega
  have hii : 0 < ((i-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < i-1)
  have h0b : |b k s i-(j:ℝ)| ≤ 2*(k:ℝ) := by
    have hh := b_bounds k s i hs hsi hi
    have hb0 : 0 ≤ b k s i := (by positivity : 0 ≤ 1/(2*(k:ℝ))).trans hh.1
    have hjk : (j:ℝ) ≤ k := by exact_mod_cast (by omega : j ≤ k)
    apply abs_le.mpr
    constructor <;> linarith
  have h1b : |-((i:ℝ)^2/((i-1:ℕ):ℝ))| ≤ 2*(k:ℝ) := by
    rw [abs_neg,abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hii).2
    have h1 : (i:ℝ) ≤ k := by exact_mod_cast hi
    have h2 : (2:ℝ) ≤ i := by exact_mod_cast hip
    rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by positivity : 0 ≤ (i:ℝ)),mul_nonneg hki.le (sub_nonneg.mpr h2)]
  have h2b : |((j:ℝ)+1)*((k-j:ℕ):ℝ)/(A:ℝ)| ≤ 2*(k:ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hA).2
    have h1 : (j:ℝ)+1 ≤ k := by exact_mod_cast (by omega : j+1 ≤ k)
    have h2 : ((k-j:ℕ):ℝ) ≤ 2*(A:ℝ) := by exact_mod_cast (by dsimp [A,s]; omega : k-j ≤ 2*A)
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by positivity : 0 ≤ ((k-j:ℕ):ℝ)),mul_nonneg hki.le (sub_nonneg.mpr h2)]
  have h3b : |(i:ℝ)*((k-i:ℕ):ℝ)/(A:ℝ)| ≤ 2*(k:ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hA).2
    have h1 : (i:ℝ) ≤ k := by exact_mod_cast hi
    have h2 : ((k-i:ℕ):ℝ) ≤ (A:ℝ) := by exact_mod_cast (by dsimp [A]; omega : k-i ≤ A)
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by positivity : 0 ≤ ((k-i:ℕ):ℝ)),mul_nonneg hki.le (sub_nonneg.mpr h2)]
  have h0 := leading_error k a _ _ h0b (corr_plain k a j i j i hk ha hji hi hji.le le_rfl)
  have h1 := leading_error k a _ _ h1b (corr_odd k a j i j (i-1) (i-1) hk ha hji hi (by omega) (by omega) le_rfl (by omega))
  have h2 := leading_error k a _ _ h2b (corr_odd k a j i (j+1) i i hk ha hji hi (by omega) le_rfl le_rfl (by omega))
  have h3 : (if i < k then upperThirdTerm k a j i j i (i+1)/Lplus k a j i else 0) ≤ (i:ℝ)*((k-i:ℕ):ℝ)/(A:ℝ)+24*(k:ℝ)*δ k a := by
    split_ifs with hlt
    · rw [even_leading_001 k a j i ha0 hji hlt hev]
      have he:=leading_error k a _ _ h3b (corr_odd k a j i j i (i+1) hk ha hji hi hji le_rfl (by omega) (by omega))
      dsimp [A,s] at he ⊢
      convert he using 1 <;> ring
    · have hie : i=k := by omega
      subst i
      simp
      have hd := delta_nonneg k a
      positivity
  rw [shell0 k a j i hji hi,shell1_even k a j i hji hi hev,
    even_leading_000 k a j i ha0 hji hi hev,
    even_leading_100 k a j i ha0 hji hi hev,
    even_leading_010 k a j i ha0 hji hi hev]
  have hkc : ((k-j:ℕ):ℝ)=((k-i:ℕ):ℝ)+2*(s:ℝ) := by exact_mod_cast (by dsimp [s]; omega : k-j=k-i+2*s)
  have hAs : (A:ℝ)=((k-i:ℕ):ℝ)+(s:ℝ) := by dsimp [A]; push_cast; rfl
  have hii' : ((i-1:ℕ):ℝ)=(i:ℝ)-1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ i)
  have hden : ((k-i:ℕ):ℝ)+(s:ℝ) ≠ 0 := by rw [←hAs]; exact hA.ne'
  have hbeq : b k s i=1/2*(1/((i:ℝ)-1)+(s:ℝ)*(2*(s:ℝ)-1)/(((k-i:ℕ):ℝ)+(s:ℝ))) := by
    unfold b
    rw [hii']
    change _ = _
    rw [←hAs]
  have hc := even_leading_cancellation (i:ℝ) (j:ℝ) (s:ℝ) ((k-i:ℕ):ℝ) (b k s i)
    (by exact_mod_cast (by dsimp [s]; omega : i=j+2*s))
    (by rw [←hii']; exact hii.ne')
    hden hbeq
  rw [←hii',←hAs,←hkc] at hc
  dsimp [A,s] at h0 h1 h2 h3 hc ⊢
  nlinarith only [h0,h1,h2,h3,hc]
end
end AquilaConcreteWeights
end

/-! Development module AquilaUpperEnvelope. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

private def shellHeight (j i τ : ℕ) : ℕ := ((i-j)+τ)/2-(i-j)/2

private def envelope (k a h : ℕ) : ℝ :=
  if h=0 then 0 else if h=1 then 288*(k:ℝ)*δ k a else
  36*9^(h+1)*(k:ℝ)*δ k a^h

lemma envelope_nonneg (k a h : ℕ) : 0 ≤ envelope k a h := by
  have hd := delta_nonneg k a
  unfold envelope
  split_ifs <;> positivity

lemma shellHeight_parity (j i τ : ℕ) (hji : j ≤ i) :
    shellHeight j i τ=(τ+(i-j)%2)/2 := by
  unfold shellHeight
  omega

lemma pair_sum_height (f : ℕ→ℝ) (n : ℕ) :
    (∑ τ ∈ Finset.range (2*n),f (τ/2))=2*(∑ h ∈ Finset.range n,f h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ,
      show (2*n)/2=n by omega,show (2*n+1)/2=n by omega]
    ring

lemma pair_sum_height_shifted (f : ℕ→ℝ) (n : ℕ) :
    (∑ τ ∈ Finset.range (2*n+1),f ((τ+1)/2))=f 0+2*(∑ h ∈ Finset.range n,f (h+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ,show (2*n+1+1)/2=n+1 by omega,show (2*n+1+1+1)/2=n+1 by omega]
    ring

lemma geom_sum_le (y : ℝ) (hy : 0 ≤ y) (hy1 : y < 1) (n : ℕ) :
    (∑ h ∈ Finset.range n,y^h) ≤ 1/(1-y) := by
  have hh : (1-y)*(∑ h ∈ Finset.range n,y^h)=1-y^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,mul_add,ih,pow_succ]; ring
  apply (le_div_iff₀ (sub_pos.mpr hy1)).2
  rw [mul_comm,hh]
  exact sub_le_self _ (pow_nonneg hy _)

lemma envelope_sum (k a : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) (n : ℕ) :
    (∑ h ∈ Finset.range n,envelope k a h) ≤ 290*(k:ℝ)*δ k a := by
  have hd0 := delta_nonneg k a
  have hd := delta_tiny k a hk ha
  have hK : 0 ≤ (k:ℝ) := by positivity
  have h9 : 9*δ k a < 1 := by linarith
  have h9n : 0 ≤ 9*δ k a := by positivity
  have htail (m : ℕ) : (∑ h ∈ Finset.range m,envelope k a (h+2)) ≤ 2*(k:ℝ)*δ k a := by
    have he (h : ℕ) : envelope k a (h+2)=324*(k:ℝ)*(9*δ k a)^2*(9*δ k a)^h := by
      unfold envelope
      rw [if_neg (by omega : h+2 ≠ 0),if_neg (by omega : h+2 ≠ 1)]
      rw [mul_pow,mul_pow,pow_add (9:ℝ) (h+2) 1,pow_add (9:ℝ) h 2,
        pow_add (δ k a) h 2]
      ring
    simp_rw [he]
    rw [←Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (geom_sum_le _ h9n h9 m) (by positivity)).trans ?_
    rw [←mul_div_assoc,mul_one]
    apply (div_le_iff₀ (by linarith : 0 < 1-9*δ k a)).2
    have hh : (26244:ℝ)*δ k a ≤ 2*(1-9*δ k a) := by linarith
    nlinarith [mul_nonneg (mul_nonneg hK hd0) (sub_nonneg.mpr hh)]
  cases n with
  | zero => simp; positivity
  | succ n =>
    cases n with
    | zero => norm_num [envelope]; positivity
    | succ n =>
      rw [Finset.sum_range_succ',Finset.sum_range_succ']
      simp only [envelope,if_pos rfl]
      -- keep envelope opaque on the variable tail
      change (∑ h ∈ Finset.range n,envelope k a (h+2))+288*(k:ℝ)*δ k a+0 ≤ _
      linarith only [htail n]

theorem envelope_total (k a j i : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) (hji : j ≤ i) :
    (∑ τ ∈ Finset.range (2*k+1),envelope k a (shellHeight j i τ)) ≤ 580*(k:ℝ)*δ k a := by
  simp_rw [shellHeight_parity j i _ hji]
  by_cases hpar : (i-j)%2=0
  · simp only [hpar,add_zero]
    have hsub : Finset.range (2*k+1) ⊆ Finset.range (2*(k+1)) := by
      intro τ hτ
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hτ; omega)
    calc
      _ ≤ ∑ τ ∈ Finset.range (2*(k+1)),envelope k a (τ/2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun τ _ _=>envelope_nonneg _ _ _)
      _ = 2*(∑ h ∈ Finset.range (k+1),envelope k a h) := pair_sum_height _ _
      _ ≤ _ := by linarith only [envelope_sum k a hk ha (k+1)]
  · have hp : (i-j)%2=1 := by omega
    rw [hp,pair_sum_height_shifted]
    have he : envelope k a 0=0 := by simp [envelope]
    rw [he,zero_add]
    have hshift : (∑ h ∈ Finset.range k,envelope k a (h+1))=
      ∑ h ∈ Finset.range (k+1),envelope k a h := by
      rw [Finset.sum_range_succ',he,add_zero]
    rw [hshift]
    linarith only [envelope_sum k a hk ha (k+1)]
end
end AquilaConcreteWeights
end

/-! Development module AquilaUpperShellBounds. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

lemma shellTerm_abs_bound (k a j i τ α β : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a)
    (hji : j < i) (hi : i ≤ k) (hh : 0 < shellHeight j i τ)
    (hαβ : α+β ≤ τ) :
    |shellTerm k a j i τ α β| ≤ 4*(if shellHeight j i τ=1 then 8 else 9^(shellHeight j i τ+1))*(k:ℝ)*
        δ k a^shellHeight j i τ*tripleWeight α β (τ-α-β) := by
  let h:=shellHeight j i τ
  let B : ℝ := if h=1 then 8 else 9^(h+1)
  have hB : 0 ≤ B := by unfold B; split_ifs <;> positivity
  have hd:=delta_nonneg k a
  have hw:=tripleWeight_nonneg α β (τ-α-β)
  change _ ≤ 4*B*(k:ℝ)*δ k a^h*tripleWeight α β (τ-α-β)
  unfold shellTerm
  split_ifs with hs
  · unfold ShellValid Valid at hs
    let p:=j+β
    let q:=i-α
    let r:=i-α+(τ-α-β)
    have hpq : p < q := by dsimp [p,q]; omega
    have hqi : q ≤ i := by dsimp [q]; omega
    have hqr : q ≤ r := by dsimp [q,r]; omega
    have hr : r ≤ k := by dsimp [r]; omega
    have hjp : j ≤ p := by dsimp [p]; omega
    have hh' : i-q+(p-j)+(r-p)/2-(i-j)/2=h := by dsimp [p,q,r,h,shellHeight] at *; omega
    have hratio : thirdRR k j i p q r ≤ B*(k:ℝ)^h := by
      unfold B
      split_ifs with he
      · have ht:=thirdRR_one k j i p q r hji hi hjp hpq hqi hqr hr (hh'.trans he)
        simpa only [he,pow_one] using ht
      · simpa only [hh'] using thirdRR_tail k j i p q r hji hi hjp hpq hqi hqr hr
    have he := third_normalized_abs k a j i p q r hk ha hji hi hjp hpq hqi hqr hr B hB (by simpa only [hh'] using hratio)
    rw [hh',show i-q=α by dsimp [q]; omega,show p-j=β by dsimp [p]; omega,show r-q=τ-α-β by dsimp [r,q]; omega] at he
    exact he
  · rw [abs_zero]
    positivity

lemma shellSum_tail_abs (k a j i τ : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a)
    (hji : j < i) (hi : i ≤ k) (hh : 0 < shellHeight j i τ) :
    |shellSum k a j i τ| ≤ envelope k a (shellHeight j i τ) := by
  let h:=shellHeight j i τ
  let B : ℝ:=if h=1 then 8 else 9^(h+1)
  have hB : 0 ≤ B := by unfold B; split_ifs <;> positivity
  have hd:=delta_nonneg k a
  let C := 4*B*(k:ℝ)*δ k a^h
  have hC : 0 ≤ C := by unfold C; positivity
  unfold shellSum
  calc
    _ ≤ ∑ α ∈ Finset.range (τ+1),|∑ β ∈ Finset.range (τ-α+1),shellTerm k a j i τ α β| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α ∈ Finset.range (τ+1),∑ β ∈ Finset.range (τ-α+1),C*tripleWeight α β (τ-α-β) := by
      apply Finset.sum_le_sum
      intro α hα
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro β hβ
      exact shellTerm_abs_bound k a j i τ α β hk ha hji hi hh (by
        have h1:=Finset.mem_range.mp hα
        have h2:=Finset.mem_range.mp hβ
        omega)
    _ = C*tripleSum τ := by unfold tripleSum; simp_rw [Finset.mul_sum]
    _ ≤ C*9 := mul_le_mul_of_nonneg_left (tripleSum_le_nine τ) hC
    _ = _ := by
      unfold C B envelope
      rw [if_neg (by omega : h ≠ 0)]
      split_ifs with he <;> simp [h,he] <;> ring

theorem upper_tail_total (k a j i : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) (hji : j < i) (hi : i ≤ k) :
    (∑ τ ∈ Finset.range (2*k+1),if shellHeight j i τ=0 then 0 else shellSum k a j i τ) ≤ 580*(k:ℝ)*δ k a := by
  calc
    _ ≤ ∑ τ ∈ Finset.range (2*k+1),envelope k a (shellHeight j i τ) := by
      apply Finset.sum_le_sum
      intro τ _
      split_ifs with hh
      · exact envelope_nonneg _ _ _
      · exact (le_abs_self _).trans (shellSum_tail_abs k a j i τ hk ha hji hi (by omega))
    _ ≤ _ := envelope_total k a j i hk ha hji.le

lemma leading_sum_odd (k a j i : ℕ) (hji : j < i) (hi : i ≤ k) (hodd : (i-j)%2=1) :
    (∑ τ ∈ Finset.range (2*k+1),if shellHeight j i τ=0 then shellSum k a j i τ else 0)=shellSum k a j i 0 := by
  simp_rw [shellHeight_parity j i _ hji.le,hodd]
  rw [Finset.sum_eq_single 0]
  · norm_num
  · intro τ _ ht
    simp [show (τ+1)/2 ≠ 0 by omega]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

lemma leading_sum_even (k a j i : ℕ) (hji : j < i) (hi : i ≤ k) (hev : (i-j)%2=0) :
    (∑ τ ∈ Finset.range (2*k+1),if shellHeight j i τ=0 then shellSum k a j i τ else 0)=
      shellSum k a j i 0+shellSum k a j i 1 := by
  simp_rw [shellHeight_parity j i _ hji.le,hev,add_zero]
  rw [←Finset.sum_filter]
  have he : (Finset.range (2*k+1)).filter (fun τ=>τ/2=0)=Finset.range 2 := by
    ext τ; simp; omega
  rw [he,Finset.sum_range_succ,Finset.range_one,Finset.sum_singleton]
end
end AquilaConcreteWeights
end

/-! Development module AquilaUpperSign. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

theorem third_leading_total (k a j i : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) (hji : j < i) (hi : i ≤ k) :
    (∑ τ ∈ Finset.range (2*k+1),if shellHeight j i τ=0 then shellSum k a j i τ else 0) ≤ -1/(2*(k:ℝ))+96*(k:ℝ)*δ k a := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0:ℝ) < k := by positivity
  have hd := delta_nonneg k a
  by_cases hodd : (i-j)%2=1
  · rw [leading_sum_odd k a j i hji hi hodd]
    refine (odd_leading_shell k a j i hk ha hji hi hodd).trans ?_
    have hh : 1/(2*(k:ℝ)) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < 2*(k:ℝ))).2
      linarith
    rw [neg_div]
    exact add_le_add (neg_le_neg hh) (by nlinarith [mul_nonneg (sub_nonneg.mpr hk') hd])
  · have heven : (i-j)%2=0 := by omega
    rw [leading_sum_even k a j i hji hi heven]
    have hb := (b_bounds k ((i-j)/2) i (by omega) (by omega) hi).1
    rw [neg_div]
    exact (even_leading_shells k a j i hk ha hji hi heven).trans (add_le_add (neg_le_neg hb) le_rfl)

theorem upper_third_bound (k a j i : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) (hji : j < i) (hi : i ≤ k) :
    upperThird k a j i/Lplus k a j i ≤ -1/(2*(k:ℝ))+676*(k:ℝ)*δ k a := by
  rw [upper_third_shells k a j i hji hi]
  have he : (∑ τ ∈ Finset.range (2*k+1),shellSum k a j i τ)=
      (∑ τ ∈ Finset.range (2*k+1),if shellHeight j i τ=0 then shellSum k a j i τ else 0)+
      ∑ τ ∈ Finset.range (2*k+1),if shellHeight j i τ=0 then 0 else shellSum k a j i τ := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro τ _
    split_ifs <;> simp
  rw [he]
  linarith only [third_leading_total k a j i hk ha hji hi,upper_tail_total k a j i hk ha hji hi]

/-- Strict negativity for all above-diagonal coefficients, completing the
other half of Aquila Lemma 9.1 (purity, not uniqueness). -/
theorem H_upper_neg (k a j i : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a) (hji : j < i) (hi : i ≤ k) :
    AquilaIntervalCollect.H k (raw k a) (D k a) (t a) j i < 0 := by
  have ha0 : 0 < a := by
    have hh : 0 < 4096*k^5 := by positivity
    exact hh.trans_le ha
  have hLp := Lplus_pos k a j i ha0 hji
  have hlow := upper_low_order k a j i hk ha hji hi
  have hthird := upper_third_bound k a j i hk ha hji hi
  have hh : AquilaIntervalCollect.H k (raw k a) (D k a) (t a) j i/Lplus k a j i ≤ -1/(2*(k:ℝ))+724*(k:ℝ)*δ k a := by
    rw [H_upper_split k a j i hji hi,add_div]
    have hlow' := (div_le_div_of_nonneg_right (le_abs_self (upperFirst k a j i+upperSecond k a j i)) hLp.le).trans hlow
    linarith
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hδ := delta_le k a hk ha
  have hδ' : δ k a*(4096*(k:ℝ)^2) ≤ 1 := (le_div_iff₀ (by positivity)).mp hδ
  have hn : -1/(2*(k:ℝ))+724*(k:ℝ)*δ k a < 0 := by
    have hb : 724*(k:ℝ)*δ k a < 1/(2*(k:ℝ)) := by
      apply (lt_div_iff₀ (by positivity : 0 < 2*(k:ℝ))).2
      nlinarith [mul_nonneg (delta_nonneg k a) (sq_nonneg (k:ℝ))]
    rw [neg_div]
    linarith only [hb]
  exact (div_lt_iff₀ hLp).mp (hh.trans_lt hn) |>.trans_eq (zero_mul _)
end
end AquilaConcreteWeights
end

/-! Development module AquilaBelowTail. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

private def L (k a j i : ℕ) : ℝ :=
  W ((j-i)/2) (k-j)/((j:ℝ)*(a:ℝ)^((j-i)/2))
private def term (k a j i p : ℕ) : ℝ :=
  AquilaIntervalWeights.ω k (raw k a) p j/(j.choose p:ℝ)*t a j i p

lemma L_pos (k a j i : ℕ) (ha : 0 < a) (hij : i < j) : 0 < L k a j i := by
  unfold L
  exact div_pos (W_pos _ _) (mul_pos (by exact_mod_cast (by omega : 0 < j)) (pow_pos (by exact_mod_cast ha) _))

lemma below_tail_pointwise (k a j i p : ℕ) (ha : 0 < a) (hak : k ≤ a)
    (hij : i < j) (hj : j ≤ k) (hp : p ≤ i) (hgap : p+2 ≤ j) :
    let h := (j-p)/2-(j-i)/2
    |term k a j i p| ≤ L k a j i*(k:ℝ)*δ k a^h := by
  intro h
  let s:=(j-i)/2
  let α:=i-p
  have hx : s+h=(j-p)/2 := by dsimp [s,h]; omega
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hj' : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have ht0:=t_below_nonneg a j i p
  have ht:=t_below_le_choose a j i p hij (hj.trans hak)
  have hbin : (i.choose p:ℝ) ≤ (k:ℝ)^α := by
    rw [← Nat.choose_symm hp]
    exact_mod_cast (Nat.choose_le_pow i α).trans (Nat.pow_le_pow_left (by omega : i ≤ k) _)
  have hW:=W_extend k s h j (by rw [hx]; omega) hj
  have hF : W (s+h) (k-j)/((j:ℝ)*(a:ℝ)^(s+h)) ≤ 
      L k a j i*((k:ℝ)^h/(a:ℝ)^h) := by
    unfold L
    change _ ≤ (W s (k-j)/((j:ℝ)*(a:ℝ)^s))*((k:ℝ)^h/(a:ℝ)^h)
    rw [pow_add]
    calc
      _ ≤ (W s (k-j)*(k:ℝ)^h)/((j:ℝ)*((a:ℝ)^s*(a:ℝ)^h)) :=
        div_le_div_of_nonneg_right hW (by positivity)
      _ = _ := by ring
  have hFn : 0 ≤ W (s+h) (k-j)/((j:ℝ)*(a:ℝ)^(s+h)) := by
    exact div_nonneg (W_pos _ _).le (by positivity)
  have hLn : 0 ≤ L k a j i*((k:ℝ)^h/(a:ℝ)^h) :=
    mul_nonneg (L_pos k a j i ha hij).le (by positivity)
  unfold term
  rw [F_long k a p j hgap,←hx,abs_mul,abs_mul,abs_of_nonneg hFn,abs_of_nonneg ht0]
  have hb : W (s+h) (k-j)/((j:ℝ)*(a:ℝ)^(s+h))*|zlong k p j| *t a j i p ≤ 
      L k a j i*((k:ℝ)^h/(a:ℝ)^h)*|zlong k p j| *(k:ℝ)^α := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right hF (abs_nonneg _)) (ht.trans hbin) ht0 (mul_nonneg hLn (abs_nonneg _))
  refine hb.trans ?_
  by_cases hα : α ≤ 2*h
  · have hz := zlong_abs k p j hgap hj
    have hpow : (k:ℝ)^α ≤ (k:ℝ)^(2*h) := pow_le_pow_right₀ hk1 hα
    calc
      _ ≤ L k a j i*((k:ℝ)^h/(a:ℝ)^h)*(k:ℝ)*(k:ℝ)^(2*h) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hz hLn) hpow (by positivity) (mul_nonneg hLn hk'.le)
      _ = _ := by
        unfold δ
        rw [div_pow,←pow_mul,show 3*h=h+2*h by omega,pow_add]
        ring
  · have he : α=2*h+1 := by dsimp [α,h]; omega
    have hz : zlong k p j=1 := by
      unfold zlong
      rw [if_pos (by dsimp [α,h] at he; omega)]
    rw [hz,abs_one,mul_one,he,pow_add,pow_one]
    unfold δ
    rw [div_pow,←pow_mul,show 3*h=h+2*h by omega,pow_add]
    ring_nf
    exact le_rfl
end
end AquilaConcreteWeights
end

/-! Development module AquilaBelowLeading. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

lemma t_last_half (k a j i : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a)
    (hij : i < j) (hj : j ≤ k) : (1:ℝ)/2 ≤ t a j i i := by
  have hka : k ≤ a := by
    have hh : k ≤ k^5 := by calc
      k = k^1 := by simp
      _ ≤ k^5 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have ha0 : 0 < a := by omega
  have h := t_last_lower k a j i hij hj hka ha0
  have hhalf : (k:ℝ)^2/(a:ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ (by exact_mod_cast ha0 : 0 < (a:ℝ))).2
    have h1 : (k:ℝ)^2 ≤ (k:ℝ)^5 := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ k)) (by omega)
    have h2 : (4096:ℝ)*(k:ℝ)^5 ≤ a := by exact_mod_cast ha
    linarith
  linarith

lemma leading_odd (k a j i : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a)
    (hij : i < j) (hj : j ≤ k) (hodd : (j-i)%2=1) :
    L k a j i/(4*(k:ℝ)) ≤ term k a j i i := by
  have ht:=t_last_half k a j i hk ha hij hj
  have ha0 : 0 < a := by
    have h : 0 < 4096*k^5 := by positivity
    exact h.trans_le ha
  have hL := L_pos k a j i ha0 hij
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hK : (0:ℝ) < k := by positivity
  have hl : L k a j i/(4*(k:ℝ)) ≤ L k a j i/4 := by
    apply div_le_div_of_nonneg_left hL.le (by norm_num)
    linarith
  refine hl.trans ?_
  by_cases hadj : j=i+1
  · have hchoose : j.choose i=j := by
      rw [←Nat.choose_symm hij.le,show j-i=1 by omega,Nat.choose_one_right]
    have hLa : L k a j i=1/(j:ℝ) := by
      unfold L W
      rw [show (j-i)/2=0 by omega]
      simp
    unfold term
    rw [hchoose,hLa]
    have hw := adjacent_positive k a i hk ha
    rw [←hadj] at hw
    have hj' : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hm : (1:ℝ)/4 ≤ AquilaIntervalWeights.ω k (raw k a) i j*t a j i i := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr ht)]
    calc
      _ = (1/4:ℝ)/(j:ℝ) := by ring
      _ ≤ _/(j:ℝ) := div_le_div_of_nonneg_right hm hj'.le
      _ = _ := by ring
  · unfold term
    rw [F_long k a i j (by omega)]
    change L k a j i*zlong k i j*t a j i i ≥ L k a j i/4
    rw [show zlong k i j=1 by simp [zlong,hodd],mul_one]
    nlinarith [mul_nonneg hL.le (sub_nonneg.mpr ht)]

/-- Even-gap cancellation is exact up to a positive lower bound. -/
lemma leading_even (k a j i : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a)
    (hij : i < j) (hj : j ≤ k) (heven : (j-i)%2=0) :
    L k a j i/(4*(k:ℝ)) ≤ term k a j i i+(if i=0 then 0 else term k a j i (i-1)) := by
  have hka : k ≤ a := by
    have hh : k ≤ k^5 := by calc
      k = k^1 := by simp
      _ ≤ k^5 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have ha0 : 0 < a := by omega
  have hL:=L_pos k a j i ha0 hij
  have ht:=t_last_half k a j i hk ha hij hj
  have hs : 1 ≤ (j-i)/2 := by omega
  have hsr : 2*((j-i)/2) ≤ j := by omega
  have hb := (b_bounds k ((j-i)/2) j hs hsr hj).1
  have hK : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hleft : L k a j i/(4*(k:ℝ)) ≤ L k a j i*b k ((j-i)/2) j*t a j i i := by
    have hbn : 0 ≤ b k ((j-i)/2) j := (by positivity : 0 ≤ 1/(2*(k:ℝ))).trans hb
    have hh : (1/(2*(k:ℝ)))*(1/2) ≤ b k ((j-i)/2) j*t a j i i :=
      mul_le_mul hb ht (by norm_num) hbn
    calc
      _ = L k a j i*((1/(2*(k:ℝ)))*(1/2)) := by ring
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh hL.le
  refine hleft.trans ?_
  have hmain : term k a j i i=L k a j i*(b k ((j-i)/2) j-i)*t a j i i := by
    unfold term L
    rw [F_long k a i j (by omega),zlong,if_neg (by omega)]
  rw [hmain]
  by_cases hi : i=0
  · simp [hi]
  · rw [if_neg hi]
    have hprev : term k a j i (i-1)=L k a j i*t a j i (i-1) := by
      unfold term L
      rw [F_long k a (i-1) j (by omega),show (j-(i-1))/2=(j-i)/2 by omega,
        zlong,if_pos (by omega),mul_one]
    rw [hprev]
    have hT := t_previous_lower a j i (by omega) hij (hj.trans hka)
    nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hT)]
end
end AquilaConcreteWeights
end

/-! Development module AquilaBelowSign. -/
section
open BigOperators
namespace AquilaConcreteWeights
noncomputable section

lemma finite_reverse_sum (n : ℕ) (f : ℕ→ℝ) :
    (∑ p ∈ Finset.range n,f (n-1-p))=∑ p ∈ Finset.range n,f p := by
  apply Finset.sum_bij (fun p _=>n-1-p)
  · intro p hp
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega)
  · intro p hp q hq he
    have h1 := Finset.mem_range.mp hp
    have h2 := Finset.mem_range.mp hq
    omega
  · intro p hp
    have h1 := Finset.mem_range.mp hp
    exact ⟨n-1-p,Finset.mem_range.mpr (by omega),by omega⟩
  · intros; rfl

lemma below_tail_sum (k a j i n : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a)
    (hij : i < j) (hj : j ≤ k) (hni : n ≤ i)
    (hn : ∀ p : ℕ, p < n→(j-p)/2-(j-i)/2=(n-1-p+2)/2) :
    -(L k a j i/(16*(k:ℝ))) ≤ ∑ p ∈ Finset.range n,term k a j i p := by
  have hka : k ≤ a := by
    have hh : k ≤ k^5 := by calc
      k = k^1 := by simp
      _ ≤ k^5 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have ha0 : 0 < a := by omega
  have hL:=L_pos k a j i ha0 hij
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hδ0:=delta_nonneg k a
  have hδ1 : δ k a < 1 := by
    refine (delta_le k a hk ha).trans_lt ?_
    have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
    apply (div_lt_iff₀ (by positivity : 0 < (4096:ℝ)*(k:ℝ)^2)).2
    nlinarith
  have habs : |∑ p ∈ Finset.range n,term k a j i p| ≤ L k a j i/(16*(k:ℝ)) := by
    calc
      _ ≤ ∑ p ∈ Finset.range n,|term k a j i p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Finset.range n,L k a j i*(k:ℝ)*δ k a^((n-1-p+2)/2) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpn:=Finset.mem_range.mp hp
        rw [←hn p hpn]
        exact below_tail_pointwise k a j i p ha0 hka hij hj (by omega) (by omega)
      _ = L k a j i*(k:ℝ)*(∑ α ∈ Finset.range n, δ k a^((α+2)/2)) := by
        rw [←Finset.mul_sum]
        congr 1
        exact finite_reverse_sum n (fun α=>δ k a^((α+2)/2))
      _ ≤ L k a j i*(k:ℝ)*(2*δ k a/(1-δ k a)) :=
        mul_le_mul_of_nonneg_left (tail_series (δ k a) hδ0 hδ1 n) (mul_nonneg hL.le hk'.le)
      _ ≤ _ := by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (tail_small k a hk ha) hL.le).trans_eq (by ring)
  exact (abs_le.mp habs).1

/-- Strict negativity below the diagonal, the first of the two cases of
Lemma9.1. The leading even pair is treated by exact binomial ratio, not
an approximate floating-point estimate. -/
theorem H_below_neg (k a j i : ℕ) (hk : 2 ≤ k) (ha : 4096*k^5 ≤ a)
    (hij : i < j) (hj : j ≤ k) :
    AquilaIntervalCollect.H k (raw k a) (D k a) (t a) j i < 0 := by
  have ha0 : 0 < a := by
    have hh : 0 < 4096*k^5 := by positivity
    exact hh.trans_le ha
  have hL:=L_pos k a j i ha0 hij
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm : L k a j i/(16*(k:ℝ))< L k a j i/(4*(k:ℝ)) := by
    apply div_lt_div_of_pos_left hL (by positivity)
    linarith
  rw [H_below k a j i hij hj]
  apply neg_neg_of_pos
  change 0<∑ p ∈ Finset.range (i+1),term k a j i p
  by_cases hodd : (j-i)%2=1
  · rw [Finset.sum_range_succ]
    have hl:=leading_odd k a j i hk ha hij hj hodd
    have ht:=below_tail_sum k a j i i hk ha hij hj le_rfl (by intro p hp; omega)
    linarith
  · have heven : (j-i)%2=0 := by omega
    have hl := leading_even k a j i hk ha hij hj heven
    by_cases hi : i=0
    · subst i
      simp only [if_true,add_zero,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add] at hl ⊢
      exact (by positivity : 0 < L k a j 0/(4*(k:ℝ))).trans_le hl
    · rw [Finset.sum_range_succ,show i=i-1+1 by omega,Finset.sum_range_succ]
      rw [if_neg hi] at hl
      have ht:=below_tail_sum k a j i (i-1) hk ha hij hj (by omega) (by intro p hp; omega)
      -- The rewritten i is definitionally replaced by its predecessor plus one.
      rw [show i-1+1=i by omega] at *
      linarith
end
end AquilaConcreteWeights
end

/-! Development module AquilaTransformCoefficients. -/
section
open BigOperators Polynomial
namespace AquilaVandermonde

lemma coeff_signed_term (c : ℝ) (r n b : ℕ) :
    ((C c * (-X)^r * (1+X)^n : ℝ[X]).coeff b) =
      if r ≤ b then c*(-1:ℝ)^r*(n.choose (b-r):ℝ) else 0 := by
  have hneg : (-(X:ℝ[X]))^r = C ((-1:ℝ)^r)*X^r := by
    rw [neg_eq_neg_one_mul,mul_pow]
    simp
  have hterm : (C c * (-X)^r * (1+X)^n : ℝ[X]) = C (c*(-1:ℝ)^r)*(X^r*(1+X)^n) := by
    rw [hneg,C_mul]
    ring
  rw [hterm,coeff_C_mul,coeff_X_pow_mul']
  by_cases h : r ≤ b
  · simp [h,coeff_one_add_X_pow]
  · simp [h]

/-- The exact coefficient version of the basis change (Aquila equation 9.1
 before dividing by the row and column binomial normalizations). -/
theorem coefficient_transform (k i N b : ℕ) (hi : i ≤ k) :
    (∑ r ∈ Finset.range (i+1), if r ≤ b then
      (-1:ℝ)^r*(i.choose r:ℝ)*(N.choose r:ℝ)*((k-i).choose (b-r):ℝ) else 0) =
    ∑ q ∈ Finset.range (i+1), if q ≤ b then
      (-1:ℝ)^q*(i.choose q:ℝ)*((N+q).choose q:ℝ)*((k-q).choose (b-q):ℝ) else 0 := by
  classical
  calc
    _ = (((1+X)^(k-i) * ∑ r ∈ Finset.range (i+1),
          (i.choose r:ℝ[X])*(N.choose r:ℝ[X])*(-X)^r):ℝ[X]).coeff b := by
      rw [Finset.mul_sum,Polynomial.finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro r hr
      have he : ((1+X)^(k-i)*(i.choose r:ℝ[X])*(N.choose r:ℝ[X])*(-X)^r : ℝ[X]) =
          C ((i.choose r:ℝ)*(N.choose r:ℝ))*(-X)^r*(1+X)^(k-i) := by
        rw [C_mul]; simp only [C_eq_natCast]; ring
      rw [← mul_assoc,← mul_assoc,he,coeff_signed_term]
      split_ifs <;> ring
    _ = (((1+X)^(k-i) * ∑ q ∈ Finset.range (i+1),
          (i.choose q:ℝ[X])*((N+q).choose q:ℝ[X])*(-X)^q*(1+X)^(i-q)):ℝ[X]).coeff b := by
      rw [polynomial_transform]
    _ = _ := by
      rw [Finset.mul_sum,Polynomial.finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro q hq
      have hqi : q ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
      have hpow : (1+X:ℝ[X])^(k-i)*(1+X)^(i-q)=(1+X)^(k-q) := by
        rw [← pow_add,show k-i+(i-q)=k-q by omega]
      have he : ((1+X)^(k-i)*((i.choose q:ℝ[X])*((N+q).choose q:ℝ[X])*(-X)^q*(1+X)^(i-q)) : ℝ[X]) =
          C ((i.choose q:ℝ)*((N+q).choose q:ℝ))*(-X)^q*(1+X)^(k-q) := by
        rw [← hpow,C_mul]; simp only [C_eq_natCast]; ring
      rw [he,coeff_signed_term]
      split_ifs <;> ring
end AquilaVandermonde
end

/-! Development module AquilaBinomialInversionViaMoment. -/
section
open BigOperators Matrix
namespace AquilaBinomialInversionViaMoment

private def B (k : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  fun r q=> (-1:ℝ)^q.val*(r.val.choose q.val:ℝ)

theorem binomial_involution (k : ℕ) : B k*B k=1 := by
  classical
  ext r q
  rw [Matrix.mul_apply,Matrix.one_apply]
  let f (j : ℕ) : ℝ := (j.choose q.val:ℝ)*(r.val.choose j:ℝ)*(-1:ℝ)^j*1^(r.val-j)
  have he : (∑ j : Fin (k+1), B k r j * B k j q)=(-1:ℝ)^q.val*(∑ j ∈ Finset.range (r.val+1), f j) := by
    have hsub : Finset.range (r.val+1) ⊆ Finset.range (k+1) := by
      intro x hx
      apply Finset.mem_range.mpr
      have hx := Finset.mem_range.mp hx
      have hr := r.isLt
      omega
    have hh : (∑ j ∈ Finset.range (r.val+1), f j) = ∑ j ∈ Finset.range (k+1), f j := by
      apply Finset.sum_subset hsub
      intro j hj hn
      have hrj : r.val < j := by simpa using hn
      simp [f,Nat.choose_eq_zero_of_lt hrj]
    rw [hh,← Fin.sum_univ_eq_sum_range f (n:=k+1),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold f B
    simp only [one_pow,mul_one]
    ring
  rw [he]
  by_cases hqr : q.val ≤ r.val
  · have hmoment := AquilaVandermonde.weighted_moment r.val q.val hqr (-1:ℝ) 1
    change (∑ j ∈ Finset.range (r.val+1), f j) = (r.val.choose q.val:ℝ)*(-1:ℝ)^q.val*((-1:ℝ)+1)^(r.val-q.val) at hmoment
    rw [hmoment]
    by_cases h : r=q
    · subst q
      simp only [Nat.choose_self,Nat.cast_one,mul_one,one_mul,Nat.sub_self,pow_zero,if_true]
      rw [← mul_pow]
      norm_num
    · have hneq : r.val ≠ q.val := fun hv=>h (Fin.ext hv)
      have hd : r.val-q.val ≠ 0 := by omega
      simp [h,hd]
  · have hzero : (∑ j ∈ Finset.range (r.val+1), f j)=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hlt : j < q.val := by have := Finset.mem_range.mp hj; omega
      simp [f,Nat.choose_eq_zero_of_lt hlt]
    have hne : r ≠ q := by intro h; subst q; exact hqr (le_refl _)
    simp [hzero,hne]

/-- Conjugate the symmetric normalized contraction matrix by the involution. -/
theorem invert_symmetry {k : ℕ} (T Q : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (hQ : (T*Q*(B k)ᵀ)ᵀ=T*Q*(B k)ᵀ) : (B k*T*Q)ᵀ=B k*T*Q := by
  have hB := binomial_involution k
  have hBt : (B k)ᵀ*(B k)ᵀ=1 := by rw [← Matrix.transpose_mul,hB,Matrix.transpose_one]
  have he : B k*(T*Q*(B k)ᵀ)*(B k)ᵀ=B k*T*Q := by
    simp only [mul_assoc]
    rw [hBt,mul_one]
  calc
    (B k*T*Q)ᵀ = (B k*(T*Q*(B k)ᵀ)*(B k)ᵀ)ᵀ := by rw [he]
    _ = B k*(T*Q*(B k)ᵀ)ᵀ*(B k)ᵀ := by
      simp only [Matrix.transpose_mul,Matrix.transpose_transpose,mul_assoc]
    _ = B k*T*Q := by rw [hQ,he]
end AquilaBinomialInversionViaMoment
end

/-! Development module AquilaNormalizedTransform. -/
section
open BigOperators Matrix
namespace AquilaNormalizedTransform
noncomputable section

lemma choose_ratio (k b q : ℕ) (hb : b ≤ k) (hq : q ≤ b) :
    ((k-q).choose (b-q):ℝ)/(k.choose b:ℝ)=(b.choose q:ℝ)/(k.choose q:ℝ) := by
  have hB : (k.choose b:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hb).ne'
  have hQ : (k.choose q:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hq.trans hb)).ne'
  apply (div_eq_div_iff hB hQ).2
  exact_mod_cast (Nat.mul_comm _ _).trans ((Nat.choose_mul (n:=k) hq).symm.trans (Nat.mul_comm _ _))

private def V (k a : ℕ) (j i b : Fin (k+1)) : ℝ :=
  ∑ r : Fin (k+1), if r.val ≤ b.val then
    (-1:ℝ)^r.val*(i.val.choose r.val:ℝ)*((a-j.val+i.val).choose r.val:ℝ)*((k-i.val).choose (b.val-r.val):ℝ) else 0

private def D (k a : ℕ) (q : Fin (k+1)) : ℝ :=
  ((a+q.val).choose q.val:ℝ)/(k.choose q.val:ℝ)

private def t (a : ℕ) {k : ℕ} (j i q : Fin (k+1)) : ℝ :=
  (i.val.choose q.val:ℝ)*((a-j.val+i.val+q.val).choose q.val:ℝ)/((a+q.val).choose q.val:ℝ)

lemma D_mul_t (k a : ℕ) (j i q : Fin (k+1)) :
    D k a q * t a j i q =
      (i.val.choose q.val:ℝ)*((a-j.val+i.val+q.val).choose q.val:ℝ)/(k.choose q.val:ℝ) := by
  have ha : ((a+q.val).choose q.val:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : q.val ≤ a+q.val)).ne'
  have hk : (k.choose q.val:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by have := q.isLt; omega : q.val ≤ k)).ne'
  unfold D t
  field_simp

lemma extend_range (k i : ℕ) (hi : i ≤ k) (f : ℕ→ℝ) (hz : ∀ r, i < r→f r=0) :
    (∑ r ∈ Finset.range (i+1), f r) = ∑ r : Fin (k+1), f r.val := by
  rw [Fin.sum_univ_eq_sum_range f]
  apply Finset.sum_subset
  · intro r hr
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
  · intro r hr hn
    exact hz r (by have : ¬r < i+1 := fun h=>hn (Finset.mem_range.mpr h); omega)

/-- Equation (9.1) at one coefficient, before contracting the i-index. -/
theorem normalized_entry (k a : ℕ) (j i b : Fin (k+1)) :
    V k a j i b/(k.choose b.val:ℝ)=
      ∑ q : Fin (k+1), (-1:ℝ)^q.val*(b.val.choose q.val:ℝ)*D k a q*t a j i q := by
  have hi : i.val ≤ k := by have := i.isLt; omega
  have hb : b.val ≤ k := by have := b.isLt; omega
  let f (r : ℕ) : ℝ := if r ≤ b.val then (-1:ℝ)^r*(i.val.choose r:ℝ)*((a-j.val+i.val).choose r:ℝ)*((k-i.val).choose (b.val-r):ℝ) else 0
  let g (r : ℕ) : ℝ := if r ≤ b.val then (-1:ℝ)^r*(i.val.choose r:ℝ)*((a-j.val+i.val+r).choose r:ℝ)*((k-r).choose (b.val-r):ℝ) else 0
  have hf := extend_range k i.val hi f (by intro r hr; simp [f,Nat.choose_eq_zero_of_lt hr])
  have hg := extend_range k i.val hi g (by intro r hr; simp [g,Nat.choose_eq_zero_of_lt hr])
  have hfg : (∑ r ∈ Finset.range (i.val+1), f r) = ∑ r ∈ Finset.range (i.val+1), g r :=
    AquilaVandermonde.coefficient_transform k i.val (a-j.val+i.val) b.val hi
  have he : V k a j i b=∑ q : Fin (k+1),g q.val := by
    change (∑ q : Fin (k+1),f q.val)=_
    rw [← hf,hfg,hg]
  rw [he,div_eq_mul_inv,Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro q _
  rw [mul_assoc ((-1:ℝ)^q.val*(b.val.choose q.val:ℝ)), D_mul_t]
  by_cases hql : q.val ≤ b.val
  · simp only [g,if_pos hql]
    rw [show (-1:ℝ)^q.val*(i.val.choose q.val:ℝ)*((a-j.val+i.val+q.val).choose q.val:ℝ)*((k-q.val).choose (b.val-q.val):ℝ)/(k.choose b.val:ℝ) =
        (-1:ℝ)^q.val*(i.val.choose q.val:ℝ)*((a-j.val+i.val+q.val).choose q.val:ℝ)*(((k-q.val).choose (b.val-q.val):ℝ)/(k.choose b.val:ℝ)) from by ring,
      choose_ratio k b.val q.val hb hql]
    ring
  · have hlt : b.val < q.val := by omega
    simp [g,hql,Nat.choose_eq_zero_of_lt hlt]

private def T (k a : ℕ) (v : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  fun j q=>∑ i,v j i*t a j i q

private def M (k a : ℕ) (v : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  fun j b=>∑ i,v j i*(V k a j i b/(k.choose b.val:ℝ))

/-- The normalized contraction matrix factors as T diag(D) Bᵀ. -/
theorem matrix_factor (k a : ℕ) (v : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) :
    M k a v=T k a v*Matrix.diagonal (D k a)*(AquilaBinomialInversionViaMoment.B k)ᵀ := by
  classical
  ext j b
  unfold M
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
  change (∑ i, v j i*(V k a j i b/(k.choose b.val:ℝ))) = ∑ q, T k a v j q * D k a q * AquilaBinomialInversionViaMoment.B k b q
  unfold T
  simp_rw [normalized_entry,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold AquilaBinomialInversionViaMoment.B
  ring

theorem transformed_symmetry (k a : ℕ) (v : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (hm : (M k a v)ᵀ=M k a v) :
    (AquilaBinomialInversionViaMoment.B k*T k a v*Matrix.diagonal (D k a))ᵀ=
      AquilaBinomialInversionViaMoment.B k*T k a v*Matrix.diagonal (D k a) := by
  rw [matrix_factor] at hm
  exact AquilaBinomialInversionViaMoment.invert_symmetry _ _ hm

end
end AquilaNormalizedTransform
end

/-! Development module AquilaMatrixOffDiagonal. -/
section
open BigOperators Matrix
namespace AquilaMatrixOffDiagonal
noncomputable section

/-- Extend matrices indexed by 0,...,k, by zero outside their range. -/
private def liftM {k : ℕ} (T : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (r q : ℕ) : ℝ :=
  if hr : r < k+1 then if hq : q < k+1 then T ⟨r,hr⟩ ⟨q,hq⟩ else 0 else 0
private def liftD {k : ℕ} (D : Fin (k+1)→ℝ) (q : ℕ) : ℝ :=
  if hq : q < k+1 then D ⟨q,hq⟩ else 0

lemma liftM_in {k : ℕ} (T : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (r q : Fin (k+1)) : liftM T r.val q.val=T r q := by
  simp [liftM,r.isLt,q.isLt]

lemma liftD_in {k : ℕ} (D : Fin (k+1)→ℝ) (q : Fin (k+1)) :
    liftD D q.val=D q := by simp [liftD,q.isLt]

lemma triangular_sum {k : ℕ} (T : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (r q : Fin (k+1)) :
    (∑ j, AquilaBinomialInversionViaMoment.B k r j*T j q)=
      ∑ j ∈ Finset.range (r.val+1), AquilaOffDiagonal.B r.val j*liftM T j q.val := by
  let f (j : ℕ) := AquilaOffDiagonal.B r.val j*liftM T j q.val
  have he := AquilaOffDiagonal.extend_triangular r.val k (by have := r.isLt; omega) f
    (by intro j hj; simp [f,AquilaOffDiagonal.B_zero _ _ hj])
  rw [he,← Fin.sum_univ_eq_sum_range f]
  apply Finset.sum_congr rfl
  intro j _
  unfold f AquilaBinomialInversionViaMoment.B AquilaOffDiagonal.B
  rw [liftM_in]

/-- The inverse B is its own inverse, so this matrix identity supplies
 the hypothesis hInv used in the exact off-diagonal equation. -/
theorem inverse_entry {k : ℕ} (T : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (D : Fin (k+1)→ℝ) (r p : Fin (k+1)) :
    liftD D p.val*liftM T r.val p.val =
      ∑ q ∈ Finset.range (r.val+1), AquilaOffDiagonal.B r.val q *
        liftM (AquilaBinomialInversionViaMoment.B k*T*Matrix.diagonal D) q p.val := by
  let B := AquilaBinomialInversionViaMoment.B k
  have he : B*(B*T*Matrix.diagonal D)=T*Matrix.diagonal D := by
    rw [←mul_assoc,←mul_assoc,AquilaBinomialInversionViaMoment.binomial_involution,one_mul]
  have hp := congrArg (fun M : Matrix (Fin (k+1)) (Fin (k+1)) ℝ => M r p) he
  change (B*(B*T*Matrix.diagonal D)) r p = (T*Matrix.diagonal D) r p at hp
  rw [Matrix.mul_apply,Matrix.mul_diagonal] at hp
  rw [liftD_in,liftM_in,← triangular_sum (B*T*Matrix.diagonal D) r p]
  rw [hp]
  ring

theorem off_diagonal {k : ℕ} (T : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (D : Fin (k+1)→ℝ) (r p : Fin (k+1)) (hpr : p.val < r.val)
    (hD : D p ≠ 0)
    (hSym : (AquilaBinomialInversionViaMoment.B k*T*Matrix.diagonal D)ᵀ=
      AquilaBinomialInversionViaMoment.B k*T*Matrix.diagonal D) :
    T r p/(r.val.choose p.val:ℝ)-T p p =
      (∑ j ∈ Finset.range p.val,AquilaOffDiagonal.A r.val p.val j*liftM T j p.val)+
      ∑ q ∈ Finset.Icc (p.val+1) r.val,∑ j ∈ Finset.range (p.val+1),
        AquilaOffDiagonal.C (liftD D) r.val p.val q j*liftM T j q := by
  let Y := AquilaBinomialInversionViaMoment.B k*T*Matrix.diagonal D
  let F (s q : ℕ) := liftD D q*(∑ j ∈ Finset.range (s+1),AquilaOffDiagonal.B s j*liftM T j q)
  have hF (s q : ℕ) (hs : s ≤ r.val) (hq : q ≤ r.val) : F s q=liftM Y s q := by
    let s' : Fin (k+1) := ⟨s,by have := r.isLt; omega⟩
    let q' : Fin (k+1) := ⟨q,by have := r.isLt; omega⟩
    change F s'.val q'.val=liftM Y s'.val q'.val
    unfold F Y
    rw [liftD_in, liftM_in,← triangular_sum T s' q',Matrix.mul_diagonal,Matrix.mul_apply]
    ring
  have hsym (s q : ℕ) (hs : s ≤ r.val) (hq : q ≤ r.val) : F s q=F q s := by
    rw [hF s q hs hq,hF q s hq hs]
    let s' : Fin (k+1) := ⟨s,by have := r.isLt; omega⟩
    let q' : Fin (k+1) := ⟨q,by have := r.isLt; omega⟩
    change liftM Y s'.val q'.val=liftM Y q'.val s'.val
    simp only [liftM_in]
    have he:=congrArg (fun M : Matrix (Fin (k+1)) (Fin (k+1)) ℝ => M q' s') hSym
    exact he
  have hinv := inverse_entry T D r p
  have hinv' : liftD D p.val*liftM T r.val p.val =
      ∑ q ∈ Finset.range (r.val+1),AquilaOffDiagonal.B r.val q*F q p.val := by
    rw [hinv]
    apply Finset.sum_congr rfl
    intro q hq
    rw [hF q p.val (Nat.le_of_lt_succ (Finset.mem_range.mp hq)) hpr.le]
  have hh := AquilaOffDiagonal.off_diagonal_normalized r.val p.val hpr (liftM T) F (liftD D)
    (by rw [liftD_in]; exact hD) (by intros; rfl) hsym hinv'
  simpa only [liftM_in] using hh
end
end AquilaMatrixOffDiagonal
end

/-! Development module AquilaNormalizedPhysical. -/
section
open BigOperators Matrix
namespace AquilaNormalizedTransform
noncomputable section

lemma V_cast (k a : ℕ) (j i b : Fin (k+1)) :
    (AquilaGeneral.V k a j i b:ℝ)=V k a j i b := by
  unfold AquilaGeneral.V V
  push_cast
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> simp

/-- Symmetry survives dividing by the binomial normalizations of both
 indices, with v_ji = u_ji / binom(k,j) as in section 9.1. -/
theorem normalized_physical_symmetry (k a : ℕ) (u : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (hs : ∀ j b, (∑ i,u j i*(AquilaGeneral.V k a j i b:ℝ))=
      ∑ i,u b i*(AquilaGeneral.V k a b i j:ℝ)) :
    let v : Matrix (Fin (k+1)) (Fin (k+1)) ℝ := fun j i=>u j i/(k.choose j.val:ℝ)
    (M k a v)ᵀ=M k a v := by
  intro v
  ext j b
  rw [Matrix.transpose_apply]
  have hM (j b : Fin (k+1)) : M k a v j b=
      (∑ i,u j i*(AquilaGeneral.V k a j i b:ℝ))/((k.choose j.val:ℝ)*(k.choose b.val:ℝ)) := by
    unfold M
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [v]
    rw [V_cast]
    field_simp
  rw [hM,hM,hs b j,mul_comm (k.choose b.val:ℝ)]
end
end AquilaNormalizedTransform
end

/-! Development module AquilaConcreteCollect. -/
section
open BigOperators Matrix
namespace AquilaConcreteWeights
noncomputable section

private abbrev liftV {k : ℕ} := @AquilaMatrixOffDiagonal.liftM k

lemma T_lift {k a : ℕ} (v : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (j q : Fin (k+1)) :
    AquilaIntervalCollect.T k (liftV v) (t a) j.val q.val =
      AquilaNormalizedTransform.T k a v j q := by
  unfold AquilaIntervalCollect.T AquilaNormalizedTransform.T
  rw [← Fin.sum_univ_eq_sum_range (fun i=>liftV v j.val i*t a j.val i q.val)]
  apply Finset.sum_congr rfl
  intro i _
  change AquilaMatrixOffDiagonal.liftM v j.val i.val * t a j.val i.val q.val = _
  rw [AquilaMatrixOffDiagonal.liftM_in]
  rfl

lemma D_lift {k a : ℕ} (q : ℕ) (hq : q ≤ k) :
    AquilaMatrixOffDiagonal.liftD (AquilaNormalizedTransform.D k a) q=D k a q := by
  unfold AquilaMatrixOffDiagonal.liftD
  rw [dif_pos (by omega : q < k+1)]
  rfl

lemma off_diagonal_concrete (k a : ℕ) (v : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (hm : (AquilaNormalizedTransform.M k a v)ᵀ=AquilaNormalizedTransform.M k a v)
    (p r : ℕ) (hpr : p < r) (hr : r ≤ k) :
    AquilaIntervalCollect.T k (liftV v) (t a) r p/(r.choose p:ℝ)-
      AquilaIntervalCollect.T k (liftV v) (t a) p p =
      (∑ j ∈ Finset.range p,AquilaOffDiagonal.A r p j*AquilaIntervalCollect.T k (liftV v) (t a) j p)+
      ∑ q ∈ Finset.Icc (p+1) r,∑ j ∈ Finset.range (p+1),
        AquilaOffDiagonal.C (D k a) r p q j*AquilaIntervalCollect.T k (liftV v) (t a) j q := by
  let p' : Fin (k+1) := ⟨p,by omega⟩
  let r' : Fin (k+1) := ⟨r,by omega⟩
  have hn : AquilaNormalizedTransform.D k a p' ≠ 0 := by
    unfold AquilaNormalizedTransform.D
    apply div_ne_zero
    · exact_mod_cast (Nat.choose_pos (Nat.le_add_left p a)).ne'
    · exact_mod_cast (Nat.choose_pos (by omega : p ≤ k)).ne'
  have ho := AquilaMatrixOffDiagonal.off_diagonal (AquilaNormalizedTransform.T k a v)
    (AquilaNormalizedTransform.D k a) r' p' hpr hn (AquilaNormalizedTransform.transformed_symmetry k a v hm)
  change AquilaNormalizedTransform.T k a v r' p'/(r.choose p:ℝ)-
      AquilaNormalizedTransform.T k a v p' p' = _ at ho
  rw [← T_lift v r' p',← T_lift v p' p'] at ho
  rw [ho]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
    let j' : Fin (k+1) := ⟨j,by omega⟩
    congr 1
    change AquilaMatrixOffDiagonal.liftM (AquilaNormalizedTransform.T k a v) j'.val p'.val=
      AquilaIntervalCollect.T k (liftV v) (t a) j'.val p'.val
    rw [AquilaMatrixOffDiagonal.liftM_in,T_lift]
  · apply Finset.sum_congr rfl
    intro q hq
    have hqk : q ≤ k := (Finset.mem_Icc.mp hq).2.trans hr
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
    unfold AquilaOffDiagonal.C
    rw [D_lift q hqk,D_lift p (by omega)]
    let q' : Fin (k+1) := ⟨q,by omega⟩
    let j' : Fin (k+1) := ⟨j,by omega⟩
    congr 1
    change AquilaMatrixOffDiagonal.liftM (AquilaNormalizedTransform.T k a v) j'.val q'.val=
      AquilaIntervalCollect.T k (liftV v) (t a) j'.val q'.val
    rw [AquilaMatrixOffDiagonal.liftM_in,T_lift]

theorem concrete_collect (k a : ℕ) (v : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (hm : (AquilaNormalizedTransform.M k a v)ᵀ=AquilaNormalizedTransform.M k a v) :
    AquilaIntervalCollect.T k (liftV v) (t a) k k - AquilaIntervalCollect.T k (liftV v) (t a) 0 0 =
      ∑ j ∈ Finset.range (k+1), ∑ i ∈ Finset.range (k+1),
        AquilaIntervalCollect.H k (raw k a) (D k a) (t a) j i*liftV v j i :=
  AquilaIntervalCollect.collect k (raw k a) (D k a) (liftV v) (t a) (off_diagonal_concrete k a v hm)

lemma T00 (k a : ℕ) (v : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) :
    AquilaIntervalCollect.T k (liftV v) (t a) 0 0=∑ i,v 0 i := by
  unfold AquilaIntervalCollect.T
  simp_rw [t_at_zero,mul_one]
  rw [← Fin.sum_univ_eq_sum_range (fun i=>liftV v 0 i)]
  apply Finset.sum_congr rfl
  intro i _
  exact AquilaMatrixOffDiagonal.liftM_in v 0 i

lemma Tkk (k a : ℕ) (hak : k ≤ a) (v : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) :
    AquilaIntervalCollect.T k (liftV v) (t a) k k=v (Fin.last k) (Fin.last k) := by
  unfold AquilaIntervalCollect.T
  rw [Finset.sum_eq_single k]
  · rw [t_diagonal a k k hak,Nat.choose_self,Nat.cast_one,mul_one]
    exact AquilaMatrixOffDiagonal.liftM_in v (Fin.last k) (Fin.last k)
  · intro i hi hne
    rw [t_zero a k i k (by have := Finset.mem_range.mp hi; omega),mul_zero]
  · simp

theorem contraction_bound_of_sign (k a : ℕ) (hak : k ≤ a)
    (u : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (hu : ∀ j i,0 ≤ u j i)
    (hs : ∀ j b, (∑ i,u j i*(AquilaGeneral.V k a j i b:ℝ))=
      ∑ i,u b i*(AquilaGeneral.V k a b i j:ℝ))
    (hH : ∀ j i, j ≤ k→i ≤ k→j ≠ i→AquilaIntervalCollect.H k (raw k a) (D k a) (t a) j i ≤ 0) :
    u (Fin.last k) (Fin.last k) ≤ ∑ i,u 0 i := by
  let v : Matrix (Fin (k+1)) (Fin (k+1)) ℝ := fun j i=>u j i/(k.choose j.val:ℝ)
  have hm : (AquilaNormalizedTransform.M k a v)ᵀ=AquilaNormalizedTransform.M k a v :=
    AquilaNormalizedTransform.normalized_physical_symmetry k a u hs
  have hv : ∀ j i, 0 ≤ liftV v j i := by
    intro j i
    change 0 ≤ AquilaMatrixOffDiagonal.liftM v j i
    unfold AquilaMatrixOffDiagonal.liftM
    split_ifs
    · exact div_nonneg (hu _ _) (by positivity)
    · exact le_rfl
    · exact le_rfl
  have h := bound_of_sign k a hak (liftV v) hv hH (concrete_collect k a v hm)
  rw [Tkk k a hak v,T00 k a v] at h
  simpa [v] using h
end
end AquilaConcreteWeights
end

/-! Development module AquilaLargeComplement. -/
section
open BigOperators
namespace AquilaConcreteWeights

/-- The large-complement half of the fermionic purity conjecture's
arithmetic reduction, with full exact coefficient bounds. -/
theorem large_contraction_bound (k a : ℕ) (hk : 2 ≤ k) (hka : k ≤ a) (ha : 4096*k^5 ≤ a)
    (u : Fin (k+1)→Fin (k+1)→ℝ)
    (hu : ∀ j i,0 ≤ u j i)
    (hs : ∀ j z,(∑ i,u j i*(AquilaGeneral.V k a j i z:ℝ))=
        ∑ i,u z i*(AquilaGeneral.V k a z i j:ℝ)) :
    u (Fin.last k) (Fin.last k) ≤ ∑ i,u 0 i := by
  apply contraction_bound_of_sign k a hka u hu hs
  intro j i hj hi hne
  obtain hlt|hgt := lt_or_gt_of_ne hne
  · exact (H_upper_neg k a j i hk ha hlt hi).le
  · exact (H_below_neg k a j i hk ha hgt hj).le
end AquilaConcreteWeights
end


/-! Development module FermionTightReduction. -/
section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal FermionComplement FermionPauli
namespace OMA.R_fermionic_k_body_purity_slater_maximal_R1

/- Modular checked small-cut arithmetic certificates. These are deliberately
 separated because the known exact certificate source data exceed the
 single-reduction size limit. No all-k certificate assertion is made. -/
def H1 : Prop := ∀ k a : ℕ, 10 ≤ k → k ≤ 12 → k ≤ a →
    ∃ D : ℤ, ∃ L : Fin (k+1)→Fin (k+1)→ℤ,
      0 < D ∧ (∀ c b,L c b= -L b c) ∧
      (∀ c i, 0 ≤ D*((if c=0 then 1 else 0)-(if c=Fin.last k ∧ i=Fin.last k then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin (k+1), if r.val ≤ b.val then
          (-1:ℤ)^r.val * (i.val.choose r.val : ℤ) *
            ((a-c.val+i.val).choose r.val : ℤ) * ((k-i.val).choose (b.val-r.val) : ℤ)
          else 0))

/- Remaining balanced physical cuts. -/
def H2 : Prop := ∀ d k : ℕ, 13 ≤ k → 28 < k+k → k < 4096*k^5 → k+k ≤ d →
    ∀ Ψ : (Fin (k+k) → Fin d) → ℂ, Antisymmetric Ψ →
      ∑ f, ‖Ψ f‖^2=1 →
      purity Ψ ≤ 1 / ((k+k).choose k : ℝ)

/- Remaining strictly unequal moderate physical cuts. -/
def H3 : Prop := ∀ d k a : ℕ, 13 ≤ k → k < a → 28 < k+a → a < 4096*k^5 → k+a ≤ d →
    ∀ Ψ : (Fin (k+a) → Fin d) → ℂ, Antisymmetric Ψ →
      ∑ f, ‖Ψ f‖^2=1 →
      purity Ψ ≤ 1 / ((k+a).choose k : ℝ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_fermionic_k_body_purity_slater_maximal.main := by
  intro h1 h2 h3
  apply FermionReduction.reduction_basic
  intro d k a hk hka hd Ψ ha hn
  by_cases hrem : 13 ≤ k ∧ 28 < k+a ∧ a < 4096*k^5
  · by_cases hab : k = a
    · subst a
      exact h2 d k hrem.1 hrem.2.1 hrem.2.2 hd Ψ ha hn
    · exact h3 d k a hrem.1 (by omega) hrem.2.1 hrem.2.2 hd Ψ ha hn
  let C : ℝ := ((k+a).choose k:ℝ)
  let P : ℝ := C^2*purity Ψ
  have hC : 0 < C := by dsimp [C]; exact_mod_cast Nat.choose_pos (by omega : k ≤ k+a)
  obtain ⟨u,hu,hs,hP,hQ⟩ := FermionH1.H1_proof d k a hk hka hd Ψ ha hn
  have hbound : u (Fin.last k) (Fin.last k) ≤ ∑ i,u 0 i := by
    by_cases hk9 : k ≤ 9
    · obtain ⟨D,L,hD,hsk,hR⟩ := AquilaKnownSmall.all_small k a hk hk9 hka
      exact AquilaGeneral.certificate_bound D L hD hsk hR u hu hs
    by_cases hsmall : k ≤ 12
    · obtain ⟨D,L,hD,hsk,hR⟩ := h1 k a (by omega) hsmall hka
      exact AquilaGeneral.certificate_bound D L hD hsk hR u hu hs
    by_cases hn28 : k+a ≤ 28
    · obtain ⟨D,L,hD,hsk,hR⟩ := AquilaKnownFinite.all_finite k a (by omega) hka hn28
      exact AquilaGeneral.certificate_bound D L hD hsk hR u hu hs
    have hlarge : 4096*k^5 ≤ a := by omega
    exact AquilaConcreteWeights.large_contraction_bound k a hk hka hlarge u hu hs
  change P=∑ i,u 0 i at hP
  change P^2/C ≤ u (Fin.last k) (Fin.last k) at hQ
  rw [← hP] at hbound
  have hle : P^2/C ≤ P := hQ.trans hbound
  have hp : 0 ≤ P := by rw [hP]; exact Finset.sum_nonneg (fun i _=>hu 0 i)
  have hh := (div_le_iff₀ hC).mp hle
  have hPC : P ≤ C := by
    by_contra! hbad
    nlinarith [mul_pos (sub_pos.mpr hbad) (lt_trans hC hbad)]
  change purity Ψ ≤ 1/C
  apply (le_div_iff₀ hC).2
  have he : 0 ≤ C*(1-purity Ψ*C) := by dsimp [P] at hPC; nlinarith only [hPC]
  have hh' := nonneg_of_mul_nonneg_right he hC
  linarith

end OMA.R_fermionic_k_body_purity_slater_maximal_R1
end

