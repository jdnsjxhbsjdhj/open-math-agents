import OMAReductions.R_Green36_green_36_variants_cks05_R1
import Mathlib

/-!
# From weighted triangular systems to simultaneous double products

A seed may have small rows, and even off-diagonal collisions. Give its
letters multiplicities r and two integer scores. A collision must increase
the combined score strictly if its two outer letters differ. In a product
indexed by words of the same composition, every score has constant sum,
so the outer words must coincide. The row sizes also have constant product.

The factorial estimate concerns only integers. To apply it we permute
distinguishable copies of each letter and bound the loss on forgetting the
copy labels by a product of symmetric group orders.
-/

namespace OMA.R_Green36_green_36_variants_cks05_R1_H2_R1

open Filter
open scoped Pointwise

/-- One finite seed per precision. The rate L lies strictly below the
multinomial growth rate for r. Only a weighted product of sizes is required. -/
def H1 : Prop :=
  ∀ j : ℕ, 0 < j →
    ∃ (m L : ℕ) (r : Fin m → ℕ) (u v : Fin m → ℤ)
      (G : Type) (_ : AddCommGroup G) (_ : Finite G) (A B : Fin m → Finset G),
      let M := ∑ i, r i
      1 < L ∧ L * (∏ i, r i ^ r i) < M ^ M ∧
      Nat.card G ^ (M * j) ≤ L ^ (2 * j + 1) ∧
      L ^ (2 * j - 1) ≤ (∏ i, ((A i).card * (B i).card) ^ r i) ^ j ∧
      (∀ i, Function.Injective (fun p : ↥(A i) × ↥(B i) => p.1.val + p.2.val)) ∧
      ∀ i b k, ∀ x ∈ A i, ∀ y ∈ B b, ∀ z ∈ A b, ∀ t ∈ B k, x + y = z + t →
        u i + v b ≤ u k + v k ∧ (u i + v b = u k + v k → i = k)

/-- The exponential lower estimate for a multinomial coefficient with
fixed proportions, expressed without division or logarithms. -/
def H2 : Prop :=
  ∀ (m L : ℕ) (r : Fin m → ℕ), 1 < L →
    L * (∏ i, r i ^ r i) < (∑ i, r i) ^ (∑ i, r i) →
    ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧
      L ^ d * (∏ i, (r i * d).factorial) ≤ ((∑ i, r i) * d).factorial

variable {m : ℕ}

private abbrev Copies (c : Fin m → ℕ) := Σ i, Fin (c i)

/-- A permutation preserving the letters only permutes copies within
each letter. -/
private theorem within {c : Fin m → ℕ} (e : Equiv.Perm (Copies c))
    (h : ∀ x, (e x).1 = x.1) :
    ∃ f : ∀ i, Equiv.Perm (Fin (c i)), e = Equiv.sigmaCongrRight f := by
  have aux (i : Fin m) (a : Fin (c i)) :
      ∃ b : Fin (c i), e ⟨i,a⟩ = ⟨i,b⟩ := by
    have he : (e ⟨i,a⟩).1 = i := h _
    generalize e ⟨i,a⟩ = x at he ⊢
    rcases x with ⟨k,b⟩
    change k = i at he
    subst k
    exact ⟨b,rfl⟩
  choose f hf using aux
  have inj (i) : Function.Injective (f i) := by
    intro a b hab
    apply sigma_mk_injective (β := fun k => Fin (c k)) (i := i)
    apply e.injective
    rw [hf, hf, hab]
  refine ⟨fun i => Equiv.ofBijective (f i) (Finite.injective_iff_bijective.mp (inj i)), ?_⟩
  apply Equiv.ext
  rintro ⟨i,a⟩
  exact hf i a

private theorem words (c : Fin m → ℕ) (n : ℕ)
    (hn : n * (∏ i, (c i).factorial) ≤ (∑ i, c i).factorial) :
    ∃ w : Fin n → Copies c → Fin m, Function.Injective w ∧
      ∀ i, ∃ e : Equiv.Perm (Copies c), w i = fun t => (e t).1 := by
  classical
  let project : Equiv.Perm (Copies c) → Copies c → Fin m := fun e t => (e t).1
  let W := Set.range project
  have rep (w : W) : ∃ e, project e = w.val := w.property
  choose a ha using rep
  let cover : W × (∀ i, Equiv.Perm (Fin (c i))) → Equiv.Perm (Copies c) :=
    fun p => (a p.1).trans (Equiv.sigmaCongrRight p.2)
  have surj : Function.Surjective cover := by
    intro e
    let w : W := ⟨project e,e,rfl⟩
    have eq : project (a w) = project e := ha w
    have hp (x : Copies c) : (((a w).symm.trans e) x).1 = x.1 := by
      change (e ((a w).symm x)).1 = x.1
      have hx := congrFun eq ((a w).symm x)
      simpa [project] using hx.symm
    obtain ⟨f,hf⟩ := within _ hp
    refine ⟨(w,f), ?_⟩
    change (a w).trans (Equiv.sigmaCongrRight f) = e
    rw [← hf]
    apply Equiv.ext
    intro x
    simp
  have count := Fintype.card_le_of_surjective cover surj
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_perm] at count
  have cardC : Fintype.card (Copies c) = ∑ i, c i := by
    simp [Copies, Fintype.card_sigma]
  rw [cardC] at count
  simp only [Fintype.card_perm, Fintype.card_fin] at count
  have hw : Fintype.card (Fin n) ≤ Fintype.card W := by
    rw [Fintype.card_fin]
    exact Nat.le_of_mul_le_mul_right (hn.trans count)
      (Finset.prod_pos fun i _ => Nat.factorial_pos _)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hw
  exact ⟨fun i => (g i).val, Subtype.val_injective.comp g.injective, fun i => ⟨a (g i), (ha _).symm⟩⟩

variable {G : Type} [AddCommGroup G] {c : Fin m → ℕ} {n : ℕ}

private theorem tensor (w : Fin n → Copies c → Fin m) (hw : Function.Injective w)
    (he : ∀ i, ∃ e : Equiv.Perm (Copies c), w i = fun t => (e t).1)
    (A B : Fin m → Finset G) (u v : Fin m → ℤ)
    (unique : ∀ i, Function.Injective (fun p : ↥(A i) × ↥(B i) => p.1.val + p.2.val))
    (score : ∀ i b k, ∀ x ∈ A i, ∀ y ∈ B b, ∀ z ∈ A b, ∀ t ∈ B k, x + y = z + t →
      u i + v b ≤ u k + v k ∧ (u i + v b = u k + v k → i = k)) :
    ∃ P Q : Fin n → Finset (Copies c → G),
      (∀ i, (P i).card * (Q i).card = ∏ a, ((A a).card * (B a).card) ^ c a) ∧
      Green36.SimultaneousDoubleProduct P Q := by
  classical
  let : DecidableEq (Copies c → G) := Classical.decEq _
  let box (D : Fin m → Finset G) (i : Fin n) :=
    Fintype.piFinset (fun t : Copies c => D (w i t))
  have total (f : Fin m → ℤ) (i : Fin n) :
      ∑ t, f (w i t) = ∑ t : Copies c, f t.1 := by
    obtain ⟨e,eq⟩ := he i
    rw [eq]
    exact Equiv.sum_comp e (fun t => f t.1)
  refine ⟨box A, box B, ?_, ?_, ?_⟩
  · intro i
    unfold box
    rw [Fintype.card_piFinset, Fintype.card_piFinset, ← Finset.prod_mul_distrib]
    obtain ⟨e,eq⟩ := he i
    rw [eq]
    refine (Equiv.prod_comp e (fun t => (A t.1).card * (B t.1).card)).trans ?_
    rw [Fintype.prod_sigma]
    simp
  · intro i
    apply Finset.card_add_iff.mpr
    rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨z,t⟩ ⟨hz,ht⟩ h
    have point (a : Copies c) : (x a,y a) = (z a,t a) := by
      have eq := unique (w i a)
        (a₁ := (⟨x a,Fintype.mem_piFinset.mp hx a⟩,⟨y a,Fintype.mem_piFinset.mp hy a⟩))
        (a₂ := (⟨z a,Fintype.mem_piFinset.mp hz a⟩,⟨t a,Fintype.mem_piFinset.mp ht a⟩))
        (congrFun h a)
      exact congrArg (fun p : ↥(A (w i a)) × ↥(B (w i a)) => (p.1.val,p.2.val)) eq
    exact Prod.ext (funext fun a => congrArg Prod.fst (point a))
      (funext fun a => congrArg Prod.snd (point a))
  · intro i b k hik
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.mem_add.mp hs
    obtain ⟨z,hz,t,ht,hzt⟩ := Finset.mem_add.mp ht
    have step (a : Copies c) :=
      score (w i a) (w b a) (w k a) _ (Fintype.mem_piFinset.mp hx a)
        _ (Fintype.mem_piFinset.mp hy a) _ (Fintype.mem_piFinset.mp hz a)
        _ (Fintype.mem_piFinset.mp ht a) (congrFun (hxy.trans hzt.symm) a)
    obtain ⟨a,ha⟩ := Function.ne_iff.mp (hw.ne hik)
    have lt : (∑ s, (u (w i s) + v (w b s))) < ∑ s, (u (w k s) + v (w k s)) :=
      Finset.sum_lt_sum (fun s _ => (step s).1)
        ⟨a, Finset.mem_univ _, lt_of_le_of_ne (step a).1 (fun eq => ha ((step a).2 eq))⟩
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, total u i, total u k,
      total v b, total v k] at lt
    exact lt_irrefl _ lt

theorem main : H1 → H2 → OMA.R_Green36_green_36_variants_cks05_R1.H2 := by
  classical
  intro seed estimate j hj
  obtain ⟨m,L,r,u,v,G,grp,fin,A,B,hL,rate,upper,lower,unique,score⟩ := seed j hj
  apply frequently_atTop.mpr
  intro N
  obtain ⟨d,hd,hcount⟩ := estimate m L r hL rate N
  let c := fun i => r i * d
  have hc : ∑ i, c i = (∑ i, r i) * d := (Finset.sum_mul ..).symm
  obtain ⟨w,hw,he⟩ := words c (L ^ d) (by rw [hc]; exact hcount)
  obtain ⟨P,Q,hrow,hprop⟩ := tensor w hw he A B u v unique score
  have hn : N ≤ L ^ d :=
    hd.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hL d))
  have rowBound (i : Fin (L ^ d)) :
      (L ^ d) ^ (2 * j) ≤ ((P i).card * (Q i).card) ^ j * L ^ d := by
    rw [hrow]
    simp only [c, pow_mul, Finset.prod_pow]
    have h := Nat.pow_le_pow_left lower d
    calc
      _ = (L ^ (2 * j - 1)) ^ d * L ^ d := by
        rw [← pow_mul, ← pow_mul, ← pow_mul L (2 * j - 1), ← pow_add]
        congr 1
        rw [mul_comm d, ← Nat.succ_mul]
        congr 1
        omega
      _ ≤ _ := by
        rw [← pow_mul _ d j, mul_comm d j, pow_mul]
        exact Nat.mul_le_mul_right _ h
  refine ⟨L ^ d, hn, Copies c → G, inferInstance, inferInstance, P, Q, ?_, ?_,
    rowBound, hprop⟩
  · let i : Fin (L ^ d) := ⟨0, pow_pos (by omega) _⟩
    let : DecidableEq (Copies c → G) := Classical.decEq _
    let := Fintype.ofFinite (Copies c → G)
    have hle : (P i).card * (Q i).card ≤ Nat.card (Copies c → G) := by
      rw [← hprop.1 i, Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _
    exact (rowBound i).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle j))
  · have card : Nat.card (Copies c) = (∑ i, r i) * d := by
      rw [Nat.card_eq_fintype_card, ← hc]
      simp [Copies, Fintype.card_sigma]
    rw [Nat.card_fun, card, ← pow_mul, mul_right_comm, pow_mul, ← pow_mul L, mul_comm d,
      pow_mul L]
    exact Nat.pow_le_pow_left upper d

end OMA.R_Green36_green_36_variants_cks05_R1_H2_R1

