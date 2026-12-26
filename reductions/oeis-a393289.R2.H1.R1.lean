import OMAReductions.R_oeis_a393289_R2
import Mathlib

-- Reduction oeis-a393289.R2.H1.R1 of step oeis-a393289.R2.H1
-- Credit: @doncan-orozco

/-! The order 10, and the orders congruent to 0 or 9 modulo 12, are proved here.
Order 10: a rotation system of genus three is given as a table. A rotation system of smaller genus would have only
triangular faces, and deleting the edge joining the ends of the path would give the complement of the 10-cycle a
rotation system of genus two, which the merged proof of oeis-a394083.R1.H1 excludes. That proof is by xor2k, simplified by Genbox,
and is copied below with other names.
Orders 0 and 9 modulo 12: the merged proof of oeis-a394083.R1.H2, by xor2k and also copied below, gives a triangular
rotation system of the cycle complement; adding the edge that joins the ends of the path merges two triangles into a face of length eight.
The other orders are left as hypotheses. -/

namespace PathA
section
namespace CycDefs

private abbrev Dart (n : ℕ) := {e : Fin n × Fin n //
  e.1 ≠ e.2 ∧ (e.1.val + 1) % n ≠ e.2.val ∧ (e.2.val + 1) % n ≠ e.1.val}

private def reverseDart {n : ℕ} (d : Dart n) : Dart n :=
  ⟨(d.val.2, d.val.1), d.property.1.symm, d.property.2.2, d.property.2.1⟩

private def reversal (n : ℕ) : Equiv.Perm (Dart n) where
  toFun := reverseDart
  invFun := reverseDart
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The outgoing darts at each vertex form one cycle of the rotation. -/
private def IsRotation {n : ℕ} (r : Equiv.Perm (Dart n)) : Prop :=
  (∀ d, (r d).val.1 = d.val.1) ∧
  ∀ d e, d.val.1 = e.val.1 → r.SameCycle d e

/-- The cycles of rotation composed with reversal are the faces. -/
private noncomputable def faces {n : ℕ} (r : Equiv.Perm (Dart n)) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (r * reversal n)))

/-- Euler's equation for a cellular orientable embedding of the
cycle complement, which is connected in the stated range. -/
private def HasEmbeddingGenus (n g : ℕ) : Prop :=
  ∃ r : Equiv.Perm (Dart n), IsRotation r ∧
    (2 : ℤ) - 2 * (g : ℤ) =
      (n : ℤ) - ((n * (n - 3) / 2 : ℕ) : ℤ) + (faces r : ℤ)

end CycDefs

namespace CycBridge
open Equiv CycDefs

theorem next_eq {n i : ℕ} (hi : i < n) :
    (i + 1) % n = if i + 1 < n then i + 1 else 0 := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · have h : i + 1 = n := by omega
    rw [h, Nat.mod_self]

theorem dart_equiv {n : ℕ} (hn : 8 ≤ n) :
    ∃ equiv : (Fin n × Fin (n - 3)) ≃ Dart n, ∀ p, (equiv p).val.1 = p.1 := by
  let dartAt (i : Fin n) (k : Fin (n - 3)) : Dart n := by
    let j := if i.val + k.val + 2 < n then i.val + k.val + 2 else i.val + k.val + 2 - n
    have hk := k.isLt
    have hi := i.isLt
    have hj : j < n := by dsimp [j]; split <;> omega
    refine ⟨(i, ⟨j, hj⟩), ?_, ?_, ?_⟩
    · intro h
      have h' := congrArg Fin.val h
      change i.val = j at h'
      dsimp [j] at h'
      split at h' <;> omega
    · change (i.val + 1) % n ≠ j
      rw [next_eq hi]
      dsimp [j]
      split <;> split <;> omega
    · change (j + 1) % n ≠ i.val
      rw [next_eq hj]
      dsimp [j]
      split <;> split <;> omega

  let dartIndex (d : Dart n) : Fin n × Fin (n - 3) := by
    rcases d with ⟨⟨i, j⟩, hne, hij, hji⟩
    simp only at hne hij hji
    have hi := i.isLt
    have hj := j.isLt
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rw [next_eq hi] at hij
    rw [next_eq hj] at hji
    let gap := if i.val ≤ j.val then j.val - i.val else n + j.val - i.val
    have hgap : 2 ≤ gap ∧ gap ≤ n - 2 := by
      dsimp [gap]
      split at hij <;> split at hji <;> split <;> omega
    exact (i, ⟨gap - 2, by omega⟩)

  have dartAt_index (d : Dart n) :
      dartAt (dartIndex d).1 (dartIndex d).2 = d := by
    rcases d with ⟨⟨i, j⟩, hne, hij, hji⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      simp only at hne hij hji
      have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rw [next_eq hi] at hij
      rw [next_eq hj] at hji
      simp only [dartAt, dartIndex]
      split at hij <;> split at hji <;> split <;> split <;> omega

  have dartAt_injective (i : Fin n) :
      Function.Injective (dartAt i) := by
    intro k l h
    have hk := k.isLt
    have hl := l.isLt
    have hi := i.isLt
    have hs := congrArg (fun d : Dart n => d.val.2.val) h
    apply Fin.ext
    simp only [dartAt] at hs
    split at hs <;> split at hs <;> omega

  let equiv : (Fin n × Fin (n - 3)) ≃ Dart n :=
    Equiv.ofBijective (fun p => dartAt p.1 p.2) ⟨by
      rintro ⟨i, k⟩ ⟨j, l⟩ h
      have htail : i = j := congrArg (fun d : Dart n => d.val.1) h
      subst j
      exact Prod.ext rfl (dartAt_injective i h),
      fun d => ⟨dartIndex d, dartAt_index d⟩⟩
  exact ⟨equiv, fun _ => rfl⟩

theorem dart_card {n : ℕ} (hn : 8 ≤ n) : Nat.card (Dart n) = n * (n - 3) := by
  obtain ⟨equiv, _⟩ := dart_equiv hn
  rw [← Nat.card_congr equiv, Nat.card_prod, Nat.card_fin, Nat.card_fin]

end CycBridge

namespace Pth
open Equiv OMA.S_oeis_a393289
theorem l1_symm {n : ℕ} {a b : Fin n} (h : adj n a b) : adj n b a :=
  ⟨Ne.symm h.1, h.2.2, h.2.1⟩

theorem l1_card (n : ℕ) (hn : 1 ≤ n) : Nat.card (Dart n) + 3 * n = n * n + 2 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let A : Finset (Fin (m+1) × Fin (m+1)) := Finset.univ.image (fun i => (i, i))
  let B : Finset (Fin (m+1) × Fin (m+1)) := Finset.univ.image (fun i : Fin m => (i.castSucc, i.succ))
  let C : Finset (Fin (m+1) × Fin (m+1)) := Finset.univ.image (fun i : Fin m => (i.succ, i.castSucc))
  have hA : A.card = m + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).1)]; simp
  have hB : B.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.castSucc_injective _ (Prod.ext_iff.mp h).1)]; simp
  have hC : C.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.succ_injective _ (Prod.ext_iff.mp h).1)]; simp
  have hmA : ∀ p, p ∈ A ↔ p.1.val = p.2.val := by
    rintro ⟨a, b⟩
    simp only [A, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨i, rfl, rfl⟩; rfl
    · intro h; exact ⟨a, rfl, Fin.ext h⟩
  have hmB : ∀ p, p ∈ B ↔ p.1.val + 1 = p.2.val := by
    rintro ⟨a, b⟩
    simp only [B, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨i, rfl, rfl⟩; simp
    · intro h
      have hb := b.isLt
      exact ⟨⟨a.val, by omega⟩, Fin.ext rfl, Fin.ext h⟩
  have hmC : ∀ p, p ∈ C ↔ p.2.val + 1 = p.1.val := by
    rintro ⟨a, b⟩
    simp only [C, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨i, rfl, rfl⟩; simp
    · intro h
      have ha := a.isLt
      exact ⟨⟨b.val, by omega⟩, Fin.ext h, Fin.ext rfl⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [hmA] at h1; rw [hmB] at h2; omega
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [Finset.mem_union, hmA, hmB] at h1; rw [hmC] at h2; omega
  have hnot : Finset.univ.filter (fun p : Fin (m+1) × Fin (m+1) => ¬ adj (m+1) p.1 p.2) = A ∪ B ∪ C := by
    ext p
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union, hmA, hmB, hmC]
    simp only [Finset.mem_univ, true_and, adj, ne_eq, Fin.ext_iff]
    omega
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (m+1) × Fin (m+1)))) (fun p => adj (m+1) p.1 p.2)
  rw [hnot, Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB, hA, hB, hC,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  have hD : Nat.card (Dart (m+1)) = (Finset.univ.filter (fun p : Fin (m+1) × Fin (m+1) => adj (m+1) p.1 p.2)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hD]
  omega

theorem l1_faces (n : ℕ) (σ : Fin n → Perm (Fin n)) (h : IsRot n σ) :
    3 * faces n σ ≤ Nat.card (Dart n) ∧
      ((∀ u v, adj n u v → σ (σ v u) v = u) → 3 * faces n σ = Nat.card (Dart n)) := by
  classical
  have hmem : ∀ v u, σ v u ≠ u ↔ adj n v u := by
    intro v u
    rw [← Equiv.Perm.mem_support, (h v).2]; simp
  have hstep : ∀ p : Dart n, adj n p.1.2 (σ p.1.2 p.1.1) := by
    intro p
    have h1 : σ p.1.2 p.1.1 ≠ p.1.1 := (hmem _ _).2 (l1_symm p.2)
    exact (hmem _ _).1 (fun e => h1 ((σ p.1.2).injective e))
  let f0 : Dart n → Dart n := fun p => ⟨(p.1.2, σ p.1.2 p.1.1), hstep p⟩
  have finj : Function.Injective f0 := by
    intro p q e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h2 : p.1.2 = q.1.2 := e'.1
    have h3 : σ p.1.2 p.1.1 = σ q.1.2 q.1.1 := e'.2
    rw [h2] at h3
    exact Subtype.ext (Prod.ext ((σ q.1.2).injective h3) h2)
  let f : Perm (Dart n) := Equiv.ofBijective f0 (Finite.injective_iff_bijective.mp finj)
  have hf : ∀ p, f p = f0 p := fun p => rfl
  let r : Dart n → Dart n → Prop := fun p q => q.1 = (p.1.2, σ p.1.2 p.1.1)
  have hF : faces n σ = Nat.card (Quot r) := rfl
  have hpow : ∀ (k : ℕ) (x : Dart n), Quot.mk r ((f ^ k) x) = Quot.mk r x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      exact (Quot.sound (r := r) (a := x) (b := f x) rfl).symm
  have hsame : ∀ x y : Dart n, Quot.mk r x = Quot.mk r y → f.SameCycle x y := by
    intro x y e
    let L : Quot r → Quotient (Equiv.Perm.SameCycle.setoid f) :=
      Quot.lift (Quotient.mk (Equiv.Perm.SameCycle.setoid f)) (by
        intro a b hab
        apply Quotient.sound
        have : b = f a := Subtype.ext hab
        show f.SameCycle a b
        rw [this]
        exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))
    exact Quotient.exact (congrArg L e)
  have h1 : ∀ x : Dart n, f x ≠ x := by
    intro x e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h2 : x.1.2 = x.1.1 := e'.1
    exact x.2.1 h2.symm
  have h2 : ∀ x : Dart n, f (f x) ≠ x := by
    intro x e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h3 : σ x.1.2 x.1.1 = x.1.1 := e'.1
    exact (hmem _ _).2 (l1_symm x.2) h3
  let g : Quot r × Fin 3 → Dart n := fun c => (f ^ c.2.val) c.1.out
  have ginj : Function.Injective g := by
    rintro ⟨c, i⟩ ⟨d, j⟩ e
    change (f ^ i.val) c.out = (f ^ j.val) d.out at e
    have hcd : c = d := by
      have := congrArg (Quot.mk r) e
      rwa [hpow, hpow, Quot.out_eq, Quot.out_eq] at this
    subst hcd
    have hij : i = j := by
      generalize c.out = x at e
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (exfalso
           simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at e
           first
             | exact h1 x e
             | exact h1 x e.symm
             | exact h2 x e
             | exact h2 x e.symm
             | exact h1 x (f.injective e)
             | exact h1 x (f.injective e).symm)
    rw [hij]
  have hcard : Nat.card (Quot r × Fin 3) = 3 * faces n σ := by
    rw [Nat.card_prod, Nat.card_fin, hF, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [← hcard]
    exact Nat.card_le_card_of_injective g ginj
  · intro tri
    have h3 : f ^ 3 = 1 := by
      ext1 x
      have t1 := tri _ _ x.2
      have t2 := tri _ _ (hstep x)
      rw [t1] at t2
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      apply Subtype.ext
      show (σ (σ x.1.2 x.1.1) x.1.2, σ (σ (σ x.1.2 x.1.1) x.1.2) (σ x.1.2 x.1.1)) = x.1
      rw [t1]
      exact Prod.ext rfl t2
    have gsurj : Function.Surjective g := by
      intro p
      obtain ⟨k, hk⟩ := (hsame (Quot.mk r p).out p (Quot.out_eq _)).exists_nat_pow_eq
      refine ⟨(Quot.mk r p, ⟨k % 3, Nat.mod_lt _ (by omega)⟩), ?_⟩
      show (f ^ (k % 3)) (Quot.mk r p).out = p
      rw [← pow_eq_pow_mod k h3]
      exact hk
    rw [← hcard]
    exact Nat.card_eq_of_bijective g ⟨ginj, gsurj⟩

end Pth

namespace Del
open Equiv

theorem inv_pow {X : Type} (f : Perm X) (P : X → Prop) (hP : ∀ x, P (f x) ↔ P x) (i : ℕ) (x : X) : P ((f ^ i) x) ↔ P x := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih => rw [pow_succ', Perm.mul_apply, hP]; exact ih

theorem fix_mul {X : Type} (f : Perm X) {x : X} {k : ℕ} (h : (f ^ k) x = x) (j : ℕ) : (f ^ (k * j)) x = x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, h, ih]

/-- Orbits of length exactly `k` inside an invariant set. -/
theorem count_free {X : Type} [Finite X] (f : Perm X) (P : X → Prop) (hP : ∀ x, P (f x) ↔ P x) (k : ℕ) (hk : 0 < k)
    (hf : ∀ x, P x → (f ^ k) x = x) (fr : ∀ x, P x → ∀ i, 0 < i → i < k → (f ^ i) x ≠ x) :
    k * Nat.card {c : Quotient (Perm.SameCycle.setoid f) // P c.out} = Nat.card {x // P x} := by
  classical
  let S := Perm.SameCycle.setoid f
  have hpow : ∀ (i : ℕ) (x : X), Quotient.mk S ((f ^ i) x) = Quotient.mk S x := fun i x =>
    Quotient.sound ((Perm.sameCycle_pow_left).2 (Perm.SameCycle.refl _ _))
  have hout : ∀ c : Quotient S, Quotient.mk S c.out = c := Quotient.out_eq
  let g : {c : Quotient S // P c.out} × Fin k → {x // P x} := fun c => ⟨(f ^ c.2.val) c.1.1.out, (inv_pow f P hP _ _).2 c.1.2⟩
  have le : ∀ (x : X), P x → ∀ i j : ℕ, i ≤ j → j < k → (f ^ i) x = (f ^ j) x → i = j := by
    intro x hx i j h1 h2 e
    by_contra c
    apply fr x hx (j - i) (by omega) (by omega)
    apply (f ^ i).injective
    rw [← Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega, e]
  have inj : Function.Injective g := by
    rintro ⟨⟨c, hc⟩, i⟩ ⟨⟨d, hd⟩, j⟩ e
    have e : (f ^ i.val) c.out = (f ^ j.val) d.out := congrArg Subtype.val e
    have cd : c = d := by
      have := congrArg (Quotient.mk S) e
      rwa [hpow, hpow, hout, hout] at this
    subst cd
    have : i = j := by
      apply Fin.ext
      rcases Nat.le_total i.val j.val with h | h
      · exact le _ hc _ _ h j.isLt e
      · exact (le _ hc _ _ h i.isLt e.symm).symm
    rw [this]
  have sur : Function.Surjective g := by
    rintro ⟨x, hx⟩
    have sc : f.SameCycle (Quotient.mk S x).out x := Quotient.exact (hout _)
    obtain ⟨i, hi⟩ := sc.exists_nat_pow_eq
    have hc : P (Quotient.mk S x).out := by rw [← inv_pow f P hP i, hi]; exact hx
    refine ⟨(⟨_, hc⟩, ⟨i % k, Nat.mod_lt _ hk⟩), Subtype.ext ?_⟩
    show (f ^ (i % k)) _ = x
    conv_rhs => rw [← hi, ← Nat.div_add_mod i k, Nat.add_comm, pow_add, Perm.mul_apply, fix_mul f (hf _ hc)]
  have := Nat.card_eq_of_bijective g ⟨inj, sur⟩
  rw [Nat.card_prod, Nat.card_fin, Nat.mul_comm] at this
  exact this

theorem count_mix {X : Type} [Finite X] (f : Perm X) (Q : X → Prop) (hQ : ∀ x, Q (f x) ↔ Q x)
    (h1 : ∀ x, f x ≠ x) (h2 : ∀ x, f (f x) ≠ x) (h3 : ∀ x, ¬ Q x → f (f (f x)) = x) (h4 : ∀ x, Q x → f (f (f (f x))) = x) :
    12 * Nat.card (Quotient (Perm.SameCycle.setoid f)) = 4 * Nat.card X - Nat.card {x // Q x} := by
  classical
  have p1 : ∀ x, (f ^ 1) x = f x := fun x => rfl
  have p2 : ∀ x, (f ^ 2) x = f (f x) := fun x => rfl
  have p3 : ∀ x, (f ^ 3) x = f (f (f x)) := fun x => rfl
  have p4 : ∀ x, (f ^ 4) x = f (f (f (f x))) := fun x => rfl
  have a := count_free f Q hQ 4 (by omega) (fun x hx => by rw [p4]; exact h4 x hx) (by
    intro x hx i i0 i4
    interval_cases i
    · rw [p1]; exact h1 x
    · rw [p2]; exact h2 x
    · rw [p3]; intro e
      have := h4 x hx
      rw [e] at this; exact h1 x this)
  have b := count_free f (fun x => ¬ Q x) (fun x => not_congr (hQ x)) 3 (by omega) (fun x hx => by rw [p3]; exact h3 x hx) (by
    intro x hx i i0 i4
    interval_cases i
    · rw [p1]; exact h1 x
    · rw [p2]; exact h2 x)
  have c := Nat.card_congr (Equiv.sumCompl (fun c : Quotient (Perm.SameCycle.setoid f) => Q c.out))
  have d := Nat.card_congr (Equiv.sumCompl Q)
  rw [Nat.card_sum] at c d
  omega

end Del

namespace CycBridge
open Equiv CycDefs

theorem pow_mul_fix {X : Type} (φ : Perm X) {x : X} {n : ℕ} (h : (φ ^ n) x = x) :
    ∀ j : ℕ, (φ ^ (n * j)) x = x
  | 0 => by simp
  | j + 1 => by rw [Nat.mul_succ, pow_add, Perm.mul_apply, h, pow_mul_fix φ h j]

theorem pow_mod_fix {X : Type} (φ : Perm X) {x : X} {n : ℕ} (h : (φ ^ n) x = x) (k : ℕ) :
    (φ ^ k) x = (φ ^ (k % n)) x := by
  conv_lhs => rw [← Nat.div_add_mod k n]
  rw [add_comm, pow_add, Perm.mul_apply, pow_mul_fix φ h]

/-- A permutation without fixed points or 2-cycles, all of whose orbits are triangles except one
orbit of length four, has `(card - 1) / 3` orbits. -/
theorem count_quad {X : Type} [Finite X] (φ : Perm X) (q : X)
    (h1 : ∀ x, φ x ≠ x) (h2 : ∀ x, φ (φ x) ≠ x) (h4 : (φ ^ 4) q = q)
    (h3 : ∀ x, ¬ φ.SameCycle q x → (φ ^ 3) x = x) :
    3 * Nat.card (Quotient (Perm.SameCycle.setoid φ)) + 1 = Nat.card X := by
  classical
  have hfin := Fintype.ofFinite X
  let S := Perm.SameCycle.setoid φ
  have hpow : ∀ (k : ℕ) (x : X), (Quotient.mk S ((φ ^ k) x)) = Quotient.mk S x := fun k x =>
    Quotient.sound ((Perm.sameCycle_pow_left).2 (Perm.SameCycle.refl _ _))
  have hq4 : ∀ x, φ.SameCycle q x → (φ ^ 4) x = x := by
    intro x hx
    obtain ⟨i, rfl⟩ := hx.exists_nat_pow_eq
    rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, h4]
  have hout : ∀ c : Quotient S, Quotient.mk S c.out = c := Quotient.out_eq
  let c0 : Quotient S := Quotient.mk S q
  let o := c0.out
  have ho : φ.SameCycle q o := (Quotient.exact (hout c0)).symm
  have ho4 := hq4 o ho
  -- the three powers below 3 differ from the third power on the quad orbit
  have hsimp : ∀ x : X, (φ ^ 4) x = x →
      (φ ^ 3) x ≠ x ∧ (φ ^ 3) x ≠ φ x ∧ (φ ^ 3) x ≠ φ (φ x) := by
    intro x hx
    have e4 : φ ((φ ^ 3) x) = x := by rw [← Perm.mul_apply, ← pow_succ']; exact hx
    have e3 : (φ ^ 3) x = φ (φ (φ x)) := by simp [pow_succ, Perm.mul_apply]
    refine ⟨fun e => h1 x (by rw [e] at e4; exact e4), fun e => ?_, fun e => ?_⟩
    · rw [e3] at e
      exact h2 x (φ.injective e)
    · rw [e3] at e
      exact h1 x (φ.injective (φ.injective e))
  let m := (φ ^ 3) o
  let g : Quotient S × Fin 3 → X := fun c => (φ ^ c.2.val) c.1.out
  have ginj : Function.Injective g := by
    rintro ⟨c, i⟩ ⟨d, j⟩ e
    change (φ ^ i.val) c.out = (φ ^ j.val) d.out at e
    have hcd : c = d := by
      have := congrArg (Quotient.mk S) e
      rwa [hpow, hpow, hout, hout] at this
    subst hcd
    have hij : i = j := by
      generalize c.out = x at e
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (exfalso
           simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply, Perm.one_apply] at e
           first
             | exact h1 x e
             | exact h1 x e.symm
             | exact h2 x e
             | exact h2 x e.symm
             | exact h1 x (φ.injective e)
             | exact h1 x (φ.injective e).symm)
    rw [hij]
  have gne : ∀ c, g c ≠ m := by
    rintro ⟨c, i⟩ e
    change (φ ^ i.val) c.out = (φ ^ 3) o at e
    have hc : c = c0 := by
      have := congrArg (Quotient.mk S) e
      rwa [hpow, hpow, hout, hout] at this
    subst hc
    obtain ⟨n1, n2, n3⟩ := hsimp o ho4
    fin_cases i
    · exact n1 (by simpa using e.symm)
    · exact n2 (by simpa using e.symm)
    · exact n3 (by simpa [pow_succ, Perm.mul_apply] using e.symm)
  have gsurj : ∀ p, p ≠ m → ∃ c, g c = p := by
    intro p hp
    let c := Quotient.mk S p
    have hsc : φ.SameCycle c.out p := Quotient.exact (hout c)
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    by_cases hqc : φ.SameCycle q c.out
    · have hcc : c = c0 := by
        rw [← hout c]; exact (Quotient.sound hqc).symm
      have h4c := hq4 _ hqc
      rw [pow_mod_fix φ h4c] at hk
      have hlt : k % 4 < 4 := Nat.mod_lt _ (by omega)
      by_cases h3' : k % 4 = 3
      · exfalso; apply hp
        rw [← hk, h3']
        show (φ ^ 3) c.out = (φ ^ 3) c0.out
        rw [hcc]
      · exact ⟨(c, ⟨k % 4, by omega⟩), hk⟩
    · have h3c := h3 _ hqc
      rw [pow_mod_fix φ h3c] at hk
      exact ⟨(c, ⟨k % 3, Nat.mod_lt _ (by omega)⟩), hk⟩
  let g' : Quotient S × Fin 3 → {x : X // x ≠ m} := fun c => ⟨g c, gne c⟩
  have hbij : Function.Bijective g' := by
    refine ⟨fun a b e => ginj (congrArg Subtype.val e), fun p => ?_⟩
    obtain ⟨c, hc⟩ := gsurj p.1 p.2
    exact ⟨c, Subtype.ext hc⟩
  have hc := Nat.card_eq_of_bijective g' hbij
  rw [Nat.card_prod, Nat.card_fin] at hc
  have hsub : Nat.card {x : X // x ≠ m} + 1 = Nat.card X := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨m⟩
    omega
  have hS : Nat.card (Quotient (Perm.SameCycle.setoid φ)) = Nat.card (Quotient S) := rfl
  omega

/-- Adjacency in the complement of the path `0, 1, …, n-1`. -/
private def A (n : ℕ) (v u : Fin n) : Prop := v ≠ u ∧ v.val + 1 ≠ u.val ∧ u.val + 1 ≠ v.val

/-- The edge `{0, n-1}` that closes the path into the cycle. -/
private def Del (n : ℕ) (v u : Fin n) : Prop := (v.val = 0 ∧ u.val = n - 1) ∨ (v.val = n - 1 ∧ u.val = 0)

theorem cadj_iff {n : ℕ} (hn : 3 ≤ n) (v u : Fin n) :
    (v ≠ u ∧ (v.val + 1) % n ≠ u.val ∧ (u.val + 1) % n ≠ v.val) ↔ (A n v u ∧ ¬ Del n v u) := by
  have hv := v.isLt
  have hu := u.isLt
  rw [next_eq hv, next_eq hu]
  simp only [A, Del, ne_eq, Fin.ext_iff]
  split_ifs <;> omega

open Classical in
/-- The rotation at `v` with the deleted neighbour skipped. -/
private noncomputable def rho {n : ℕ} (τ : Fin n → Perm (Fin n)) (v u : Fin n) : Fin n :=
  if Del n v (τ v u) then τ v (τ v u) else τ v u

/-- A triangular rotation system of the path complement, with the edge joining the ends of the
path deleted, is a rotation system of the cycle complement with one face of length four and all
other faces triangles. -/
theorem cycle_of_tri {n : ℕ} (hn : 8 ≤ n) (τ : Fin n → Perm (Fin n))
    (cyc : ∀ v, (τ v).IsCycle)
    (supp : ∀ v u, τ v u ≠ u ↔ A n v u)
    (tri : ∀ u v, A n u v → τ (τ v u) v = u) :
    ∃ r : Perm (Dart n), IsRotation r ∧ 3 * faces r + 1 = n * (n - 3) := by
  classical
  have hn3 : 3 ≤ n := by omega
  have Asymm : ∀ {a b : Fin n}, A n a b → A n b a := fun h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩
  have Anext : ∀ {v u : Fin n}, A n v u → A n v (τ v u) := by
    intro v u h
    have h1 : τ v u ≠ u := (supp v u).2 h
    exact (supp v _).1 (fun e => h1 ((τ v).injective e))
  have Dunique : ∀ {v x y : Fin n}, Del n v x → Del n v y → x = y := by
    intro v x y hx hy
    apply Fin.ext
    simp only [Del] at hx hy
    omega
  have rho_ok : ∀ v u, A n v u → ¬ Del n v u → A n v (rho τ v u) ∧ ¬ Del n v (rho τ v u) := by
    intro v u h _
    unfold rho
    by_cases hx : Del n v (τ v u)
    · rw [if_pos hx]
      have hA1 := Anext h
      refine ⟨Anext hA1, fun hy => ?_⟩
      exact (supp v _).2 hA1 (Dunique hx hy).symm
    · rw [if_neg hx]
      exact ⟨Anext h, hx⟩
  have rho_inj : ∀ v a b, ¬ Del n v a → ¬ Del n v b → rho τ v a = rho τ v b → a = b := by
    intro v a b ha hb e
    unfold rho at e
    by_cases hx : Del n v (τ v a) <;> by_cases hy : Del n v (τ v b) <;>
      simp only [hx, hy, ↓reduceIte] at e
    · exact (τ v).injective ((τ v).injective e)
    · exact (hb (by rw [← (τ v).injective e]; exact hx)).elim
    · exact (ha (by rw [(τ v).injective e]; exact hy)).elim
    · exact (τ v).injective e
  have hd : ∀ d : Dart n, A n d.val.1 d.val.2 ∧ ¬ Del n d.val.1 d.val.2 :=
    fun d => (cadj_iff hn3 _ _).1 d.property
  let r0 : Dart n → Dart n := fun d =>
    ⟨(d.val.1, rho τ d.val.1 d.val.2), (cadj_iff hn3 _ _).2 (rho_ok _ _ (hd d).1 (hd d).2)⟩
  have r0inj : Function.Injective r0 := by
    intro a b e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h1 : a.val.1 = b.val.1 := e'.1
    have h2 : rho τ a.val.1 a.val.2 = rho τ b.val.1 b.val.2 := e'.2
    rw [h1] at h2
    have h3 := rho_inj _ _ _ (by rw [← h1]; exact (hd a).2) (hd b).2 h2
    exact Subtype.ext (Prod.ext h1 h3)
  obtain ⟨r, hr⟩ : ∃ r : Perm (Dart n), ∀ d, (r d).val = (d.val.1, rho τ d.val.1 d.val.2) :=
    ⟨Equiv.ofBijective r0 (Finite.injective_iff_bijective.mp r0inj), fun d => rfl⟩
  -- the rotation
  have rot : IsRotation r := by
    refine ⟨fun d => by rw [hr], fun d e hde => ?_⟩
    obtain ⟨v, hv⟩ : ∃ v, d.val.1 = v := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, d.val.2 = a := ⟨_, rfl⟩
    have hAa : A n v a := by rw [← hv, ← ha]; exact (hd d).1
    have nb : ∀ i : ℕ, A n v ((τ v ^ i) a) := by
      intro i
      induction i with
      | zero => exact hAa
      | succ i ih => rw [pow_succ', Perm.mul_apply]; exact Anext ih
    have key : ∀ i : ℕ,
        (¬ Del n v ((τ v ^ i) a) → ∃ j : ℕ, ((r ^ j) d).val = (v, (τ v ^ i) a)) ∧
        (¬ Del n v ((τ v ^ (i + 1)) a) → ∃ j : ℕ, ((r ^ j) d).val = (v, (τ v ^ (i + 1)) a)) := by
      intro i
      induction i with
      | zero =>
        refine ⟨fun _ => ⟨0, by simp only [pow_zero, Perm.one_apply]; exact Prod.ext hv ha⟩,
          fun h => ⟨1, ?_⟩⟩
        simp only [zero_add, pow_one] at h ⊢
        rw [hr, hv, ha]
        unfold rho
        rw [if_neg h]
      | succ i ih =>
        refine ⟨ih.2, fun h => ?_⟩
        by_cases hy : Del n v ((τ v ^ (i + 1)) a)
        · have hx : ¬ Del n v ((τ v ^ i) a) := by
            intro hx
            have h3 := Dunique hx hy
            rw [pow_succ', Perm.mul_apply] at h3
            exact (supp v _).2 (nb i) h3.symm
          obtain ⟨j, hj⟩ := ih.1 hx
          refine ⟨j + 1, ?_⟩
          rw [pow_succ', Perm.mul_apply, hr, hj]
          have h4 : rho τ v ((τ v ^ i) a) = (τ v ^ (i + 1 + 1)) a := by
            unfold rho
            rw [← Perm.mul_apply (τ v) (τ v ^ i), ← pow_succ', if_pos hy, pow_succ' _ (i + 1),
              Perm.mul_apply]
          rw [h4]
        · obtain ⟨j, hj⟩ := ih.2 hy
          refine ⟨j + 1, ?_⟩
          rw [pow_succ', Perm.mul_apply, hr, hj]
          have h4 : rho τ v ((τ v ^ (i + 1)) a) = (τ v ^ (i + 1 + 1)) a := by
            unfold rho
            rw [← Perm.mul_apply (τ v) (τ v ^ (i + 1)), ← pow_succ', if_neg h]
          rw [h4]
    obtain ⟨b, hb⟩ : ∃ b, e.val.2 = b := ⟨_, rfl⟩
    have he1 : e.val.1 = v := hde ▸ hv
    have hAb : A n v b := by rw [← he1, ← hb]; exact (hd e).1
    have hDb : ¬ Del n v b := by rw [← he1, ← hb]; exact (hd e).2
    obtain ⟨i, hi⟩ := (cyc v).exists_pow_eq ((supp v a).2 hAa) ((supp v b).2 hAb)
    obtain ⟨j, hj⟩ := (key i).1 (by rw [hi]; exact hDb)
    refine ⟨(j : ℤ), ?_⟩
    rw [zpow_natCast]
    apply Subtype.ext
    rw [hj, hi]
    exact Prod.ext he1.symm hb.symm
  -- the faces
  refine ⟨r, rot, ?_⟩
  have hφ : ∀ x : Dart n, ((r * reversal n) x).val = (x.val.2, rho τ x.val.2 x.val.1) := by
    intro x
    rw [Perm.mul_apply, hr]
    rfl
  obtain ⟨F, hF⟩ : ∃ F : Fin n × Fin n → Fin n × Fin n, ∀ p, F p = (p.2, τ p.2 p.1) :=
    ⟨_, fun _ => rfl⟩
  have T2 : ∀ p : Fin n × Fin n, A n p.1 p.2 → F (F (F p)) = p := by
    rintro ⟨u, v⟩ h
    have t1 := tri u v h
    have t2 := tri v (τ v u) (Anext (Asymm h))
    rw [t1] at t2
    rw [hF, hF, hF]
    simp only [t1, t2]
  obtain ⟨z, hz⟩ : ∃ z : Fin n, z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Fin n, N.val = n - 1 := ⟨⟨n - 1, by omega⟩, rfl⟩
  have hAzN : A n z N := by simp only [A, ne_eq, Fin.ext_iff, hz, hN]; omega
  have DzN : Del n z N := Or.inl ⟨hz, hN⟩
  have DNz : Del n N z := Or.inr ⟨hN, hz⟩
  obtain ⟨c, hc⟩ : ∃ c, τ N z = c := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d, τ z N = d := ⟨_, rfl⟩
  have hANc : A n N c := hc ▸ Anext (Asymm hAzN)
  have hAzd : A n z d := hdd ▸ Anext hAzN
  have ncz : ¬ Del n c z := by
    have := hANc.1; simp only [Del, ne_eq, Fin.ext_iff, hz, hN] at this ⊢; omega
  have nzd : ¬ Del n z d := by
    have h1 : τ z N ≠ N := (supp z N).2 hAzN
    rw [hdd] at h1
    simp only [Del, ne_eq, Fin.ext_iff, hz, hN] at h1 ⊢; omega
  have ndN : ¬ Del n d N := by
    have := hAzd.1; simp only [Del, ne_eq, Fin.ext_iff, hz, hN] at this ⊢; omega
  have nNc : ¬ Del n N c := by
    have h1 : τ N z ≠ z := (supp N z).2 (Asymm hAzN)
    rw [hc] at h1
    simp only [Del, ne_eq, Fin.ext_iff, hz, hN] at h1 ⊢; omega
  have f2 : F (N, c) = (c, z) := by
    rw [hF]; have := tri z N hAzN; rw [hc] at this; simp only [this]
  have f1 : F (z, N) = (N, c) := by rw [hF, hc]
  have f3 : F (c, z) = (z, N) := by have := T2 (z, N) hAzN; rwa [f1, f2] at this
  have f4 : F (N, z) = (z, d) := by rw [hF, hdd]
  have f5 : F (z, d) = (d, N) := by
    rw [hF]; have := tri N z (Asymm hAzN); rw [hdd] at this; simp only [this]
  have f6 : F (d, N) = (N, z) := by have := T2 (N, z) (Asymm hAzN); rwa [f4, f5] at this
  have g3 : τ z c = N := by have := congrArg Prod.snd f3; rwa [hF] at this
  have g2 : τ c N = z := by have := congrArg Prod.snd f2; rwa [hF] at this
  have g5 : τ d z = N := by have := congrArg Prod.snd f5; rwa [hF] at this
  have g6 : τ N d = z := by have := congrArg Prod.snd f6; rwa [hF] at this
  have r1 : rho τ z c = d := by unfold rho; rw [g3, if_pos DzN, hdd]
  have r2 : rho τ d z = N := by unfold rho; rw [g5, if_neg ndN]
  have r3 : rho τ N d = c := by unfold rho; rw [g6, if_pos DNz, hc]
  have r4 : rho τ c N = z := by unfold rho; rw [g2, if_neg ncz]
  set φ := r * reversal n with hφdef
  have q1 : ∀ x : Dart n, x.val = (c, z) → (φ x).val = (z, d) := by
    intro x hx; rw [hφ, hx]; simp only [r1]
  have q2 : ∀ x : Dart n, x.val = (z, d) → (φ x).val = (d, N) := by
    intro x hx; rw [hφ, hx]; simp only [r2]
  have q3 : ∀ x : Dart n, x.val = (d, N) → (φ x).val = (N, c) := by
    intro x hx; rw [hφ, hx]; simp only [r3]
  have q4 : ∀ x : Dart n, x.val = (N, c) → (φ x).val = (c, z) := by
    intro x hx; rw [hφ, hx]; simp only [r4]
  let InQ : Fin n × Fin n → Prop := fun p => p = (c, z) ∨ p = (z, d) ∨ p = (d, N) ∨ p = (N, c)
  have delpair : ∀ p : Fin n × Fin n, Del n p.1 p.2 → p = (z, N) ∨ p = (N, z) := by
    rintro ⟨u, v⟩ h
    simp only [Del] at h
    simp only [Prod.mk.injEq, Fin.ext_iff, hz, hN]
    omega
  have Lnq : ∀ x : Dart n, ¬ InQ x.val → (φ x).val = F x.val ∧ ¬ InQ (φ x).val := by
    intro x hx
    have hp := hd x
    have t := T2 x.val hp.1
    have hnd : ¬ Del n (F x.val).1 (F x.val).2 := by
      intro h
      rcases delpair _ h with e | e
      · rw [e, f1, f2] at t; exact hx (Or.inl t.symm)
      · rw [e, f4, f5] at t; exact hx (Or.inr (Or.inr (Or.inl t.symm)))
    have hval : (φ x).val = F x.val := by
      rw [hφ, hF]
      rw [hF] at hnd
      unfold rho
      rw [if_neg hnd]
    refine ⟨hval, fun hq => ?_⟩
    rw [hval] at hq
    rcases hq with e | e | e | e
    · rw [e, f3, f1] at t; exact hx (Or.inr (Or.inr (Or.inr t.symm)))
    · rw [e, f5, f6] at t; exact hp.2 (by rw [← t]; exact DNz)
    · rw [e, f6, f4] at t; exact hx (Or.inr (Or.inl t.symm))
    · rw [e, f2, f3] at t; exact hp.2 (by rw [← t]; exact DzN)
  obtain ⟨q, hqv⟩ : ∃ q : Dart n, q.val = (c, z) :=
    ⟨⟨(c, z), (cadj_iff hn3 _ _).2 ⟨by show A n c z; rw [← g2]; exact Anext (Asymm hANc), ncz⟩⟩,
      rfl⟩
  have e1 := q1 q hqv
  have e2 := q2 _ e1
  have e3 := q3 _ e2
  have e4 := q4 _ e3
  have h4 : (φ ^ 4) q = q := by
    apply Subtype.ext
    simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply]
    rw [e4, hqv]
  have h1 : ∀ x, φ x ≠ x := by
    intro x e
    have h := congrArg (fun y : Dart n => y.val.1) e
    simp only [hφ] at h
    exact (hd x).1.1 h.symm
  have h2 : ∀ x, φ (φ x) ≠ x := by
    intro x e
    by_cases hx : InQ x.val
    · rcases hx with hx | hx | hx | hx
      · have h := q2 _ (q1 _ hx); rw [e, hx] at h
        have h' := congrArg (fun p : Fin n × Fin n => p.2.val) h
        simp only [hz, hN] at h'; omega
      · have h := q3 _ (q2 _ hx); rw [e, hx] at h
        have h' := congrArg (fun p : Fin n × Fin n => p.1.val) h
        simp only [hz, hN] at h'; omega
      · have h := q4 _ (q3 _ hx); rw [e, hx] at h
        have h' := congrArg (fun p : Fin n × Fin n => p.2.val) h
        simp only [hz, hN] at h'; omega
      · have h := q1 _ (q4 _ hx); rw [e, hx] at h
        have h' := congrArg (fun p : Fin n × Fin n => p.1.val) h
        simp only [hz, hN] at h'; omega
    · obtain ⟨v1, n1⟩ := Lnq x hx
      obtain ⟨v2, -⟩ := Lnq _ n1
      rw [e, v1] at v2
      have t := T2 x.val (hd x).1
      rw [← v2, hF] at t
      exact (hd x).1.1 (congrArg Prod.fst t).symm
  have h3 : ∀ x, ¬ φ.SameCycle q x → (φ ^ 3) x = x := by
    intro x hx
    by_cases hQ : InQ x.val
    · exfalso
      apply hx
      rcases hQ with h | h | h | h
      · refine ⟨((0 : ℕ) : ℤ), Subtype.ext ?_⟩
        rw [zpow_natCast, pow_zero, Perm.one_apply, hqv, h]
      · refine ⟨((1 : ℕ) : ℤ), Subtype.ext ?_⟩
        rw [zpow_natCast, pow_one, e1, h]
      · refine ⟨((2 : ℕ) : ℤ), Subtype.ext ?_⟩
        rw [zpow_natCast]
        simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply]
        rw [e2, h]
      · refine ⟨((3 : ℕ) : ℤ), Subtype.ext ?_⟩
        rw [zpow_natCast]
        simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply]
        rw [e3, h]
    · obtain ⟨v1, n1⟩ := Lnq x hQ
      obtain ⟨v2, n2⟩ := Lnq _ n1
      obtain ⟨v3, -⟩ := Lnq _ n2
      apply Subtype.ext
      have h33 : (φ ^ 3) x = φ (φ (φ x)) := by simp [pow_succ, Perm.mul_apply]
      rw [h33, v3, v2, v1]
      exact T2 x.val (hd x).1
  have hc4 := count_quad φ q h1 h2 h4 h3
  rw [dart_card hn] at hc4
  exact hc4

end CycBridge
end

section
/-!
# Rotation systems on the complements of the eight- and ten-cycles

The explicit rotations give genera one and three. On ten vertices a
genus-two rotation would have one quadrilateral and twenty-two triangles.
The quadrilateral cases are excluded by completing their triangular faces.
-/

namespace OMA.OeisA394083SmallCases

open CycDefs Function

private abbrev Adj {n : ℕ} (a b : Fin n) : Prop :=
  a ≠ b ∧ (a.val + 1) % n ≠ b.val ∧ (b.val + 1) % n ≠ a.val

private def tableMap {n : ℕ} (t : Fin n → Fin n → Fin n)
    (h : ∀ a b, Adj a b → Adj a (t a b)) (d : Dart n) : Dart n :=
  ⟨(d.val.1, t d.val.1 d.val.2), h _ _ d.property⟩

private noncomputable def tablePerm {n : ℕ} (f : Dart n → Dart n)
    (hi : Function.Injective f) : Equiv.Perm (Dart n) :=
  Equiv.ofBijective f ⟨hi, Finite.injective_iff_surjective.mp hi⟩

private theorem table_isRotation {n : ℕ} (f : Dart n → Dart n) (hi : Function.Injective f)
    (htail : ∀ d, (f d).val.1 = d.val.1)
    (hreach : ∀ d e : Dart n, d.val.1 = e.val.1 → ∃ k : Fin n, f^[k.val] d = e) :
    IsRotation (tablePerm f hi) := by
  refine ⟨htail, ?_⟩
  intro d e h
  obtain ⟨k, hk⟩ := hreach d e h
  have : ((tablePerm f hi) ^ k.val) d = e := by
    rw [Equiv.Perm.coe_pow]
    exact hk
  rw [← this]
  exact (Equiv.Perm.SameCycle.refl _ _).pow_right

/-- A list of orbit representatives can be checked using bounded walks. -/
private theorem faces_of_representatives {n m b : ℕ} (r : Equiv.Perm (Dart n))
    (rep : Fin m → Dart n)
    (hreturn : ∀ i, ∃ k : Fin (b + 1), 0 < k.val ∧
      ((r * reversal n : Equiv.Perm (Dart n)) : Dart n → Dart n)^[k.val] (rep i) = rep i)
    (hseparate : ∀ i j (k : Fin b),
      ((r * reversal n : Equiv.Perm (Dart n)) : Dart n → Dart n)^[k.val] (rep i) = rep j → i = j)
    (hcover : ∀ d, ∃ (i : Fin m) (k : Fin b),
      ((r * reversal n : Equiv.Perm (Dart n)) : Dart n → Dart n)^[k.val] (rep i) = d) :
    faces r = m := by
  let ψ := r * reversal n
  let cls : Dart n → Quotient (Equiv.Perm.SameCycle.setoid ψ) := Quotient.mk _
  let labels : Fin m → Quotient (Equiv.Perm.SameCycle.setoid ψ) := cls ∘ rep
  have hinj : Function.Injective labels := by
    intro i j h
    have hc : ψ.SameCycle (rep i) (rep j) := Quotient.exact h
    obtain ⟨k, hk⟩ := hc.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hk
    obtain ⟨l, hlpos, hl⟩ := hreturn i
    have hper : IsPeriodicPt (ψ : Dart n → Dart n) l.val (rep i) := hl
    have hmod : k % l.val < b := (Nat.mod_lt _ hlpos).trans_le (Nat.le_of_lt_succ l.isLt)
    exact hseparate i j ⟨k % l.val, hmod⟩ ((hper.iterate_mod_apply k).trans hk)
  have hsurj : Function.Surjective labels := by
    intro q
    obtain ⟨i, k, hk⟩ := hcover q.out
    have heq : (ψ ^ k.val) (rep i) = q.out := by
      rw [Equiv.Perm.coe_pow]
      exact hk
    refine ⟨i, (Quotient.sound ?_).trans q.out_eq⟩
    change ψ.SameCycle (rep i) q.out
    rw [← heq]
    exact (Equiv.Perm.SameCycle.refl _ _).pow_right
  exact (Nat.card_congr (Equiv.ofBijective labels ⟨hinj, hsurj⟩)).symm.trans (Nat.card_fin m)

private def table8 : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 0, 6, 5, 3, 2, 4, 0],
    ![0, 0, 0, 6, 7, 3, 4, 5],
    ![5, 0, 0, 0, 6, 7, 0, 4],
    ![7, 5, 0, 0, 0, 0, 1, 6],
    ![1, 6, 7, 0, 0, 0, 2, 0],
    ![3, 7, 0, 1, 0, 0, 0, 2],
    ![2, 3, 4, 0, 1, 0, 0, 0],
    ![0, 3, 5, 4, 2, 1, 0, 0]]

private def table10 : Fin 10 → Fin 10 → Fin 10 :=
  ![![0, 0, 6, 8, 7, 2, 4, 3, 5, 0],
    ![0, 0, 0, 6, 8, 7, 9, 4, 3, 5],
    ![4, 0, 0, 0, 9, 8, 0, 5, 6, 7],
    ![7, 8, 0, 0, 0, 9, 1, 5, 0, 6],
    ![6, 7, 8, 0, 0, 0, 9, 0, 1, 2],
    ![8, 9, 7, 0, 0, 0, 0, 1, 2, 3],
    ![2, 3, 8, 9, 0, 0, 0, 0, 1, 4],
    ![4, 5, 9, 0, 1, 2, 0, 0, 0, 3],
    ![3, 4, 5, 1, 6, 0, 2, 0, 0, 0],
    ![0, 7, 4, 5, 6, 1, 3, 2, 0, 0]]

private def reps8 : Fin 12 → Fin 8 × Fin 8 :=
  ![(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3),
    (1, 4), (1, 5), (1, 6), (2, 4), (2, 6), (2, 7)]

private def reps10 : Fin 21 → Fin 10 × Fin 10 :=
  ![(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8),
    (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8),
    (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 9)]

private def rotation8 := tableMap table8 (by decide)
private def rotation10 := tableMap table10 (by decide)

private def representative8 (i : Fin 12) : Dart 8 :=
  ⟨reps8 i, (show ∀ j, Adj (reps8 j).1 (reps8 j).2 by decide) i⟩

private def representative10 (i : Fin 21) : Dart 10 :=
  ⟨reps10 i, (show ∀ j, Adj (reps10 j).1 (reps10 j).2 by decide) i⟩

set_option maxHeartbeats 0 in
private theorem embedding8 : HasEmbeddingGenus 8 1 := by
  have hi : Function.Injective rotation8 := by
    intro d e h
    exact (show ∀ d e, rotation8 d = rotation8 e → d = e by decide +kernel) d e h
  refine ⟨tablePerm rotation8 hi, table_isRotation rotation8 hi (fun _ => rfl) ?_, ?_⟩
  · decide +kernel
  · have hf := faces_of_representatives (tablePerm rotation8 hi) (b := 6) representative8
      (by change ∀ i, ∃ k : Fin 7, 0 < k.val ∧
            (rotation8 ∘ reverseDart)^[k.val] (representative8 i) = representative8 i
          decide +kernel)
      (by change ∀ i j (k : Fin 6),
            (rotation8 ∘ reverseDart)^[k.val] (representative8 i) = representative8 j → i = j
          decide +kernel)
      (by change ∀ d, ∃ (i : Fin 12) (k : Fin 6),
            (rotation8 ∘ reverseDart)^[k.val] (representative8 i) = d
          decide +kernel)
    rw [hf]
    decide

set_option maxHeartbeats 0 in
private theorem embedding10 : HasEmbeddingGenus 10 3 := by
  have hi : Function.Injective rotation10 := by
    intro d e h
    exact (show ∀ d e, rotation10 d = rotation10 e → d = e by decide +kernel) d e h
  refine ⟨tablePerm rotation10 hi, table_isRotation rotation10 hi (fun _ => rfl) ?_, ?_⟩
  · decide +kernel
  · have hf := faces_of_representatives (tablePerm rotation10 hi) (b := 10) representative10
      (by change ∀ i, ∃ k : Fin 11, 0 < k.val ∧
            (rotation10 ∘ reverseDart)^[k.val] (representative10 i) = representative10 i
          decide +kernel)
      (by change ∀ i j (k : Fin 10),
            (rotation10 ∘ reverseDart)^[k.val] (representative10 i) = representative10 j → i = j
          decide +kernel)
      (by change ∀ d, ∃ (i : Fin 21) (k : Fin 10),
            (rotation10 ∘ reverseDart)^[k.val] (representative10 i) = d
          decide +kernel)
    rw [hf]
    decide

section OrbitLengths

private abbrev Orbit {α : Type*} (p : Equiv.Perm α) :=
  Quotient (Equiv.Perm.SameCycle.setoid p)

private theorem period_eq_of_sameCycle {α : Type*} [Finite α] {p : Equiv.Perm α}
    {x y : α} (h : p.SameCycle x y) :
    minimalPeriod (p : α → α) x = minimalPeriod (p : α → α) y := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hk
  rw [← hk, minimalPeriod_apply_iterate (p.injective.mem_periodicPts x)]

private noncomputable def orbitIndex {α : Type*} [Finite α] (p : Equiv.Perm α) (x : α) :
    Fin (minimalPeriod (p : α → α) x) ≃ {y // p.SameCycle x y} := by
  let f : Fin (minimalPeriod (p : α → α) x) → {y // p.SameCycle x y} :=
    fun k => ⟨(p ^ k.val) x, (Equiv.Perm.SameCycle.refl p x).pow_right⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro j k h
    have he := congrArg Subtype.val h
    change (p ^ j.val) x = (p ^ k.val) x at he
    simp only [Equiv.Perm.coe_pow] at he
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod j.isLt k.isLt).mp he)
  · rintro ⟨y, hy⟩
    obtain ⟨k, hk⟩ := hy.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hk
    have hp := minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts x)
    refine ⟨⟨k % _, Nat.mod_lt _ hp⟩, Subtype.ext ?_⟩
    change (p ^ (k % minimalPeriod (p : α → α) x)) x = y
    rw [Equiv.Perm.coe_pow, iterate_mod_minimalPeriod_eq]
    exact hk

private theorem sum_orbit_lengths {α : Type*} [Fintype α] (p : Equiv.Perm α)
    [Fintype (Orbit p)] :
    ∑ q : Orbit p, minimalPeriod (p : α → α) q.out = Fintype.card α := by
  let cls : α → Orbit p := Quotient.mk _
  let fiberEquiv (q : Orbit p) :
      Fin (minimalPeriod (p : α → α) q.out) ≃ {x // cls x = q} :=
    (orbitIndex p q.out).trans <| Equiv.subtypeEquivRight fun x =>
      ⟨fun h => (Quotient.sound h).symm.trans q.out_eq,
        fun h => Quotient.exact (q.out_eq.trans h.symm)⟩
  let e := (Equiv.sigmaCongrRight fiberEquiv).trans (Equiv.sigmaFiberEquiv cls)
  simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr e

private theorem rotation_period10 {r : Equiv.Perm (Dart 10)} (hr : IsRotation r) (d : Dart 10) :
    minimalPeriod (r : Dart 10 → Dart 10) d = 7 := by
  have htail (k : ℕ) : ((r : Dart 10 → Dart 10)^[k] d).val.1 = d.val.1 := by
    induction k with
    | zero => rfl
    | succ k hk => rw [iterate_succ_apply', hr.1, hk]
  let e : Fin (minimalPeriod (r : Dart 10 → Dart 10) d) ≃
      {x : Dart 10 // x.val.1 = d.val.1} :=
    (orbitIndex r d).trans <| Equiv.subtypeEquivRight fun x =>
      ⟨fun h => by
          obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
          rw [Equiv.Perm.coe_pow] at hk
          rw [← hk, htail],
        fun h => hr.2 d x h.symm⟩
  have hcard : ∀ v : Fin 10, Fintype.card {x : Dart 10 // x.val.1 = v} = 7 := by decide
  exact (Fintype.card_fin _).symm.trans ((Fintype.card_congr e).trans (hcard d.val.1))

private theorem no_short_rotation10 {r : Equiv.Perm (Dart 10)} (hr : IsRotation r)
    (d : Dart 10) {k : ℕ} (h₁ : 0 < k) (h₂ : k < 7) :
    (r : Dart 10 → Dart 10)^[k] d ≠ d := by
  intro h
  have hp := IsPeriodicPt.minimalPeriod_le h₁ (show IsPeriodicPt (↑r) k d from h)
  rw [rotation_period10 hr] at hp
  omega

private abbrev facePerm {n : ℕ} (r : Equiv.Perm (Dart n)) := r * reversal n

private theorem face_tail {n : ℕ} {r : Equiv.Perm (Dart n)} (hr : IsRotation r) (d : Dart n) :
    (facePerm r d).val.1 = d.val.2 :=
  hr.1 (reverseDart d)

private theorem no_backtrack10 {r : Equiv.Perm (Dart 10)} (hr : IsRotation r) (d : Dart 10) :
    (facePerm r d).val.2 ≠ d.val.1 := by
  intro h
  have he : facePerm r d = reverseDart d := Subtype.ext (Prod.ext (face_tail hr d) h)
  exact no_short_rotation10 hr (reverseDart d) (k := 1) (by decide) (by decide) he

private theorem face_period_lower10 {r : Equiv.Perm (Dart 10)} (hr : IsRotation r) (d : Dart 10) :
    3 ≤ minimalPeriod (facePerm r : Dart 10 → Dart 10) d := by
  let p := facePerm r
  have hp := minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts d)
  by_contra! h
  change minimalPeriod (p : Dart 10 → Dart 10) d < 3 at h
  have he := iterate_minimalPeriod (f := (p : Dart 10 → Dart 10)) (x := d)
  rcases (show minimalPeriod (p : Dart 10 → Dart 10) d = 1 ∨
      minimalPeriod (p : Dart 10 → Dart 10) d = 2 from by omega) with h₁ | h₂
  · rw [h₁] at he
    have ht : (p d).val.1 = d.val.1 := congrArg (fun x : Dart 10 => x.val.1) he
    exact d.property.1 (ht.symm.trans (face_tail hr d))
  · rw [h₂] at he
    have ht : (p (p d)).val.1 = d.val.1 := congrArg (fun x : Dart 10 => x.val.1) he
    exact no_backtrack10 hr d ((face_tail hr (p d)).symm.trans ht)

private theorem face_bound10 {r : Equiv.Perm (Dart 10)} (hr : IsRotation r) :
    3 * faces r ≤ 70 := by
  let p := facePerm r
  let : Fintype (Orbit p) := Fintype.ofFinite _
  have hc : Fintype.card (Orbit p) = faces r := Nat.card_eq_fintype_card.symm
  have hsum : (∑ q : Orbit p, minimalPeriod (p : Dart 10 → Dart 10) q.out) = 70 :=
    (sum_orbit_lengths p).trans (by decide)
  calc
    3 * faces r = ∑ _ : Orbit p, 3 := by simp [← hc, Nat.mul_comm]
    _ ≤ ∑ q : Orbit p, minimalPeriod (p : Dart 10 → Dart 10) q.out :=
      Finset.sum_le_sum fun q _ => face_period_lower10 hr q.out
    _ = 70 := hsum

private theorem unique_length_four10 {r : Equiv.Perm (Dart 10)} (hr : IsRotation r)
    (hf : faces r = 23) :
    ∃ d : Dart 10, minimalPeriod (facePerm r : Dart 10 → Dart 10) d = 4 ∧
      ∀ e : Dart 10, ¬ (facePerm r).SameCycle d e →
        minimalPeriod (facePerm r : Dart 10 → Dart 10) e = 3 := by
  classical
  let p := facePerm r
  let : Fintype (Orbit p) := Fintype.ofFinite _
  let len (q : Orbit p) := minimalPeriod (p : Dart 10 → Dart 10) q.out
  have hlen (q : Orbit p) : 3 ≤ len q := face_period_lower10 hr q.out
  have hc : Fintype.card (Orbit p) = faces r := Nat.card_eq_fintype_card.symm
  have hsum : (∑ q : Orbit p, len q) = 70 := (sum_orbit_lengths p).trans (by decide)
  have hexcess : (∑ q : Orbit p, (len q - 3)) = 1 := by
    have hs : (∑ q : Orbit p, ((len q - 3) + 3)) = 70 := by
      simpa only [Nat.sub_add_cancel (hlen _)] using hsum
    simpa [Finset.sum_add_distrib, hc, hf] using hs
  obtain ⟨q, hq⟩ : ∃ q : Orbit p, 0 < len q - 3 := by
    by_contra! h
    have hz : (∑ q : Orbit p, (len q - 3)) = 0 :=
      Finset.sum_eq_zero fun q _ => Nat.eq_zero_of_le_zero (h q)
    omega
  have hqle : len q - 3 ≤ 1 := hexcess ▸ Finset.single_le_sum
    (f := fun q => len q - 3) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  have hq4 : len q = 4 := by omega
  have hrest : (∑ a ∈ Finset.univ.erase q, (len a - 3)) = 0 := by
    have hs := Finset.sum_erase_add (f := fun a => len a - 3) _ (Finset.mem_univ q)
    omega
  have hother (a : Orbit p) (ha : a ≠ q) : len a = 3 := by
    have hs : len a - 3 ≤ ∑ a ∈ Finset.univ.erase q, (len a - 3) :=
      Finset.single_le_sum (f := fun a => len a - 3) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩)
    have := hlen a
    omega
  refine ⟨q.out, hq4, fun e he => ?_⟩
  let a : Orbit p := Quotient.mk _ e
  have ha : a ≠ q := by
    intro h
    exact he (Quotient.exact (q.out_eq.trans h.symm))
  have he' : p.SameCycle a.out e := Quotient.exact a.out_eq
  exact (period_eq_of_sameCycle he').symm.trans (hother a ha)

end OrbitLengths

section TriangleSearch

private abbrev D := Dart 10
private abbrev Row := List (D × D)

private def mkDart (a b : Fin 10) : Option D :=
  if h : Adj a b then some ⟨(a, b), h⟩ else none

private theorem mkDart_eq (d : D) : mkDart d.val.1 d.val.2 = some d := by
  rcases d with ⟨⟨a, b⟩, h⟩
  change Adj a b at h
  exact dif_pos h

private def lookup : Row → D → Option D
  | [], _ => none
  | (d, e) :: rest, x => if x = d then some e else lookup rest x

private theorem lookup_none_iff (s : Row) (d : D) :
    lookup s d = none ↔ d ∉ s.map Prod.fst := by
  induction s with
  | nil => simp [lookup]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    by_cases h : d = a <;> simp [lookup, h, ih]

private theorem lookup_append_none (row s : Row) (d : D) :
    lookup (row ++ s) d = none ↔ d ∉ row.map Prod.fst ∧ lookup s d = none := by
  simp only [lookup_none_iff, List.map_append, List.mem_append, not_or]

private theorem eq_of_lookup {p : Equiv.Perm D} {s : Row}
    (hs : ∀ x ∈ s, p x.1 = x.2) {d e : D} (h : lookup s d = some e) : p d = e := by
  induction s with
  | nil => simp [lookup] at h
  | cons x rest ih =>
    rcases x with ⟨a, b⟩
    by_cases ha : d = a
    · subst a
      have he : b = e := by simpa [lookup] using h
      exact (hs _ (List.mem_cons_self ..)).trans he
    · exact ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) (by simpa [lookup, ha] using h)

/-- The two vertex labels give a dart index. The partial successor table
stores one seven-bit digit per index, with zero denoting an empty entry. -/
private def dartIndex (d : D) : Fin 100 := finProdFinEquiv d.val

private theorem dartIndex_injective : Function.Injective dartIndex :=
  fun _ _ h => Subtype.ext (finProdFinEquiv.injective h)

private def digit (s : ℕ) (i : Fin 100) : ℕ := (s >>> (7 * i.val)) % (2 ^ 7)

private def setDigit (s : ℕ) (i : Fin 100) (v : ℕ) : ℕ :=
  let k := 7 * i.val
  (s % (2 ^ k)) ||| (v <<< k) ||| ((s >>> (k + 7)) <<< (k + 7))

private theorem digit_set (s v : ℕ) (i j : Fin 100) (hv : v < 2 ^ 7) :
    digit (setDigit s i v) j = if i = j then v else digit s j := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 7
  · simp only [digit, Nat.testBit_mod_two_pow, hb, Nat.testBit_shiftRight]
    by_cases hij : i = j
    · subst j
      simp [setDigit, Nat.testBit_or, Nat.testBit_mod_two_pow,
        show ¬ (7 * i.val + b < 7 * i.val) by omega,
        show 7 * i.val ≤ 7 * i.val + b by omega,
        show ¬ (7 * i.val + 7 ≤ 7 * i.val + b) by omega]
    · simp only [if_neg hij, Nat.testBit_mod_two_pow, hb, Nat.testBit_shiftRight]
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hzero : v.testBit (7 * j.val + b - 7 * i.val) = false :=
          Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [setDigit, Nat.testBit_or, Nat.testBit_mod_two_pow, hzero,
          show ¬ (7 * j.val + b < 7 * i.val) by omega,
          show 7 * i.val + 7 ≤ 7 * j.val + b by omega,
          show 7 * i.val + 7 + (7 * j.val + b - (7 * i.val + 7)) = 7 * j.val + b by omega]
      · simp [setDigit, Nat.testBit_or, Nat.testBit_mod_two_pow,
          show 7 * j.val + b < 7 * i.val by omega,
          show ¬ (7 * i.val ≤ 7 * j.val + b) by omega,
          show ¬ (7 * i.val + 7 ≤ 7 * j.val + b) by omega]
  · by_cases hij : i = j
    · have hzero : v.testBit b = false := Nat.testBit_lt_two_pow
        (hv.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hb)))
      rw [if_pos hij, hzero]
      simp only [digit, Nat.testBit_mod_two_pow, hb, decide_false, Bool.false_and]
    · simp only [if_neg hij, digit, Nat.testBit_mod_two_pow, hb, decide_false, Bool.false_and]

private def decode (v : ℕ) : Option D :=
  if h : 0 < v ∧ v ≤ 100 then
    let i : Fin 100 := ⟨v - 1, by omega⟩
    let pair := (finProdFinEquiv (m := 10) (n := 10)).symm i
    mkDart pair.1 pair.2
  else none

private theorem decode_index (d : D) : decode ((dartIndex d).val + 1) = some d := by
  have h : 0 < (dartIndex d).val + 1 ∧ (dartIndex d).val + 1 ≤ 100 :=
    ⟨Nat.zero_lt_succ _, (dartIndex d).isLt⟩
  rw [decode, dif_pos h]
  have hi : (⟨(dartIndex d).val + 1 - 1, by omega⟩ : Fin 100) = dartIndex d := by
    apply Fin.ext
    change (dartIndex d).val + 1 - 1 = (dartIndex d).val
    simp
  change mkDart ((finProdFinEquiv (m := 10) (n := 10)).symm
    ⟨(dartIndex d).val + 1 - 1, _⟩).1 ((finProdFinEquiv (m := 10) (n := 10)).symm
    ⟨(dartIndex d).val + 1 - 1, _⟩).2 = some d
  rw [hi]
  simpa only [dartIndex, Equiv.symm_apply_apply] using mkDart_eq d

private def readPacked (s : ℕ) (d : D) : Option D := decode (digit s (dartIndex d))

private def putPacked (x : D × D) (s : ℕ) : ℕ :=
  setDigit s (dartIndex x.1) ((dartIndex x.2).val + 1)

private def packRow (row : Row) (s : ℕ) : ℕ := row.foldr putPacked s

private theorem readPacked_put (s : ℕ) (x : D × D) (d : D) :
    readPacked (putPacked x s) d = if d = x.1 then some x.2 else readPacked s d := by
  have hval := (dartIndex x.2).isLt
  rw [readPacked, putPacked, digit_set _ _ _ _ (by omega)]
  by_cases he : d = x.1
  · subst d
    rw [if_pos rfl, if_pos rfl]
    exact decode_index x.2
  · have hne : dartIndex x.1 ≠ dartIndex d := fun h => he (dartIndex_injective h.symm)
    rw [if_neg hne, if_neg he]
    rfl

private theorem readPacked_zero (d : D) : readPacked 0 d = lookup [] d := by
  simp [readPacked, digit, decode, lookup]

private theorem packRow_lookup {s : Row} {packed : ℕ}
    (h : ∀ d, readPacked packed d = lookup s d) (row : Row) :
    ∀ d, readPacked (packRow row packed) d = lookup (row ++ s) d := by
  induction row with
  | nil => exact h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    intro d
    change readPacked (putPacked (a, b) (packRow rest packed)) d =
      lookup ((a, b) :: (rest ++ s)) d
    rw [readPacked_put, lookup, ih]

private def noShortReturn (s : ℕ) (start : D) : ℕ → D → Bool
  | 0, _ => true
  | k + 1, d =>
    if d == start then false
    else match readPacked s (reverseDart d) with
      | none => true
      | some e => noShortReturn s start k e

private theorem noShortReturn_of_rotation {r : Equiv.Perm D} (hr : IsRotation r) {s : Row}
    {packed : ℕ} (hpack : ∀ d, readPacked packed d = lookup s d)
    (hs : ∀ x ∈ s, facePerm r x.1 = x.2) (d : D) (k j : ℕ)
    (hj : 0 < j) (hbound : j + k ≤ 7) :
    noShortReturn packed d k ((r : D → D)^[j] d) = true := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have hne := no_short_rotation10 hr d hj (by omega : j < 7)
    simp only [noShortReturn, beq_iff_eq, hne, if_false, hpack]
    cases h : lookup s (reverseDart ((r : D → D)^[j] d)) with
    | none => rfl
    | some e =>
      have he : r ((r : D → D)^[j] d) = e := eq_of_lookup hs h
      have hnext := iterate_succ_apply' (r : D → D) j d
      rw [← he, ← hnext]
      exact ih (j + 1) (by omega) (by omega)

/-- Reject a proposed face if a dart is already assigned or if a corner
would close a vertex rotation in fewer than seven steps. -/
private def viable (s : ℕ) (row : Row) : Bool :=
  row.all fun (d, e) => (readPacked s d).isNone && noShortReturn s (reverseDart d) 6 e

private theorem viable_of_agreement {r : Equiv.Perm D} (hr : IsRotation r) {s row : Row}
    {packed : ℕ} (hpack : ∀ d, readPacked packed d = lookup s d)
    (hs : ∀ x ∈ s, facePerm r x.1 = x.2)
    (hrow : ∀ x ∈ row, facePerm r x.1 = x.2)
    (hclear : ∀ x ∈ row, lookup s x.1 = none) : viable packed row = true := by
  apply List.all_eq_true.mpr
  intro x hx
  rcases x with ⟨d, e⟩
  have he : r (reverseDart d) = e := hrow _ hx
  simp only [hpack, hclear _ hx, Option.isNone_none, Bool.true_and]
  rw [← he]
  exact noShortReturn_of_rotation hr hpack hs (reverseDart d) 6 1 (by decide) (by decide)

private def triangle (d e f : D) : Row := [(d, e), (e, f), (f, d)]

private def trianglesAt (d : D) : List Row :=
  (List.finRange 10).filterMap fun c => do
    let e ← mkDart d.val.2 c
    let f ← mkDart c d.val.1
    pure (triangle d e f)

private theorem triangle_mem {r : Equiv.Perm D} (hr : IsRotation r) (d : D)
    (h : facePerm r (facePerm r (facePerm r d)) = d) :
    triangle d (facePerm r d) (facePerm r (facePerm r d)) ∈ trianglesAt d := by
  let e := facePerm r d
  let f := facePerm r e
  have he : mkDart d.val.2 e.val.2 = some e := by
    rw [← face_tail hr d]
    exact mkDart_eq e
  have hf : mkDart e.val.2 d.val.1 = some f := by
    rw [← face_tail hr e, ← h, face_tail hr f]
    exact mkDart_eq f
  change triangle d e f ∈ trianglesAt d
  apply List.mem_filterMap.mpr
  exact ⟨e.val.2, List.mem_finRange _, by simp [he, hf]⟩

/-- A completion agrees with every stored successor, and the unassigned
darts are a union of triangular faces. -/
private structure Completion (r : Equiv.Perm D) (s : Row) : Prop where
  agrees : ∀ x ∈ s, facePerm r x.1 = x.2
  triangular : ∀ d, lookup s d = none → facePerm r (facePerm r (facePerm r d)) = d
  closed : ∀ d, lookup s d = none → lookup s (facePerm r d) = none

private theorem actual_triangle {r : Equiv.Perm D} (hr : IsRotation r) {s : Row}
    {packed : ℕ} (hpack : ∀ d, readPacked packed d = lookup s d)
    (hs : Completion r s) (d : D) (hd : lookup s d = none) :
    ∃ row ∈ (trianglesAt d).filter (viable packed), Completion r (row ++ s) := by
  let p := facePerm r
  let row := triangle d (p d) (p (p d))
  have htri : p (p (p d)) = d := hs.triangular d hd
  have he := hs.closed d hd
  have hf := hs.closed _ he
  have hrow : ∀ x ∈ row, p x.1 = x.2 := by
    intro x hx
    simp only [row, triangle, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rfl
    · rfl
    · exact htri
  have hclear : ∀ x ∈ row, lookup s x.1 = none := by
    intro x hx
    simp only [row, triangle, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hd
    · exact he
    · exact hf
  refine ⟨row, List.mem_filter.mpr ⟨triangle_mem hr d htri,
    viable_of_agreement hr hpack hs.agrees hrow hclear⟩, ?_⟩
  refine ⟨?_, fun x hx => hs.triangular x ((lookup_append_none _ _ _).mp hx).2, ?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (hrow x) (hs.agrees x)
  · intro x hx
    obtain ⟨hnot, hold⟩ := (lookup_append_none _ _ _).mp hx
    refine (lookup_append_none _ _ _).mpr ⟨?_, hs.closed x hold⟩
    intro hy
    apply hnot
    simp only [row, triangle, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hy ⊢
    rcases hy with hy | hy | hy
    · exact Or.inr (Or.inr (p.injective (hy.trans htri.symm)))
    · exact Or.inl (p.injective hy)
    · exact Or.inr (Or.inl (p.injective hy))

/-- Each search node names one unassigned dart. For every viable triangle
through that dart the certificate must provide a refutation of the child. -/
private def refute : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | k + 1, s, script => do
    let a := Fin.ofNat 10 (script % 100 / 10)
    let b := Fin.ofNat 10 (script % 10)
    let d ← mkDart a b
    if (readPacked s d).isSome then none
    else
      ((trianglesAt d).filter (viable s)).foldlM
        (fun rest row => refute k (packRow row s) rest) (script / 100)

private theorem foldlM_none_of_mem {α β : Type*} {f : α → β → Option α} {l : List β}
    {b : β} (hm : b ∈ l) (hn : ∀ a, f a b = none) (a : α) : l.foldlM f a = none := by
  induction l generalizing a with
  | nil => simp at hm
  | cons c rest ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [List.foldlM_cons, hn]
    · cases h : f a c <;> simp [List.foldlM_cons, h, ih hm]

private theorem refute_none_of_completion {r : Equiv.Perm D} (hr : IsRotation r)
    (k : ℕ) (s : Row) (packed script : ℕ)
    (hpack : ∀ d, readPacked packed d = lookup s d) (hs : Completion r s) :
    refute k packed script = none := by
  induction k generalizing s packed script with
  | zero => rfl
  | succ k ih =>
    simp only [refute]
    cases hd : mkDart (Fin.ofNat 10 (script % 100 / 10)) (Fin.ofNat 10 (script % 10)) with
    | none => simp
    | some d =>
      cases hlookup : lookup s d with
      | some e => simp [hpack, hlookup]
      | none =>
        obtain ⟨row, hrow, hcompletion⟩ := actual_triangle hr hpack hs d hlookup
        simpa [hpack, hlookup] using foldlM_none_of_mem hrow
          (fun rest => ih (row ++ s) (packRow row packed) rest
            (packRow_lookup hpack row) hcompletion) (script / 100)

private def quadrangle (d e f g : D) : Row := [(d, e), (e, f), (f, g), (g, d)]

private def quadAt (b c z : Fin 10) : Option Row := do
  let d ← mkDart 0 b
  let e ← mkDart b c
  let f ← mkDart c z
  let g ← mkDart z 0
  pure (quadrangle d e f g)

private def checkQuad (b c z : Fin 10) (script : ℕ) : Bool :=
  match quadAt b c z with
  | none => false
  | some row => refute 23 (packRow row 0) script == some 0

private theorem quad_keys {p : Equiv.Perm D} {d x : D} (h₄ : (p : D → D)^[4] d = d)
    (hx : p.SameCycle d x) :
    x ∈ (quadrangle d (p d) (p (p d)) (p (p (p d)))).map Prod.fst := by
  obtain ⟨k, hk⟩ := hx.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hk
  have hper : IsPeriodicPt (p : D → D) 4 d := h₄
  have he := (hper.iterate_mod_apply k).trans hk
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with
    h | h | h | h <;> rw [h] at he <;> rw [← he] <;> simp [quadrangle]

private theorem quad_completion {r : Equiv.Perm D} (d : D)
    (h₄ : (facePerm r : D → D)^[4] d = d)
    (htri : ∀ x, ¬ (facePerm r).SameCycle d x → (facePerm r : D → D)^[3] x = x) :
    Completion r (quadrangle d (facePerm r d) (facePerm r (facePerm r d))
      (facePerm r (facePerm r (facePerm r d)))) := by
  let p := facePerm r
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [quadrangle, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact h₄
  · intro x hx
    exact htri x (fun h => (lookup_none_iff _ _).mp hx (quad_keys h₄ h))
  · intro x hx
    rw [lookup_none_iff] at hx ⊢
    intro hy
    apply hx
    change p x ∈ (quadrangle d (p d) (p (p d)) (p (p (p d)))).map Prod.fst at hy
    simp only [quadrangle, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hy ⊢
    rcases hy with hy | hy | hy | hy
    · exact Or.inr (Or.inr (Or.inr (p.injective (hy.trans h₄.symm))))
    · exact Or.inl (p.injective hy)
    · exact Or.inr (Or.inl (p.injective hy))
    · exact Or.inr (Or.inr (Or.inl (p.injective hy)))

private def gap (d : D) : ℕ := (d.val.2 - d.val.1).val

private abbrev NormalizedQuad (b c z : Fin 10) : Prop :=
  Adj 0 b ∧ Adj b c ∧ Adj c z ∧ Adj z 0 ∧ c ≠ 0 ∧ z ≠ b ∧
    b.val ≤ (c - b).val ∧ b.val ≤ (z - c).val ∧ b.val ≤ (0 - z).val

private structure QuadCertificate where
  b : Fin 10
  c : Fin 10
  z : Fin 10
  script : ℕ
  verified : checkQuad b c z script = true

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- A base-100 digit gives the two endpoints of a branching dart.
The digits are read from the least significant end in depth-first order.
Children are ordered by the third vertex of the proposed triangle. -/
private def quadCertificates : List QuadCertificate :=
  [
    ⟨2, 4, 6,
      19171514161838292826252708052625080503400618151714163629272526280705062827262507061815171416362928252726070605034004,
      by decide +kernel⟩,
    ⟨2, 4, 7,
      2725260807181713151618131517161429282625270807056040281813191716152526270705061615182625272806050703484004,
      by decide +kernel⟩,
    ⟨2, 4, 8,
      1715141638292725262808071816462927252628080705280807050340280805062726252806050803844004,
      by decide +kernel⟩,
    ⟨2, 5, 3,
      272426280806282426270806042724260804060350171413162636185828060407282624275207061814161715382924282726070604035005,
      by decide +kernel⟩,
    ⟨2, 5, 7,
      2624270807272426280807062824262708060704502806040350471737270705,
      by decide +kernel⟩,
    ⟨2, 5, 8,
      171515131816142624275228080717131627241916131715381848822808070628080607045028060408035005,
      by decide +kernel⟩,
    ⟨2, 6, 3,
      171516141838292824252708052724250805034060252427280705292428272507050328242527050307046006,
      by decide +kernel⟩,
    ⟨2, 6, 4,
      241917151307052419171513070503582818383616466260062725240807171615171516145818284838080705600503070604,
      by decide +kernel⟩,
    ⟨2, 6, 8,
      1817131516384828080725242728080705280705080460282508070516141715382825242707050803626006,
      by decide +kernel⟩,
    ⟨2, 7, 3,
      25241868482808060516151439292825242608061918141715163729262524280806050370282425260804262425080403171516482624255228080426242882080403067007,
      by decide +kernel⟩,
    ⟨2, 7, 4,
      1714163629252426280805030728262507050860240628262425720703082013161517472928262524050308070604,
      by decide +kernel⟩,
    ⟨2, 7, 5,
      19161814171535292426080626080604072408060770035225262524281868380806262425080604700705,
      by decide +kernel⟩,
    ⟨2, 8, 3,
      171416151836262408060427255250151316181747292624252708040607052724262508070527252426080705041714182615163805040708062426152508060770252419141617153806040807058503,
      by decide +kernel⟩,
    ⟨2, 8, 4,
      272624202726252408030629272526241915171614183808030605072725202464624804,
      by decide +kernel⟩,
    ⟨2, 8, 5,
      161417181535080306262029077252252726242535040306082418080603161417717052513525075805,
      by decide +kernel⟩,
    ⟨2, 8, 6,
      17161508051716150805034741492520290442622627252426050426242527050403402515131817070525171513180705036249414846042636680806,
      by decide +kernel⟩,
    ⟨2, 9, 3,
      272524260807242625080703262524270803070425282608070408040703062620252772282526240604035027072725080704262428250807040327242625040308070605,
      by decide +kernel⟩,
    ⟨2, 9, 4,
      2816272625070528251918131517162627070503476260171614181538272625280705086024061918161506030520241449173727181716141537282726240803061614183828242627080306050772080307202506162648846204,
      by decide +kernel⟩,
    ⟨2, 9, 5,
      17141615392604030608280772141304030806163907173559055226241918161308040639351517472707181438272624080607700324040306082707055225,
      by decide +kernel⟩,
    ⟨2, 9, 6,
      19181713151649272505030420083818163608062862271917131516142425080524141608050384400606030525202724046226,
      by decide +kernel⟩,
    ⟨2, 9, 7,
      2617080607375703042528060403500705721513140805075183618460401613151817472824260705061817161514372824260605070340047227,
      by decide +kernel⟩,
    ⟨3, 1, 4,
      28191517180848633615131707050818044626361619181613151704020883241918131516262517040208052719131716241525281808020528242619161318151727080205040708040537363529191316251517242628180805181317162615250805040224271913161715180802052619131817161525050208040706,
      by decide +kernel⟩,
    ⟨3, 1, 5,
      0208062825353019141718140604020818071713040206082838181683372717040224292535172775077353353717472572701614080206493727177271700705,
      by decide +kernel⟩,
    ⟨3, 1, 6,
      080207040646353039171513618107040206191417350528688381186305020428083861462617151413180705022808280702081715131426240802070504066336,
      by decide +kernel⟩,
    ⟨3, 1, 7,
      19141638513904020838292718161307261808020406131649270705715951157306020407141618383015350806040225270705937337,
      by decide +kernel⟩,
    ⟨3, 6, 2,
      2824262708072827252608070226242807020805602725242607051713151618482927262428070502046006,
      by decide +kernel⟩,
    ⟨3, 6, 4,
      1817131516384828080725242728080705280705080460171514163829282524070504272405040702266006,
      by decide +kernel⟩,
    ⟨3, 7, 2,
      181417153529282408060227252724252608062427252808060205701615141838292826242708020617141615382927262425080616151417382928262427080602047007,
      by decide +kernel⟩,
    ⟨3, 7, 4,
      191618141715352924260806260806045225262524281868380806262425080604057028080602042425277007,
      by decide +kernel⟩,
    ⟨3, 7, 5,
      1316151747292826252404020827250402080730180804061619351517472572700705,
      by decide +kernel⟩,
    ⟨3, 8, 2,
      16141815352928272425080207282426270802070608020706051517164829282724260702082826252708020706161315171848280806020705161315251807020558480805020848680604,
      by decide +kernel⟩,
    ⟨3, 8, 4,
      272426250805280805023028270802062808020605071817161415352928262425080728242625080705280705080226250502070806280502070828262425080205070604,
      by decide +kernel⟩,
    ⟨3, 8, 5,
      282627190802041416071735251583301713141626180402080706835805,
      by decide +kernel⟩,
    ⟨3, 8, 6,
      2615250705044884171513141618282426250504070225180705022848461636260826252418070502280828070208272624080207050406,
      by decide +kernel⟩,
    ⟨3, 9, 2,
      27252408020727080207060802070605272524080724260807022725080207062808020624252707052724070205082826250702082508020705690604,
      by decide +kernel⟩,
    ⟨3, 9, 4,
      08070528480446260502040818151438173718141715252418141708040207053515131996160705020416261828088363362824262508042725242808040227242625040208052827252419141715161836380802052624282708020504070804052624191716141525183538080529282426250805040217161415182838370802052625050208040706,
      by decide +kernel⟩,
    ⟨3, 9, 5,
      18151716143629242808060272705218141617303815352506040836373515255227152508062713182415252808060402241608060402271525520773282624180804061613191517574772257024272625080628080602700705,
      by decide +kernel⟩,
    ⟨3, 9, 6,
      1407040205151906081813386319151817140705020804424946260502040818462606050208282608070502282606171507050224260806048118166336,
      by decide +kernel⟩,
    ⟨3, 9, 7,
      35150602041816131519294927070571732824272507020604053019141638511717141617072705935951157337,
      by decide +kernel⟩,
    ⟨4, 1, 5,
      271918131614241708072824270807061914131618170806070225161314171808060770052807060205084885582926241614131817252708060516131418172725246228080624141318171629282708060502711914171316362927282418080628261914131617271808060225262518130802061619174757050716143827242625520807292427263938253519181614371708070628272625191413181617080607021613172824141808065859724717142824252608062914242808060574077003,
      by decide +kernel⟩,
    ⟨4, 1, 6,
      2826251407050208486136361714192924261815352528080705131714242646280705080263062527191718131458080706151317193629262427250807060524264628080738361826462808070638362924272628080607051808070538362646171514131836292725262808050706021715142725242648080727242619131727242619131715483858856808070629191413282625151727180806070236292819181715252624143808072514242946280807061715143818080607057003,
      by decide +kernel⟩,
    ⟨4, 2, 6,
      02204028272407030580822824250805272408050237191715181416363829282524050208034006,
      by decide +kernel⟩,
    ⟨4, 8, 2,
      0502086884604029242625272507030506080228,
      by decide +kernel⟩,
    ⟨4, 8, 3,
      2524272808072726241828080702282725260802070626250602080705282426270807282625270807022624250702080527262425070205080629141828262524080605701715141816362927252426050206080703,
      by decide +kernel⟩,
    ⟨4, 8, 5,
      2625191714240705061636635818022816141815352928272425070506600817141535292725242606020807260806022924252707052619171418151606020705583817161415382925242607050228800803,
      by decide +kernel⟩,
    ⟨4, 8, 6,
      2419161413171525180705022807020503070302052826366808161418153805030802824006,
      by decide +kernel⟩,
    ⟨4, 9, 3,
      2725240807272624280807020802070314181537292624282508032827252608030217151426163618382824030208070629242826270802062724262508062824262708060203191617151814362924272528080328262527080302181715161437292724252608032827252408030206072803020828242625030208072625030208070605,
      by decide +kernel⟩,
    ⟨4, 9, 5,
      361937472824070615181416362924282625070605191716141815353629272825260705060227252408073617161914181535292427255208070670601817131538361646292426272508060536181614191715352927252428080618141636392524292827080605021614191815352726080624282925272518131608020614241719294757050735191816141715392926252408060752272625080607021716131519182926252408062618171619131525240806055247292819181315161424252608061913151418162624282508060574077003,
      by decide +kernel⟩,
    ⟨4, 9, 6,
      27150702050883693618141715130807020583696306292725242608070638351915181714163629262427250807060517151916143629272624280807191517181416363929272624280807063835191815171416362924272628080607051715131626070605081838486202191713151816181715361614272625522408073836181614191517372925272426080706191714181516363729282625270806070217151916143829282526240807181517141636392926252428080706281918171415252416263638080607057003,
      by decide +kernel⟩,
    ⟨6, 4, 2,
      282526240803051308030515171649292427288202402725262407051813151716462927242628070502604004,
      by decide +kernel⟩,
    ⟨7, 4, 2,
      17161508051613151708050346292825271424080305028440262524050318161315171813151716142927242628050302064004,
      by decide +kernel⟩,
    ⟨7, 5, 2,
      240806030426282725288206042827252606040227242625040206035005,
      by decide +kernel⟩,
    ⟨7, 5, 3,
      17131627251913171614681828485808020406052806040850181315171618171614292428262506042928262527060402500503,
      by decide +kernel⟩]

private def hasQuadKey (b c z : Fin 10) : Bool :=
  quadCertificates.any fun q => (b, c, z) == (q.b, q.c, q.z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem quad_certificates_cover :
    ∀ b c z : Fin 10, NormalizedQuad b c z → hasQuadKey b c z = true := by
  decide +kernel

private theorem normalized_quads_rejected (b c z : Fin 10) (h : NormalizedQuad b c z) :
    ∃ script : ℕ, checkQuad b c z script = true := by
  obtain ⟨⟨b', c', z', script, hcheck⟩, _, hb⟩ :=
    List.any_eq_true.mp (quad_certificates_cover b c z h)
  have he : (b, c, z) = (b', c', z') := beq_iff_eq.mp hb
  cases he
  exact ⟨script, hcheck⟩

private theorem no_normalized_quad {r : Equiv.Perm D} (hr : IsRotation r) (d : D)
    (hroot : d.val.1 = 0) (h₄ : (facePerm r : D → D)^[4] d = d)
    (hmin : ∀ x, (facePerm r).SameCycle d x → gap d ≤ gap x)
    (htri : ∀ x, ¬ (facePerm r).SameCycle d x → (facePerm r : D → D)^[3] x = x) : False := by
  let p := facePerm r
  let e := p d
  let f := p e
  let g := p f
  let b := d.val.2
  let c := e.val.2
  let z := f.val.2
  have he : e.val.1 = b := face_tail hr d
  have hf : f.val.1 = c := face_tail hr e
  have hg : g.val.1 = z := face_tail hr f
  have hclose : p g = d := h₄
  have hend : g.val.2 = 0 := (face_tail hr g).symm.trans
    ((congrArg (fun x : D => x.val.1) hclose).trans hroot)
  have hdb : Adj 0 b := hroot ▸ d.property
  have hec : Adj b c := he ▸ e.property
  have hfz : Adj c z := hf ▸ f.property
  have hg0 : Adj z 0 := hg ▸ hend ▸ g.property
  have hc : c ≠ 0 := hroot ▸ no_backtrack10 hr d
  have hz : z ≠ b := he ▸ no_backtrack10 hr e
  have hde : p.SameCycle d e := (Equiv.Perm.SameCycle.refl p d).apply_right
  have hdf : p.SameCycle d f := hde.apply_right
  have hdg : p.SameCycle d g := hdf.apply_right
  have hgap : gap d = b.val := by simp [gap, hroot, b]
  have hmin' (x : D) (hx : p.SameCycle d x) : b.val ≤ gap x := hgap ▸ hmin x hx
  obtain ⟨script, hscript⟩ := normalized_quads_rejected b c z
    ⟨hdb, hec, hfz, hg0, hc, hz,
      by simpa only [gap, he, c] using hmin' e hde,
      by simpa only [gap, hf, z] using hmin' f hdf,
      by simpa only [gap, hg, hend] using hmin' g hdg⟩
  have hd' : mkDart 0 b = some d := hroot ▸ mkDart_eq d
  have he' : mkDart b c = some e := he ▸ mkDart_eq e
  have hf' : mkDart c z = some f := hf ▸ mkDart_eq f
  have hg' : mkDart z 0 = some g := hg ▸ hend ▸ mkDart_eq g
  have hq : quadAt b c z = some (quadrangle d e f g) := by
    rw [quadAt, hd', he', hf', hg', pure]
    rfl
  have hpack (x : D) : readPacked (packRow (quadrangle d e f g) 0) x =
      lookup (quadrangle d e f g) x := by
    simpa only [List.append_nil] using packRow_lookup readPacked_zero (quadrangle d e f g) x
  have hn := refute_none_of_completion hr 23 (quadrangle d e f g) _ script hpack
    (quad_completion d h₄ htri)
  simp [checkQuad, hq, hn] at hscript

end TriangleSearch

section Normalization

private def shiftDart (k : Fin 10) (d : D) : D :=
  ⟨(k + d.val.1, k + d.val.2),
    (show ∀ k a b : Fin 10, Adj a b → Adj (k + a) (k + b) by decide) _ _ _ d.property⟩

private def shiftEquiv (k : Fin 10) : Equiv.Perm D where
  toFun := shiftDart k
  invFun := shiftDart (-k)
  left_inv d := by
    apply Subtype.ext
    apply Prod.ext
    · change -k + (k + d.val.1) = d.val.1
      simp
    · change -k + (k + d.val.2) = d.val.2
      simp
  right_inv d := by
    apply Subtype.ext
    apply Prod.ext
    · change k + (-k + d.val.1) = d.val.1
      simp
    · change k + (-k + d.val.2) = d.val.2
      simp

private theorem gap_shift (k : Fin 10) (d : D) : gap (shiftEquiv k d) = gap d := by
  change ((k + d.val.2) - (k + d.val.1)).val = (d.val.2 - d.val.1).val
  simp

private theorem semiconj_cycle_iff {p q : Equiv.Perm D} (f : Equiv.Perm D)
    (h : Semiconj (f : D → D) (p : D → D) (q : D → D)) (d e : D) :
    q.SameCycle (f d) (f e) ↔ p.SameCycle d e := by
  constructor
  · intro hs
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hk
    have he : (p ^ k) d = e := by
      rw [Equiv.Perm.coe_pow]
      exact f.injective ((h.iterate_right k d).trans hk)
    rw [← he]
    exact (Equiv.Perm.SameCycle.refl p d).pow_right
  · intro hs
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hk
    have he : (q ^ k) (f d) = f e := by
      rw [Equiv.Perm.coe_pow, ← h.iterate_right k d, hk]
    rw [← he]
    exact (Equiv.Perm.SameCycle.refl q (f d)).pow_right

private theorem shift_semiconj (k : Fin 10) (r : Equiv.Perm D) :
    Semiconj (shiftEquiv k : D → D) (r : D → D) ((shiftEquiv k).permCongr r : D → D) := by
  intro d
  simp

private theorem shift_isRotation (k : Fin 10) {r : Equiv.Perm D} (hr : IsRotation r) :
    IsRotation ((shiftEquiv k).permCongr r) := by
  constructor
  · intro x
    obtain ⟨d, rfl⟩ := (shiftEquiv k).surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    change k + (r d).val.1 = k + d.val.1
    rw [hr.1]
  · intro x y h
    obtain ⟨d, rfl⟩ := (shiftEquiv k).surjective x
    obtain ⟨e, rfl⟩ := (shiftEquiv k).surjective y
    change k + d.val.1 = k + e.val.1 at h
    exact (semiconj_cycle_iff _ (shift_semiconj k r) _ _).mpr (hr.2 d e (add_left_cancel h))

private theorem shift_face_semiconj (k : Fin 10) (r : Equiv.Perm D) :
    Semiconj (shiftEquiv k : D → D) (facePerm r : D → D)
      (facePerm ((shiftEquiv k).permCongr r) : D → D) := by
  intro d
  have hrev : reverseDart (shiftEquiv k d) = shiftEquiv k (reverseDart d) := rfl
  change shiftEquiv k (r (reverseDart d)) =
    (shiftEquiv k).permCongr r (reverseDart (shiftEquiv k d))
  rw [hrev, Equiv.permCongr_apply, Equiv.symm_apply_apply]

private theorem min_gap_in_orbit (p : Equiv.Perm D) (x : D) :
    ∃ d, p.SameCycle x d ∧ ∀ e, p.SameCycle d e → gap d ≤ gap e := by
  classical
  let s := Finset.univ.filter (p.SameCycle x)
  have hxs : x ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl p x⟩
  obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image s gap ⟨x, hxs⟩
  have hx : p.SameCycle x d := (Finset.mem_filter.mp hd).2
  exact ⟨d, hx, fun e he => hmin e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.trans he⟩)⟩

private theorem no_twentyThree_faces {r : Equiv.Perm D} (hr : IsRotation r) :
    faces r ≠ 23 := by
  intro hf
  let p := facePerm r
  obtain ⟨x, hx, htri⟩ := unique_length_four10 hr hf
  obtain ⟨d, hxd, hmin⟩ := min_gap_in_orbit p x
  have hp4 : minimalPeriod (p : D → D) d = 4 := (period_eq_of_sameCycle hxd).symm.trans hx
  have hd4 : (p : D → D)^[4] d = d := hp4 ▸ iterate_minimalPeriod
  let k := -d.val.1
  let s := shiftEquiv k
  let r' := s.permCongr r
  let q := facePerm r'
  have hsemi : Semiconj (s : D → D) (p : D → D) (q : D → D) := shift_face_semiconj k r
  have hroot : (s d).val.1 = 0 := by
    change -d.val.1 + d.val.1 = 0
    simp
  have hq4 : (q : D → D)^[4] (s d) = s d := (hsemi.iterate_right 4 d).symm.trans (congrArg s hd4)
  refine no_normalized_quad (shift_isRotation k hr) (s d) hroot hq4 ?_ ?_
  · intro y hy
    obtain ⟨e, rfl⟩ := s.surjective y
    exact (gap_shift k d).trans_le ((hmin e
      ((semiconj_cycle_iff s hsemi d e).mp hy)).trans_eq (gap_shift k e).symm)
  · intro y hy
    obtain ⟨e, rfl⟩ := s.surjective y
    have hxe : ¬ p.SameCycle x e :=
      fun h => hy ((semiconj_cycle_iff s hsemi d e).mpr (hxd.symm.trans h))
    have he3 : (p : D → D)^[3] e = e := (htri e hxe) ▸ iterate_minimalPeriod
    exact (hsemi.iterate_right 3 e).symm.trans (congrArg s he3)

private theorem genus10_lower (g : ℕ) (hg : HasEmbeddingGenus 10 g) : 3 ≤ g := by
  obtain ⟨r, hr, hEuler⟩ := hg
  have hb := face_bound10 hr
  have hn := no_twentyThree_faces hr
  change (2 : ℤ) - 2 * (g : ℤ) = 10 - 35 + (faces r : ℤ) at hEuler
  omega

end Normalization

end OMA.OeisA394083SmallCases

theorem MA.main : CycDefs.HasEmbeddingGenus 8 1 ∧ IsLeast {g : ℕ | CycDefs.HasEmbeddingGenus 10 g} 3 := by
  open OMA.OeisA394083SmallCases in
  refine ⟨embedding8, embedding10, ?_⟩
  intro g hg
  exact OMA.OeisA394083SmallCases.genus10_lower g hg
end

section
/-!
Use cyclic offsets to describe each vertex rotation by its successive turns.
A pair of ladder columns contributes four ordered triples of currents.
The boundary tables complete the triples and connect the paths through the
ladder into one cyclic ordering at each vertex.
-/

open CycDefs

namespace MB

private def wrap (n a : ℤ) : ℤ :=
  if a < 0 then a + n else if n ≤ a then a - n else a

private theorem wrap_range {n a : ℤ} (ha : -n ≤ a) (hb : a < 2 * n) :
    0 ≤ wrap n a ∧ wrap n a < n := by
  unfold wrap
  split <;> (try split) <;> omega

private theorem wrap_eq_emod {n a : ℤ} (ha : -n ≤ a) (hb : a < 2 * n) :
    wrap n a = a % n := by
  obtain ⟨hl, hh⟩ := wrap_range ha hb
  calc
    wrap n a = wrap n a % n := (Int.emod_eq_of_lt hl hh).symm
    _ = a % n := by
      unfold wrap
      split
      · exact Int.add_emod_right a n
      · split
        · exact Int.sub_emod_right a n
        · rfl

private def legal (n a : ℤ) : Prop := 2 ≤ a ∧ a ≤ n - 2

private def offset {n : ℕ} (d : Dart n) : ℤ :=
  wrap n ((d.val.2.val : ℤ) - d.val.1.val)

private theorem nextVal {n i : ℕ} (hi : i < n) :
    (i + 1) % n = if i + 1 < n then i + 1 else 0 := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · have h : i + 1 = n := by omega
    rw [h, Nat.mod_self]

private theorem offset_legal {n : ℕ} (d : Dart n) : legal n (offset d) := by
  rcases d with ⟨⟨i, j⟩, hne, hij, hji⟩
  have hi := i.isLt
  have hj := j.isLt
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  change (i.val + 1) % n ≠ j.val at hij
  change (j.val + 1) % n ≠ i.val at hji
  rw [nextVal hi] at hij
  rw [nextVal hj] at hji
  simp only [offset, legal, wrap]
  split at hij <;> split at hji <;> split <;> (try split) <;> omega

private def dartFrom {n : ℕ} (i : Fin n) (a : ℤ) (ha : legal n a) : Dart n := by
  have hi := i.isLt
  have h := wrap_range (n := (n : ℤ)) (a := (i.val : ℤ) + a)
    (by unfold legal at ha; omega) (by unfold legal at ha; omega)
  let j : Fin n := ⟨(wrap n ((i.val : ℤ) + a)).toNat, by omega⟩
  have hj : (j.val : ℤ) = wrap n ((i.val : ℤ) + a) := Int.toNat_of_nonneg h.1
  refine ⟨(i, j), ?_, ?_, ?_⟩
  · intro he
    have hh := congrArg (fun k : Fin n => (k.val : ℤ)) he
    change (i.val : ℤ) = j.val at hh
    rw [hj] at hh
    simp only [wrap, legal] at hh ha
    split at hh <;> (try split at hh) <;> omega
  · change (i.val + 1) % n ≠ j.val
    rw [nextVal hi]
    have hji := j.isLt
    simp only [wrap, legal] at hj ha
    split at hj <;> (try split at hj) <;> split <;> omega
  · change (j.val + 1) % n ≠ i.val
    rw [nextVal j.isLt]
    have hji := j.isLt
    simp only [wrap, legal] at hj ha
    split at hj <;> (try split at hj) <;> split <;> omega

private theorem dartFrom_head {n : ℕ} (i : Fin n) (a : ℤ) (ha : legal n a) :
    ((dartFrom i a ha).val.2.val : ℤ) = wrap n ((i.val : ℤ) + a) := by
  unfold dartFrom
  apply Int.toNat_of_nonneg
  exact (wrap_range (by have := i.isLt; unfold legal at ha; omega)
    (by have := i.isLt; unfold legal at ha; omega)).1

private theorem offset_rev {n : ℕ} (d : Dart n) :
    offset (reverseDart d) = (n : ℤ) - offset d := by
  have hi := d.val.1.isLt
  have hj := d.val.2.isLt
  have hh := offset_legal d
  simp only [offset, reverseDart, wrap, legal] at hh ⊢
  split at hh <;> (try split at hh) <;> split <;> omega

private theorem offset_dartFrom {n : ℕ} (i : Fin n) (a : ℤ) (ha : legal n a) :
    offset (dartFrom i a ha) = a := by
  have hi := i.isLt
  have hj := (dartFrom i a ha).val.2.isLt
  unfold offset
  have he : (dartFrom i a ha).val.1 = i := rfl
  rw [he, dartFrom_head]
  unfold legal at ha
  have h₀ : ¬ (i.val : ℤ) + a < 0 := by omega
  by_cases h₁ : (n : ℤ) ≤ (i.val : ℤ) + a
  · have h₂ : (i.val : ℤ) + a - n - i.val < 0 := by omega
    simp only [wrap, if_neg h₀, if_pos h₁, if_pos h₂]
    omega
  · have h₂ : ¬ (i.val : ℤ) + a - i.val < 0 := by omega
    have h₃ : ¬ (n : ℤ) ≤ (i.val : ℤ) + a - i.val := by omega
    simp only [wrap, if_neg h₀, if_neg h₁, if_neg h₂, if_neg h₃]
    omega

private theorem dartFrom_offset {n : ℕ} (d : Dart n) :
    dartFrom d.val.1 (offset d) (offset_legal d) = d := by
  apply Subtype.ext
  refine Prod.ext (show (dartFrom d.val.1 (offset d) (offset_legal d)).val.1 = d.val.1 from rfl) ?_
  apply Fin.ext
  have hi := d.val.1.isLt
  have hj := d.val.2.isLt
  have he := dartFrom_head d.val.1 (offset d) (offset_legal d)
  apply Int.ofNat_inj.mp
  rw [he]
  unfold offset
  have h₀ : ¬ (n : ℤ) ≤ (d.val.2.val : ℤ) - d.val.1.val := by omega
  by_cases h₁ : (d.val.2.val : ℤ) - d.val.1.val < 0
  · rw [show wrap n ((d.val.2.val : ℤ) - d.val.1.val) =
        (d.val.2.val : ℤ) - d.val.1.val + n by simp only [wrap, if_pos h₁]]
    unfold wrap
    split <;> (try split) <;> omega
  · rw [show wrap n ((d.val.2.val : ℤ) - d.val.1.val) =
        (d.val.2.val : ℤ) - d.val.1.val by simp only [wrap, if_neg h₁, if_neg h₀]]
    unfold wrap
    split <;> (try split) <;> omega

private theorem dart_eq_of_offset {n : ℕ} (d e : Dart n)
    (ht : d.val.1 = e.val.1) (hd : offset d = offset e) : d = e := by
  rw [← dartFrom_offset d, ← dartFrom_offset e]
  congr 1

private theorem wrap_mod {n m x : ℤ} (hm : m ∣ n) :
    wrap n x % m = x % m := by
  rcases hm with ⟨k, hk⟩
  subst n
  unfold wrap
  split
  · rw [Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]
  · split
    · rw [Int.sub_emod, Int.mul_emod_right, Int.sub_zero, Int.emod_emod]
    · rfl

private theorem wrap_triangle {n i a b : ℤ} (hi : 0 ≤ i) (hi' : i < n)
    (ha : legal n a) (hb : legal n b) :
    wrap n (wrap n (i + b) + wrap n (a - b)) = wrap n (i + a) := by
  unfold legal at ha hb
  have h₁ := wrap_range (n := n) (a := i + b) (by omega) (by omega)
  have h₂ := wrap_range (n := n) (a := a - b) (by omega) (by omega)
  rw [wrap_eq_emod (by omega) (by omega),
    wrap_eq_emod (by omega : -n ≤ i + a) (by omega),
    wrap_eq_emod (by omega : -n ≤ i + b) (by omega),
    wrap_eq_emod (by omega : -n ≤ a - b) (by omega), ← Int.add_emod]
  congr 1
  omega

/-- The arithmetic conditions on cyclic orders of offsets and on consecutive turns. -/
private structure RotationData (n m : ℤ) where
  next : ℤ → ℤ → ℤ
  closed : ∀ i a, 0 ≤ i → i < m → legal n a → legal n (next i a)
  triangle : ∀ i a, 0 ≤ i → i < m → legal n a →
    let b := next i a
    next ((i + b) % m) (n - b) = wrap n (a - b)
  orbit : ∀ i (P : ℤ → Prop), 0 ≤ i → i < m →
    (∀ a, legal n a → (P a ↔ P (next i a))) →
    ∀ a b, legal n a → legal n b → (P a ↔ P b)

private theorem rotation_of_data {n : ℕ} {m : ℤ}
    (hm : 0 < m) (hmn : m ∣ (n : ℤ)) (data : RotationData n m) :
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧
      ∀ d, ((r * reversal n) ^ (3 : ℕ)) d = d := by
  classical
  let color (i : Fin n) : ℤ := (i.val : ℤ) % m
  have cl (i : Fin n) : 0 ≤ color i := Int.emod_nonneg _ (ne_of_gt hm)
  have ch (i : Fin n) : color i < m := Int.emod_lt_of_pos _ hm
  let turn (d : Dart n) : Dart n :=
    dartFrom d.val.1 (data.next (color d.val.1) (offset d))
      (data.closed _ _ (cl _) (ch _) (offset_legal d))
  have turn_tail (d : Dart n) : (turn d).val.1 = d.val.1 := rfl
  have turn_offset (d : Dart n) :
      offset (turn d) = data.next (color d.val.1) (offset d) :=
    offset_dartFrom _ _ _
  let f (d : Dart n) : Dart n := turn (reverseDart d)
  have f_tail (d : Dart n) : (f d).val.1 = d.val.2 := rfl
  have f2_head (d : Dart n) : (f (f d)).val.2 = d.val.1 := by
    let e := reverseDart d
    let i := e.val.1
    let a := offset e
    let b := offset (turn e)
    have hcolor : color (turn e).val.2 = (color i + b) % m := by
      change ((turn e).val.2.val : ℤ) % m = ((i.val : ℤ) % m + b) % m
      have hB := dartFrom_head i b (offset_legal (turn e))
      have hte : dartFrom i b (offset_legal (turn e)) = turn e := dartFrom_offset (turn e)
      rw [hte] at hB
      rw [hB, wrap_mod hmn, Int.add_emod ((i.val : ℤ) % m), Int.emod_emod,
        ← Int.add_emod]
    have he : offset (f (f d)) = wrap n (a - b) := by
      change offset (turn (reverseDart (turn e))) = _
      rw [turn_offset, offset_rev]
      change data.next (color (turn e).val.2) ((n : ℤ) - b) = _
      rw [hcolor]
      simpa only [a, b, turn_offset] using data.triangle (color i) (offset e)
        (cl i) (ch i) (offset_legal e)
    have hrev : (f (f d)).val.1 = (turn e).val.2 := rfl
    have hA := dartFrom_head i a (offset_legal e)
    have hB := dartFrom_head i b (offset_legal (turn e))
    rw [show dartFrom i a (offset_legal e) = e from dartFrom_offset e] at hA
    rw [show dartFrom i b (offset_legal (turn e)) = turn e from dartFrom_offset (turn e)] at hB
    have hC := dartFrom_head (f (f d)).val.1 (offset (f (f d))) (offset_legal (f (f d)))
    rw [dartFrom_offset, hrev, hB, he,
      wrap_triangle (by omega) (by have := i.isLt; omega) (offset_legal e)
        (offset_legal (turn e)), ← hA] at hC
    apply Fin.ext
    change (f (f d)).val.2.val = e.val.2.val
    exact Int.ofNat_inj.mp hC
  have f3 (d : Dart n) : f (f (f d)) = d := by
    apply Subtype.ext
    apply Prod.ext
    · exact f2_head d
    · exact f2_head (f d)
  let face : Equiv.Perm (Dart n) :=
    ⟨f, fun d => f (f d), f3, f3⟩
  let r := face * reversal n
  have hr (d : Dart n) : r d = turn d := rfl
  refine ⟨r, ⟨fun d => turn_tail d, ?_⟩, ?_⟩
  · intro d e hde
    let i := d.val.1
    let P (a : ℤ) : Prop := ∃ ha : legal n a, r.SameCycle d (dartFrom i a ha)
    have hP (a : ℤ) (ha : legal n a) : P a ↔ r.SameCycle d (dartFrom i a ha) :=
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨ha, h⟩⟩
    have hstep (a : ℤ) (ha : legal n a) : P a ↔ P (data.next (color i) a) := by
      rw [hP a ha, hP _ (data.closed _ _ (cl i) (ch i) ha)]
      have ht : r (dartFrom i a ha) =
          dartFrom i (data.next (color i) a) (data.closed _ _ (cl i) (ch i) ha) := by
        rw [hr]
        apply dart_eq_of_offset
        · rfl
        · rw [turn_offset, offset_dartFrom, offset_dartFrom]
          rfl
      rw [← ht, Equiv.Perm.sameCycle_apply_right]
    have hd : P (offset d) :=
      (hP _ (offset_legal d)).2 (by rw [dartFrom_offset])
    have he := (data.orbit (color i) P (cl i) (ch i) hstep _ _
      (offset_legal d) (offset_legal e)).mp hd
    have hs := (hP _ (offset_legal e)).mp he
    have he' : dartFrom i (offset e) (offset_legal e) = e := by
      change dartFrom d.val.1 _ _ = e
      rw [hde, dartFrom_offset]
    rwa [he'] at hs
  · intro d
    simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hr]
    exact f3 d

/-- The two rails and alternating rungs of a Jungerman ladder, as described
in Section 3 of Sun (arXiv:1911.05214). A current is represented by its
nonnegative residue in the cyclic group. -/
private structure Ladder where
  top : ℤ
  bottom : ℤ
  rung : ℤ
  length : ℕ

private def Ladder.topEnd (l : Ladder) : ℤ := l.top - 3 * l.length
private def Ladder.bottomEnd (l : Ladder) : ℤ := l.bottom + 3 * l.length

private def Ladder.current (l : Ladder) (n t : ℤ) (j : Fin 12) : ℤ :=
  ![n - (l.top - 3 * t), l.top + l.rung + 3 * t, n - (l.rung + 6 * t),
    n - (l.bottom + 3 * t), l.bottom - l.rung - 3 * t, l.rung + 6 * t,
    n - (l.top + l.rung + 3 * t), l.top - 3 * t - 3, l.rung + 6 * t + 3,
    n - (l.bottom - l.rung - 3 * t), l.bottom + 3 * t + 3, n - (l.rung + 6 * t + 3)] j

private def ladderCycle (j : Fin 12) : Fin 12 :=
  ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9] j

private theorem Ladder.sum (l : Ladder) (n t : ℤ) (j : Fin 12) :
    let a := l.current n t j
    let b := l.current n t (ladderCycle j)
    let c := l.current n t (ladderCycle (ladderCycle j))
    a + b + c = n ∨ a + b + c = 2 * n := by
  fin_cases j <;> simp [Ladder.current, ladderCycle] <;> omega

private theorem along_track {L : ℕ} (P : ℤ → Prop) (x : ℕ → ℤ)
    (h : ∀ t : ℕ, t < L → (P (x t) ↔ P (x (t + 1)))) :
    ∀ t : ℕ, t ≤ L → (P (x t) ↔ P (x 0)) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    intro ht
    exact (h t (by omega)).symm.trans (ih (by omega))

private def Ladder.bridges (l : Ladder) (n : ℤ) (P : ℤ → Prop) : Prop :=
  (P l.top ↔ P l.topEnd) ∧ (P l.bottom ↔ P l.bottomEnd) ∧
  (P (n - l.topEnd) ↔ P (n - l.top)) ∧ (P (n - l.bottomEnd) ↔ P (n - l.bottom))

private def Ladder.ends (l : Ladder) (n a : ℤ) : Prop :=
  a = l.topEnd ∨ a = l.bottomEnd ∨ a = n - l.top ∨ a = n - l.bottom

/-- Each paired column is traversed by two forward paths and two reverse paths. -/
private theorem Ladder.paths (l : Ladder) (n : ℤ) (P : ℤ → Prop)
    (h : ∀ (t : Fin l.length) (j : Fin 12),
      P (n - l.current n t.val j) ↔ P (l.current n t.val (ladderCycle j))) :
    l.bridges n P ∧ ∀ (t : Fin l.length) (j : Fin 12),
      ∃ e, l.ends n e ∧ (P (n - l.current n t.val j) ↔ P e) := by
  let A (t : ℕ) : ℤ := l.top - 3 * t
  let B (t : ℕ) : ℤ := l.bottom + 3 * t
  let U (t : ℕ) : ℤ := l.top + l.rung + 3 * t
  let V (t : ℕ) : ℤ := l.bottom - l.rung - 3 * t
  let p (t : ℕ) : ℤ := l.rung + 6 * t
  let q (t : ℕ) : ℤ := l.rung + 6 * t + 3
  have turns (t : ℕ) (ht : t < l.length) :
      (P (A t) ↔ P (U t)) ∧ (P (U t) ↔ P (A (t + 1))) ∧
      (P (B t) ↔ P (V t)) ∧ (P (V t) ↔ P (B (t + 1))) ∧
      (P (n - A (t + 1)) ↔ P (q t)) ∧ (P (q t) ↔ P (n - V t)) ∧
      (P (n - V t) ↔ P (p t)) ∧ (P (p t) ↔ P (n - A t)) ∧
      (P (n - B (t + 1)) ↔ P (n - q t)) ∧ (P (n - q t) ↔ P (n - U t)) ∧
      (P (n - U t) ↔ P (n - p t)) ∧ (P (n - p t) ↔ P (n - B t)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Ladder.current, ladderCycle, A, U] using h ⟨t, ht⟩ 0
    · have hA' : A (t + 1) = l.top - 3 * (t : ℤ) - 3 := by dsimp [A]; ring
      rw [hA']
      simpa [Ladder.current, ladderCycle, U] using h ⟨t, ht⟩ 6
    · simpa [Ladder.current, ladderCycle, B, V] using h ⟨t, ht⟩ 3
    · simpa [Ladder.current, ladderCycle, B, V, Int.mul_add, add_assoc] using h ⟨t, ht⟩ 9
    · simpa [Ladder.current, ladderCycle, A, q, Int.mul_add, sub_add_eq_sub_sub] using h ⟨t, ht⟩ 7
    · simpa [Ladder.current, ladderCycle, q, V] using h ⟨t, ht⟩ 11
    · simpa [Ladder.current, ladderCycle, V, p] using h ⟨t, ht⟩ 4
    · simpa [Ladder.current, ladderCycle, p, A] using h ⟨t, ht⟩ 2
    · simpa [Ladder.current, ladderCycle, B, q, Int.mul_add, add_assoc] using h ⟨t, ht⟩ 10
    · simpa [Ladder.current, ladderCycle, q, U] using h ⟨t, ht⟩ 8
    · simpa [Ladder.current, ladderCycle, U, p] using h ⟨t, ht⟩ 1
    · simpa [Ladder.current, ladderCycle, p, B] using h ⟨t, ht⟩ 5
  have four (t : ℕ) (ht : t < l.length) :
      (P (A t) ↔ P (A (t + 1))) ∧ (P (B t) ↔ P (B (t + 1))) ∧
      (P (n - A t) ↔ P (n - A (t + 1))) ∧ (P (n - B t) ↔ P (n - B (t + 1))) := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := turns t ht
    exact ⟨h0.trans h1, h2.trans h3, (h4.trans (h5.trans (h6.trans h7))).symm,
      (h8.trans (h9.trans (h10.trans h11))).symm⟩
  have tA := along_track P A (fun t ht => (four t ht).1)
  have tB := along_track P B (fun t ht => (four t ht).2.1)
  have tNA := along_track P (fun t => n - A t) (fun t ht => (four t ht).2.2.1)
  have tNB := along_track P (fun t => n - B t) (fun t ht => (four t ht).2.2.2)
  have hA (t : ℕ) (ht : t ≤ l.length) : P (A t) ↔ P l.topEnd :=
    (tA t ht).trans (tA l.length le_rfl).symm
  have hB (t : ℕ) (ht : t ≤ l.length) : P (B t) ↔ P l.bottomEnd :=
    (tB t ht).trans (tB l.length le_rfl).symm
  have hNA (t : ℕ) (ht : t ≤ l.length) : P (n - A t) ↔ P (n - l.top) := by
    simpa [A] using tNA t ht
  have hNB (t : ℕ) (ht : t ≤ l.length) : P (n - B t) ↔ P (n - l.bottom) := by
    simpa [B] using tNB t ht
  refine ⟨⟨?_, ?_, hNA l.length le_rfl, hNB l.length le_rfl⟩, ?_⟩
  · simpa [A] using hA 0 (Nat.zero_le _)
  · simpa [B] using hB 0 (Nat.zero_le _)
  intro t j
  have ht := t.isLt
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := turns t.val ht
  have ha := hA t.val ht.le
  have hb := hB t.val ht.le
  have hna := hNA t.val ht.le
  have hnb := hNB t.val ht.le
  clear h tA tB tNA tNB four turns
  fin_cases j
  · exact ⟨_, Or.inl rfl, by simpa [Ladder.current, A] using ha⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), by
      simpa [Ladder.current, U] using h10.trans (h11.trans hnb)⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by
      simpa [Ladder.current, p] using h7.trans hna⟩
  · exact ⟨_, Or.inr (Or.inl rfl), by simpa [Ladder.current, B] using hb⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by
      simpa [Ladder.current, V] using h6.trans (h7.trans hna)⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), by
      simpa [Ladder.current, p] using h11.trans hnb⟩
  · exact ⟨_, Or.inl rfl, by simpa [Ladder.current, U] using h0.symm.trans ha⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by
      simpa [Ladder.current, A, Int.mul_add, sub_add_eq_sub_sub] using
        h4.trans (h5.trans (h6.trans (h7.trans hna)))⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), by
      simpa [Ladder.current, q] using h9.trans (h10.trans (h11.trans hnb))⟩
  · exact ⟨_, Or.inr (Or.inl rfl), by simpa [Ladder.current, V] using h2.symm.trans hb⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), by
      simpa [Ladder.current, B, Int.mul_add, add_assoc] using
        h8.trans (h9.trans (h10.trans (h11.trans hnb)))⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by
      simpa [Ladder.current, q] using h5.trans (h6.trans (h7.trans hna))⟩

private theorem legal_reverse {n a : ℤ} (ha : legal n a) : legal n (n - a) := by
  unfold legal at *
  omega

private theorem triangle_of_sum {n a b c : ℤ} (ha : legal n a) (hb : legal n b)
    (hc : legal n c) (hs : a + b + c = n ∨ a + b + c = 2 * n) :
    c = wrap n (n - a - b) := by
  unfold legal at *
  unfold wrap
  split <;> (try split) <;> omega

private theorem covers_offsets {X : Type} [Fintype X] {n : ℤ} {val : X → ℤ}
    (hv : ∀ j, legal n (val j)) (hinj : Function.Injective val)
    (hsize : (Fintype.card X : ℤ) = n - 3) :
    ∀ a : ℤ, legal n a → ∃ j, val j = a := by
  let f (j : X) : Fin (Fintype.card X) :=
    ⟨(val j - 2).toNat, by have := hv j; unfold legal at this; omega⟩
  have hf : Function.Injective f := by
    intro i j h
    apply hinj
    have hh := congrArg Fin.val h
    have hi := hv i
    have hj := hv j
    change (val i - 2).toNat = (val j - 2).toNat at hh
    unfold legal at hi hj
    omega
  have hs := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2
  intro a ha
  have h := ha
  unfold legal at h
  obtain ⟨j, hj⟩ := hs ⟨(a - 2).toNat, by omega⟩
  have he := congrArg Fin.val hj
  change (val j - 2).toNat = (a - 2).toNat at he
  have hh := hv j
  unfold legal at hh
  exact ⟨j, by omega⟩

private def Ladder.fullCurrent (l : Ladder) (n : ℤ) {k : ℕ} (core : Fin k → ℤ) :
    (Fin l.length × Fin 12) ⊕ Fin k → ℤ
  | Sum.inl (t, j) => l.current n t.val j
  | Sum.inr j => core j

private def Ladder.fullStep (l : Ladder) {k : ℕ} (coreStep : ℤ → Fin k → Fin k)
    (i : ℤ) : (Fin l.length × Fin 12) ⊕ Fin k → (Fin l.length × Fin 12) ⊕ Fin k
  | Sum.inl (t, j) => Sum.inl (t, ladderCycle j)
  | Sum.inr j => Sum.inr (coreStep i j)

private def Ladder.bridgePair (l : Ladder) (n a b : ℤ) : Prop :=
  a = b ∨ (a = l.top ∧ b = l.topEnd) ∨ (a = l.bottom ∧ b = l.bottomEnd) ∨
    (a = n - l.topEnd ∧ b = n - l.top) ∨ (a = n - l.bottomEnd ∧ b = n - l.bottom)

private theorem Ladder.bridgePair_iff {l : Ladder} {n a b : ℤ} {P : ℤ → Prop}
    (h : l.bridges n P) (hh : l.bridgePair n a b) : P a ↔ P b := by
  rcases hh with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

/-- Contract the four paths of the ladder to check cyclicity using just the
boundary table. The current sums yield the triangle condition before
contraction. -/
private theorem Ladder.toRotationData {n m : ℤ} {k : ℕ} {l : Ladder}
    (core : Fin k → ℤ) (step : ℤ → Fin k → Fin k) (bridge : Fin k → Fin k) (root : Fin k)
    (hsize : n = 12 * (l.length : ℤ) + (k : ℤ) + 3)
    (hvalid : ∀ j, legal n (l.fullCurrent n core j))
    (huniq : Function.Injective (l.fullCurrent n core))
    (htri : ∀ i j, 0 ≤ i → i < m →
      let b := step i j
      let c := step ((i + core b) % m) b
      core j + core b + core c = n ∨ core j + core b + core c = 2 * n)
    (hbridge : ∀ j, l.bridgePair n (core j) (n - core (bridge j)))
    (hends : ∀ e, l.ends n e → ∃ j, e = n - core j)
    (horbit : ∀ i j, 0 ≤ i → i < m →
      ∃ t : ℕ, ((bridge ∘ step i)^[t]) j = root) :
    Nonempty (RotationData n m) := by
  classical
  let v := l.fullCurrent n core
  let s := l.fullStep step
  have hcard : (Fintype.card ((Fin l.length × Fin 12) ⊕ Fin k) : ℤ) = n - 3 := by
    simp [Fintype.card_sum, Fintype.card_prod, hsize, mul_comm]
  choose idx hidx using covers_offsets hvalid huniq hcard
  let next (i a : ℤ) : ℤ :=
    if h : legal n (n - a) then v (s i (idx (n - a) h)) else 0
  have next_eq (i : ℤ) (j : (Fin l.length × Fin 12) ⊕ Fin k) :
      next i (n - v j) = v (s i j) := by
    have he : n - (n - v j) = v j := by omega
    have hh : legal n (n - (n - v j)) := by rw [he]; exact hvalid j
    rw [show next i (n - v j) = v (s i (idx (n - (n - v j)) hh)) from dif_pos hh]
    rw [show idx (n - (n - v j)) hh = j from huniq ((hidx _ hh).trans he)]
  have prep (a : ℤ) (ha : legal n a) : ∃ j, a = n - v j := by
    let j := idx (n - a) (legal_reverse ha)
    have hj : v j = n - a := hidx _ (legal_reverse ha)
    exact ⟨j, by omega⟩
  refine ⟨⟨next, ?_, ?_, ?_⟩⟩
  · intro i a _ _ ha
    obtain ⟨j, rfl⟩ := prep a ha
    rw [next_eq]
    exact hvalid _
  · intro i a hi hi' ha
    obtain ⟨j, rfl⟩ := prep a ha
    dsimp only
    rw [next_eq, next_eq]
    apply triangle_of_sum (hvalid j) (hvalid _) (hvalid _)
    rcases j with ⟨t, j⟩ | j
    · exact l.sum n t.val j
    · exact htri i j hi hi'
  · intro i P hi hi' h a b ha hb
    have hrow (j : (Fin l.length × Fin 12) ⊕ Fin k) :
        P (n - v j) ↔ P (v (s i j)) := by
      rw [← next_eq]
      exact h _ (legal_reverse (hvalid j))
    obtain ⟨hpaths, hl⟩ := l.paths n P (fun t j => hrow (Sum.inl (t, j)))
    have hc (j : Fin k) : P (n - core j) ↔ P (n - core ((bridge ∘ step i) j)) :=
      (hrow (Sum.inr j)).trans (Ladder.bridgePair_iff hpaths (hbridge (step i j)))
    have hcIter (j : Fin k) (t : ℕ) :
        P (n - core j) ↔ P (n - core (((bridge ∘ step i)^[t]) j)) := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (hc _)
    have hcRoot (j : Fin k) : P (n - core j) ↔ P (n - core root) := by
      obtain ⟨t, ht⟩ := horbit i j hi hi'
      simpa only [ht] using hcIter j t
    have hall (j : (Fin l.length × Fin 12) ⊕ Fin k) :
        P (n - v j) ↔ P (n - core root) := by
      rcases j with ⟨t, j⟩ | j
      · obtain ⟨e, he, hh⟩ := hl t j
        obtain ⟨w, rfl⟩ := hends e he
        exact hh.trans (hcRoot w)
      · exact hcRoot j
    obtain ⟨j, rfl⟩ := prep a ha
    obtain ⟨j', rfl⟩ := prep b hb
    exact (hall j).trans (hall j').symm

private theorem Ladder.fullCurrent_injective {l : Ladder} {n : ℤ} {k : ℕ}
    {core : Fin k → ℤ}
    (hL : Function.Injective (fun p : Fin l.length × Fin 12 => l.current n p.1.val p.2))
    (hC : Function.Injective core)
    (hLC : ∀ (t : Fin l.length) j w, l.current n t.val j ≠ core w) :
    Function.Injective (l.fullCurrent n core) := by
  rintro (⟨t, j⟩ | w) (⟨t', j'⟩ | w') h
  · exact congrArg Sum.inl (hL h)
  · exact False.elim (hLC t j w' h)
  · exact False.elim (hLC t' j' w h.symm)
  · exact congrArg Sum.inr (hC h)

/-- The odd order ladder is closed at both ends by trivalent vertices. -/
private def oddLadder (l : ℕ) : Ladder := ⟨3 * (l : ℤ) + 4, 3 * (l : ℤ) + 2, 3, l⟩

private def oddCore (l : ℤ) (j : Fin 6) : ℤ :=
  ![3 * l + 4, 3 * l + 2, 6 * l + 3, 12 * l + 5, 6 * l + 7, 6 * l + 6] j

private def oddStep (j : Fin 6) : Fin 6 := ![1, 2, 0, 4, 5, 3] j
private def oddBridge (j : Fin 6) : Fin 6 := ![3, 4, 5, 0, 1, 2] j

private theorem odd_legal (l : ℕ) (j : (Fin l × Fin 12) ⊕ Fin 6) :
    legal (12 * (l : ℤ) + 9) ((oddLadder l).fullCurrent (12 * (l : ℤ) + 9) (oddCore l) j) := by
  rcases j with ⟨t, j⟩ | j
  · have ht := t.isLt
    fin_cases j <;> simp [Ladder.fullCurrent, Ladder.current, oddLadder, legal] <;> omega
  · fin_cases j <;> simp [Ladder.fullCurrent, oddCore, legal] <;> omega

set_option maxHeartbeats 0 in
private theorem odd_ladder_injective (l : ℕ) :
    Function.Injective (fun p : Fin l × Fin 12 =>
      (oddLadder l).current (12 * (l : ℤ) + 9) p.1.val p.2) := by
  rintro ⟨t, j⟩ ⟨t', j'⟩ h
  have ht := t.isLt
  have ht' := t'.isLt
  fin_cases j <;> fin_cases j' <;>
    simp [Ladder.current, oddLadder] at h <;>
    first
    | exact False.elim (by omega)
    | have hfin : t = t' := Fin.ext (by omega)
      subst t'
      rfl

set_option maxHeartbeats 0 in
private theorem odd_ladder_disjoint (l : ℕ) (t : Fin l) (j : Fin 12) (w : Fin 6) :
    (oddLadder l).current (12 * (l : ℤ) + 9) t.val j ≠ oddCore l w := by
  have ht := t.isLt
  fin_cases j <;> fin_cases w <;> simp [Ladder.current, oddLadder, oddCore] <;> omega

private theorem odd_core_injective (l : ℕ) : Function.Injective (oddCore l) := by
  intro j j' h
  fin_cases j <;> fin_cases j' <;> simp [oddCore] at h <;> first | rfl | omega

private theorem odd_triangles (l : ℕ) (j : Fin 6) :
    let a := oddCore l j
    let b := oddCore l (oddStep j)
    let c := oddCore l (oddStep (oddStep j))
    a + b + c = 12 * (l : ℤ) + 9 ∨ a + b + c = 2 * (12 * (l : ℤ) + 9) := by
  fin_cases j <;> simp [oddCore, oddStep] <;> omega

private theorem odd_bridges (l : ℕ) (j : Fin 6) :
    (oddLadder l).bridgePair (12 * (l : ℤ) + 9) (oddCore l j)
      (12 * (l : ℤ) + 9 - oddCore l (oddBridge j)) := by
  fin_cases j <;>
    simp [Ladder.bridgePair, Ladder.topEnd, Ladder.bottomEnd, oddLadder, oddCore, oddBridge] <;>
    omega

private theorem odd_ends (l : ℕ) (e : ℤ)
    (he : (oddLadder l).ends (12 * (l : ℤ) + 9) e) :
    ∃ j, e = 12 * (l : ℤ) + 9 - oddCore l j := by
  rcases he with rfl | rfl | rfl | rfl
  · use 3
    simp [Ladder.topEnd, oddLadder, oddCore]
  · use 4
    simp [Ladder.bottomEnd, oddLadder, oddCore]
    omega
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

private theorem odd_orbit : ∀ j : Fin 6, ∃ t : Fin 6, ((oddBridge ∘ oddStep)^[t.val]) j = 0 := by
  decide

private theorem odd_rotation (l : ℕ) :
    ∃ r : Equiv.Perm (Dart (12 * l + 9)), IsRotation r ∧
      ∀ d, ((r * reversal (12 * l + 9)) ^ (3 : ℕ)) d = d := by
  have hc : Nonempty (RotationData (12 * (l : ℤ) + 9) 1) :=
    Ladder.toRotationData (l := oddLadder l) (oddCore l) (fun _ => oddStep) oddBridge 0
      rfl (odd_legal l)
      (Ladder.fullCurrent_injective (odd_ladder_injective l) (odd_core_injective l)
        (odd_ladder_disjoint l))
      (fun _ j _ _ => odd_triangles l j) (odd_bridges l) (odd_ends l)
      (fun _ j _ _ => let ⟨t, ht⟩ := odd_orbit j; ⟨t.val, ht⟩)
  obtain ⟨data⟩ : Nonempty (RotationData (↑(12 * l + 9 : ℕ)) 1) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hc
  exact rotation_of_data (by decide) (one_dvd _) data

/-- For even order, the two rotation tables are selected by vertex parity.
Only the turns outside the ladder depend on that parity. -/
private def evenLadder (l : ℕ) : Ladder := ⟨3 * (l : ℤ) + 4, 3 * (l : ℤ) + 8, 6, l⟩

private def evenCoeffs (j : Fin 21) : ℤ × ℤ :=
  ![(0, 2), (0, 3), (3, 5), (3, 7), (6, 6), (6, 9), (6, 10), (6, 11),
    (12, 22), (12, 21), (9, 19), (9, 17), (6, 18), (6, 15), (6, 14), (6, 13),
    (6, 12), (3, 4), (3, 8), (12, 20), (6, 16)] j

private def evenCore (l : ℤ) (j : Fin 21) : ℤ :=
  (evenCoeffs j).1 * l + (evenCoeffs j).2

private def bit (v : ℤ) : Fin 2 :=
  ⟨(v % 2).toNat, by
    have := Int.emod_nonneg v (by decide : (2 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos v (by decide : (0 : ℤ) < 2)
    omega⟩

private theorem bit_val (v : ℤ) : ((bit v).val : ℤ) = v % 2 :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

/-- The index `p` is the parity of the number of paired columns, and `i` is
the parity of the vertex. The entry at `j` is the successor of the offset
`n - evenCore l j` in the rotation. -/
private def evenTable (p i : Fin 2) (j : Fin 21) : Fin 21 :=
  if p = 0 then
    if i = 0 then
      ![4, 6, 13, 8, 20, 16, 7, 2, 10, 12, 18, 14, 5, 19, 11, 17, 1, 3, 9, 15, 0] j
    else
      ![4, 5, 18, 15, 20, 9, 12, 1, 14, 10, 3, 11, 19, 17, 16, 13, 8, 2, 7, 6, 0] j
  else
    if i = 0 then
      ![4, 16, 17, 10, 20, 18, 12, 13, 3, 14, 8, 1, 19, 2, 15, 9, 5, 11, 7, 6, 0] j
    else
      ![4, 17, 18, 5, 20, 1, 12, 2, 7, 14, 11, 16, 19, 8, 15, 9, 10, 13, 3, 6, 0] j

private def evenStep (l i : ℤ) : Fin 21 → Fin 21 := evenTable (bit l) (bit i)

private def evenBridge (j : Fin 21) : Fin 21 :=
  ![8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 16, 19, 20, 17, 18] j

private theorem even_legal (l : ℕ) (j : (Fin l × Fin 12) ⊕ Fin 21) :
    legal (12 * (l : ℤ) + 24) ((evenLadder l).fullCurrent (12 * (l : ℤ) + 24) (evenCore l) j) := by
  rcases j with ⟨t, j⟩ | j
  · have ht := t.isLt
    fin_cases j <;> simp [Ladder.fullCurrent, Ladder.current, evenLadder, legal] <;> omega
  · fin_cases j <;> simp [Ladder.fullCurrent, evenCore, evenCoeffs, legal] <;> omega

set_option maxHeartbeats 0 in
private theorem even_ladder_injective (l : ℕ) :
    Function.Injective (fun p : Fin l × Fin 12 =>
      (evenLadder l).current (12 * (l : ℤ) + 24) p.1.val p.2) := by
  rintro ⟨t, j⟩ ⟨t', j'⟩ h
  have ht := t.isLt
  have ht' := t'.isLt
  fin_cases j <;> fin_cases j' <;>
    simp [Ladder.current, evenLadder] at h <;>
    first
    | exact False.elim (by omega)
    | have hfin : t = t' := Fin.ext (by omega)
      subst t'
      rfl

set_option maxHeartbeats 0 in
private theorem even_ladder_disjoint (l : ℕ) (t : Fin l) (j : Fin 12) (w : Fin 21) :
    (evenLadder l).current (12 * (l : ℤ) + 24) t.val j ≠ evenCore l w := by
  have ht := t.isLt
  fin_cases j <;> fin_cases w <;> simp [Ladder.current, evenLadder, evenCore, evenCoeffs] <;> omega

private theorem coreOrder_certificate :
    ∀ j k : Fin 21, j ≠ k →
      ((evenCoeffs j).1 ≤ (evenCoeffs k).1 ∧ evenCore 1 j < evenCore 1 k) ∨
      ((evenCoeffs k).1 ≤ (evenCoeffs j).1 ∧ evenCore 1 k < evenCore 1 j) := by
  decide

private theorem even_core_injective (l : ℕ) : Function.Injective (evenCore l) := by
  rcases l with _ | l
  · have hc : ∀ j k : Fin 21, evenCore 0 j = evenCore 0 k → j = k := by decide
    exact hc
  intro j k h
  by_contra hn
  have hl : (0 : ℤ) ≤ (l : ℤ) := by omega
  rcases coreOrder_certificate j k hn with ⟨hjk, hv⟩ | ⟨hkj, hv⟩
  · have hh := mul_nonneg (sub_nonneg.mpr hjk) hl
    simp only [evenCore, mul_one, Nat.cast_succ] at h hv
    nlinarith
  · have hh := mul_nonneg (sub_nonneg.mpr hkj) hl
    simp only [evenCore, mul_one, Nat.cast_succ] at h hv
    nlinarith

private theorem evenSum_certificate : ∀ (p i : Fin 2) (j : Fin 21),
    let b := evenTable p i j
    let cb := evenCoeffs b
    let c := evenTable p (bit ((i.val : ℤ) + (cb.1 * (p.val : ℤ) + cb.2))) b
    let x := evenCoeffs j
    let y := evenCoeffs c
    let aSum := x.1 + cb.1 + y.1
    let bSum := x.2 + cb.2 + y.2
    (aSum = 12 ∧ bSum = 24) ∨ (aSum = 24 ∧ bSum = 48) := by
  decide

private theorem even_color_shift (l : ℕ) (i : ℤ) (hi : 0 ≤ i) (hi' : i < 2)
    (j : Fin 21) :
    bit ((i + evenCore l j) % 2) =
      bit (((bit i).val : ℤ) +
        ((evenCoeffs j).1 *((bit (l : ℤ)).val : ℤ) + (evenCoeffs j).2)) := by
  have hiEq : ((bit i).val : ℤ) = i := (bit_val i).trans (Int.emod_eq_of_lt hi hi')
  apply Fin.ext
  change (((i + evenCore l j) % 2) % 2).toNat =
    ((↑(bit i).val + ((evenCoeffs j).1 * ↑(bit (l : ℤ)).val + (evenCoeffs j).2)) % 2).toNat
  rw [Int.emod_emod, hiEq, bit_val]
  congr 1
  change (i + ((evenCoeffs j).1 * (l : ℤ) + (evenCoeffs j).2)) ≡
    (i + ((evenCoeffs j).1 * ((l : ℤ) % 2) + (evenCoeffs j).2)) [ZMOD 2]
  exact ((((Int.mod_modEq (l : ℤ) 2).symm.mul_left (evenCoeffs j).1).add_right
    (evenCoeffs j).2).add_left i)

private theorem even_triangles (l : ℕ) (i : ℤ) (j : Fin 21) (hi : 0 ≤ i) (hi' : i < 2) :
    let b := evenStep l i j
    let c := evenStep l ((i + evenCore l b) % 2) b
    evenCore l j + evenCore l b + evenCore l c = 12 * (l : ℤ) + 24 ∨
      evenCore l j + evenCore l b + evenCore l c = 2 * (12 * (l : ℤ) + 24) := by
  let p := bit (l : ℤ)
  let d := bit i
  let b := evenTable p d j
  let c := evenTable p (bit ((d.val : ℤ) +
    ((evenCoeffs b).1 * (p.val : ℤ) + (evenCoeffs b).2))) b
  have hc : evenStep l ((i + evenCore l b) % 2) b = c := by
    unfold evenStep
    rw [even_color_shift l i hi hi']
  change evenCore l j + evenCore l b + evenCore l (evenStep l ((i + evenCore l b) % 2) b) = _ ∨
    evenCore l j + evenCore l b + evenCore l (evenStep l ((i + evenCore l b) % 2) b) = _
  rw [hc]
  have h := evenSum_certificate p d j
  change ((evenCoeffs j).1 + (evenCoeffs b).1 + (evenCoeffs c).1=12 ∧
    (evenCoeffs j).2 + (evenCoeffs b).2 + (evenCoeffs c).2=24) ∨
    ((evenCoeffs j).1 + (evenCoeffs b).1 + (evenCoeffs c).1=24 ∧
    (evenCoeffs j).2 + (evenCoeffs b).2 + (evenCoeffs c).2=48) at h
  have hsum : evenCore l j + evenCore l b + evenCore l c =
      ((evenCoeffs j).1 + (evenCoeffs b).1 + (evenCoeffs c).1) * (l : ℤ) +
      ((evenCoeffs j).2 + (evenCoeffs b).2 + (evenCoeffs c).2) := by
    simp only [evenCore, add_mul]
    ring
  rw [hsum]
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl (by rw [h₁, h₂])
  · exact Or.inr (by rw [h₁, h₂]; ring)

private theorem even_bridges (l : ℕ) (j : Fin 21) :
    (evenLadder l).bridgePair (12 * (l : ℤ) + 24) (evenCore l j)
      (12 * (l : ℤ) + 24 - evenCore l (evenBridge j)) := by
  fin_cases j <;>
    simp [Ladder.bridgePair, Ladder.topEnd, Ladder.bottomEnd,
      evenLadder, evenCore, evenCoeffs, evenBridge] <;> omega

private theorem even_ends (l : ℕ) (e : ℤ)
    (he : (evenLadder l).ends (12 * (l : ℤ) + 24) e) :
    ∃ j, e = 12 * (l : ℤ) + 24 - evenCore l j := by
  rcases he with rfl | rfl | rfl | rfl
  · use 19
    simp [Ladder.topEnd, evenLadder, evenCore, evenCoeffs]
  · use 20
    simp [Ladder.bottomEnd, evenLadder, evenCore, evenCoeffs]
    omega
  · use 17
    simp [evenLadder, evenCore, evenCoeffs]
  · use 18
    simp [evenLadder, evenCore, evenCoeffs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem even_orbit : ∀ (p i : Fin 2) (j : Fin 21),
    ∃ t : Fin 21, ((evenBridge ∘ evenTable p i)^[t.val]) j = 0 := by
  decide

private theorem even_rotation (l : ℕ) :
    ∃ r : Equiv.Perm (Dart (12 * l + 24)), IsRotation r ∧
      ∀ d, ((r * reversal (12 * l + 24)) ^ (3 : ℕ)) d = d := by
  have hc : Nonempty (RotationData (12 * (l : ℤ) + 24) 2) :=
    Ladder.toRotationData (l := evenLadder l) (evenCore l) (evenStep l) evenBridge 0
      (by simp [evenLadder]; omega) (even_legal l)
      (Ladder.fullCurrent_injective (even_ladder_injective l) (even_core_injective l)
        (even_ladder_disjoint l))
      (even_triangles l) (even_bridges l) (even_ends l)
      (fun i j _ _ => let ⟨t, ht⟩ := even_orbit (bit (l : ℤ)) (bit i) j; ⟨t.val, ht⟩)
  obtain ⟨data⟩ : Nonempty (RotationData (↑(12 * l + 24 : ℕ)) 2) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hc
  exact rotation_of_data (by decide) ⟨6 * (l : ℤ) + 12, by push_cast; ring⟩ data

/-- The order-twelve rotations from Appendix A of Sun's
*Jungerman ladders and index 2 constructions for genus embeddings of dense
regular graphs* (arXiv:1911.05214), written in offset coordinates. -/
private def smallTable (i : Fin 4) (j : Fin 9) : Fin 9 :=
  ![![6, 2, 3, 8, 1, 7, 0, 5, 4],
    ![4, 3, 0, 1, 2, 8, 5, 6, 7],
    ![0, 4, 1, 2, 6, 5, 8, 3, 7],
    ![4, 1, 0, 8, 2, 6, 7, 3, 5]] i j

private def smallIndex (i : ℤ) : Fin 4 :=
  ⟨(i % 4).toNat, by
    have := Int.emod_nonneg i (by decide : (4 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos i (by decide : (0 : ℤ) < 4)
    omega⟩

private def smallCore (j : Fin 9) : ℤ := (j.val : ℤ) + 2
private def smallStep (i : ℤ) : Fin 9 → Fin 9 := smallTable (smallIndex i)
private def smallBridge (j : Fin 9) : Fin 9 := ![8, 7, 6, 5, 4, 3, 2, 1, 0] j
private def smallLadder : Ladder := ⟨2, 3, 3, 0⟩

private theorem small_triangles : ∀ (i : Fin 4) (j : Fin 9),
    let b := smallStep i.val j
    let c := smallStep (((i.val : ℤ) + smallCore b) % 4) b
    smallCore j + smallCore b + smallCore c = 12 ∨
      smallCore j + smallCore b + smallCore c = 24 := by
  decide

private theorem small_orbits : ∀ (i : Fin 4) (j : Fin 9),
    ∃ t : Fin 9, ((smallBridge ∘ smallTable i)^[t.val]) j = 0 := by
  decide

private theorem small_rotation :
    ∃ r : Equiv.Perm (Dart 12), IsRotation r ∧
      ∀ d, ((r * reversal 12) ^ (3 : ℕ)) d = d := by
  obtain ⟨data⟩ : Nonempty (RotationData 12 4) :=
    Ladder.toRotationData (l := smallLadder) smallCore smallStep smallBridge 0 rfl
      (by
        rintro (⟨t, j⟩ | j)
        · exact Fin.elim0 t
        · change legal 12 (smallCore j)
          have := j.isLt
          unfold legal smallCore
          omega)
      (by
        rintro (⟨t, j⟩ | j) (⟨u, k⟩ | k) h
        · exact Fin.elim0 t
        · exact Fin.elim0 t
        · exact Fin.elim0 u
        · exact congrArg Sum.inr
            ((show ∀ j k : Fin 9, smallCore j = smallCore k → j = k by decide) j k h))
      (by
        intro i j hi hi'
        have hcolor : ((smallIndex i).val : ℤ) = i := by
          change (((i % 4).toNat : ℕ) : ℤ) = i
          rw [Int.emod_eq_of_lt hi hi', Int.toNat_of_nonneg hi]
        simpa only [hcolor, show (2 : ℤ) * 12 = 24 by decide] using
          small_triangles (smallIndex i) j)
      (fun j => Or.inl ((show ∀ j : Fin 9, smallCore j = 12 - smallCore (smallBridge j) by
        decide) j))
      (by
        intro e he
        rcases he with rfl | rfl | rfl | rfl
        · exact ⟨8, by decide⟩
        · exact ⟨7, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩)
      (fun i j _ _ => let ⟨t, ht⟩ := small_orbits (smallIndex i) j; ⟨t.val, ht⟩)
  exact rotation_of_data (by decide) ⟨3, by decide⟩ data

end MB

open MB

theorem MB.main : ∀ n : ℕ, 9 ≤ n → (n % 12 = 0 ∨ n % 12 = 9) →
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ ∀ d, ((r * reversal n) ^ 3) d = d := by
  intro n hn hmod
  rcases hmod with h0 | h9
  · by_cases h : n = 12
    · subst n
      exact small_rotation
    · have he : n = 12 * (n / 12 - 2) + 24 := by omega
      rw [he]
      exact even_rotation _
  · have he : n = 12 * (n / 12) + 9 := by omega
    rw [he]
    exact odd_rotation _
end

section
namespace Ten
open Equiv OMA.S_oeis_a393289

/-- If the number of faces is the largest possible, all faces are triangles. -/
theorem tri_of_eq (n : ℕ) (σ : Fin n → Perm (Fin n)) (h : IsRot n σ)
    (heq : 3 * faces n σ = Nat.card (Dart n)) : ∀ u v, adj n u v → σ (σ v u) v = u := by
  classical
  have hmem : ∀ v u, σ v u ≠ u ↔ adj n v u := by
    intro v u
    rw [← Equiv.Perm.mem_support, (h v).2]; simp
  have hstep : ∀ p : Dart n, adj n p.1.2 (σ p.1.2 p.1.1) := by
    intro p
    have h1 : σ p.1.2 p.1.1 ≠ p.1.1 := (hmem _ _).2 (Pth.l1_symm p.2)
    exact (hmem _ _).1 (fun e => h1 ((σ p.1.2).injective e))
  let f0 : Dart n → Dart n := fun p => ⟨(p.1.2, σ p.1.2 p.1.1), hstep p⟩
  have finj : Function.Injective f0 := by
    intro p q e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h2 : p.1.2 = q.1.2 := e'.1
    have h3 : σ p.1.2 p.1.1 = σ q.1.2 q.1.1 := e'.2
    rw [h2] at h3
    exact Subtype.ext (Prod.ext ((σ q.1.2).injective h3) h2)
  let f : Perm (Dart n) := Equiv.ofBijective f0 (Finite.injective_iff_bijective.mp finj)
  have hf : ∀ p, f p = f0 p := fun p => rfl
  let r : Dart n → Dart n → Prop := fun p q => q.1 = (p.1.2, σ p.1.2 p.1.1)
  have hF : faces n σ = Nat.card (Quot r) := rfl
  have hpow : ∀ (k : ℕ) (x : Dart n), Quot.mk r ((f ^ k) x) = Quot.mk r x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      exact (Quot.sound (r := r) (a := x) (b := f x) rfl).symm
  have hsame : ∀ x y : Dart n, Quot.mk r x = Quot.mk r y → f.SameCycle x y := by
    intro x y e
    let L : Quot r → Quotient (Equiv.Perm.SameCycle.setoid f) :=
      Quot.lift (Quotient.mk (Equiv.Perm.SameCycle.setoid f)) (by
        intro a b hab
        apply Quotient.sound
        have : b = f a := Subtype.ext hab
        show f.SameCycle a b
        rw [this]
        exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))
    exact Quotient.exact (congrArg L e)
  have h1 : ∀ x : Dart n, f x ≠ x := by
    intro x e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h2 : x.1.2 = x.1.1 := e'.1
    exact x.2.1 h2.symm
  have h2 : ∀ x : Dart n, f (f x) ≠ x := by
    intro x e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h3 : σ x.1.2 x.1.1 = x.1.1 := e'.1
    exact (hmem _ _).2 (Pth.l1_symm x.2) h3
  let g : Quot r × Fin 3 → Dart n := fun c => (f ^ c.2.val) c.1.out
  have ginj : Function.Injective g := by
    rintro ⟨c, i⟩ ⟨d, j⟩ e
    change (f ^ i.val) c.out = (f ^ j.val) d.out at e
    have hcd : c = d := by
      have := congrArg (Quot.mk r) e
      rwa [hpow, hpow, Quot.out_eq, Quot.out_eq] at this
    subst hcd
    have hij : i = j := by
      generalize c.out = x at e
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (exfalso
           simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at e
           first
             | exact h1 x e
             | exact h1 x e.symm
             | exact h2 x e
             | exact h2 x e.symm
             | exact h1 x (f.injective e)
             | exact h1 x (f.injective e).symm)
    rw [hij]
  have hcard : Nat.card (Quot r × Fin 3) = 3 * faces n σ := by
    rw [Nat.card_prod, Nat.card_fin, hF, mul_comm]
  have gb : Function.Bijective g := by
    have := Fintype.ofFinite (Quot r)
    have := Fintype.ofFinite (Dart n)
    refine (Fintype.bijective_iff_injective_and_card g).2 ⟨ginj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard, heq]
  have h3 : ∀ x : Dart n, f (f (f x)) = x := by
    intro x
    obtain ⟨⟨c, i⟩, rfl⟩ := gb.2 x
    have hc : f (f (f c.out)) = c.out := by
      obtain ⟨⟨c', j⟩, hj⟩ := gb.2 (f (f (f c.out)))
      have hj : (f ^ j.val) c'.out = f (f (f c.out)) := hj
      have cc : c' = c := by
        have t := congrArg (Quot.mk r) hj
        have t3 : f (f (f c.out)) = (f ^ 3) c.out := rfl
        rw [t3, hpow, hpow, Quot.out_eq, Quot.out_eq] at t
        exact t
      subst cc
      generalize c'.out = y at hj ⊢
      fin_cases j
      · exact hj.symm
      · exact absurd (f.injective (show f y = f (f (f y)) from hj)).symm (h2 y)
      · exact absurd (f.injective (f.injective (show f (f y) = f (f (f y)) from hj))).symm (h1 y)
    show f (f (f ((f ^ i.val) c.out))) = (f ^ i.val) c.out
    have t3 : ∀ y, f (f (f y)) = (f ^ 3) y := fun _ => rfl
    rw [t3] at hc
    rw [t3, ← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hc]
  intro u v huv
  exact congrArg (fun d : Dart n => d.1.1) (h3 ⟨(u, v), huv⟩)

private def nxt : Fin 10 → Fin 10 → Fin 10 := ![
    ![0, 1, 6, 8, 7, 9, 4, 3, 5, 2],
    ![0, 1, 2, 6, 8, 7, 9, 4, 3, 5],
    ![4, 1, 2, 3, 9, 8, 0, 5, 6, 7],
    ![7, 8, 2, 3, 4, 9, 1, 5, 0, 6],
    ![6, 7, 8, 3, 4, 5, 9, 0, 1, 2],
    ![8, 9, 7, 0, 4, 5, 6, 1, 2, 3],
    ![2, 3, 8, 9, 0, 5, 6, 7, 1, 4],
    ![4, 5, 9, 0, 1, 2, 6, 7, 8, 3],
    ![3, 4, 5, 1, 6, 0, 2, 7, 8, 9],
    ![7, 0, 4, 5, 6, 1, 3, 2, 8, 9]]
private def prv : Fin 10 → Fin 10 → Fin 10 := ![
    ![0, 1, 9, 7, 6, 8, 2, 4, 3, 5],
    ![0, 1, 2, 8, 7, 9, 3, 5, 4, 6],
    ![6, 1, 2, 3, 0, 7, 8, 9, 5, 4],
    ![8, 6, 2, 3, 4, 7, 9, 0, 1, 5],
    ![7, 8, 9, 3, 4, 5, 0, 1, 2, 6],
    ![3, 7, 8, 9, 4, 5, 6, 2, 0, 1],
    ![4, 8, 0, 1, 9, 5, 6, 7, 2, 3],
    ![3, 4, 5, 9, 0, 1, 6, 7, 8, 2],
    ![5, 3, 6, 0, 1, 2, 4, 7, 8, 9],
    ![1, 5, 7, 6, 2, 3, 4, 0, 8, 9]]
private def lab : Fin 10 → Fin 10 → Fin 22 := ![
    ![0, 0, 0, 1, 2, 3, 4, 5, 6, 7],
    ![0, 0, 0, 8, 9, 10, 11, 12, 13, 0],
    ![4, 0, 0, 0, 0, 14, 15, 16, 17, 18],
    ![6, 11, 0, 0, 0, 7, 19, 1, 8, 20],
    ![5, 13, 18, 0, 0, 0, 2, 9, 0, 21],
    ![7, 12, 17, 20, 0, 0, 0, 14, 3, 10],
    ![2, 0, 4, 11, 21, 0, 0, 0, 15, 19],
    ![1, 9, 14, 7, 5, 12, 0, 0, 0, 16],
    ![3, 8, 15, 6, 13, 17, 0, 0, 0, 0],
    ![0, 10, 16, 19, 18, 20, 21, 7, 0, 0]]
private def rep : Fin 22 → Fin 10 × Fin 10 := ![(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 9)]

/-- A rotation system of genus three for the path complement of order ten. -/
private def rot (v : Fin 10) : Perm (Fin 10) :=
  ⟨nxt v, prv v, by revert v; decide +kernel, by revert v; decide +kernel⟩

private def step (p : Fin 10 × Fin 10) : Fin 10 × Fin 10 := (p.2, nxt p.2 p.1)

theorem rot_isRot : IsRot 10 rot := by
  have hs : ∀ v u : Fin 10, nxt v u ≠ u ↔ (v ≠ u ∧ v.val + 1 ≠ u.val ∧ u.val + 1 ≠ v.val) := by decide +kernel
  have hc : ∀ v : Fin 10, ∃ x, nxt v x ≠ x ∧ ∀ y, nxt v y ≠ y → ∃ i : Fin 10, (nxt v)^[i.val] x = y := by decide +kernel
  intro v
  constructor
  · obtain ⟨x, h1, h2⟩ := hc v
    refine ⟨x, h1, fun y hy => ?_⟩
    obtain ⟨i, hi⟩ := h2 y hy
    refine ⟨(i.val : ℤ), ?_⟩
    rw [zpow_natCast, ← Perm.iterate_eq_pow]
    exact hi
  · ext u
    rw [Perm.mem_support, @Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨fun h => ⟨Finset.mem_univ _, (hs v u).1 h⟩, fun h => (hs v u).2 h.2⟩

theorem rot_faces : faces 10 rot = 22 := by
  have a1 : ∀ u v : Fin 10, (u ≠ v ∧ u.val + 1 ≠ v.val ∧ v.val + 1 ≠ u.val) → lab v (nxt v u) = lab u v := by decide +kernel
  have a2 : ∀ k : Fin 22, ((rep k).1 ≠ (rep k).2 ∧ (rep k).1.val + 1 ≠ (rep k).2.val ∧ (rep k).2.val + 1 ≠ (rep k).1.val) ∧
      lab (rep k).1 (rep k).2 = k := by decide +kernel
  have a3 : ∀ u v : Fin 10, (u ≠ v ∧ u.val + 1 ≠ v.val ∧ v.val + 1 ≠ u.val) →
      ∃ i : Fin 8, step^[i.val] (rep (lab u v)) = (u, v) := by decide +kernel
  have a4 : ∀ u v : Fin 10, (u ≠ v ∧ u.val + 1 ≠ v.val ∧ v.val + 1 ≠ u.val) →
      (v ≠ nxt v u ∧ v.val + 1 ≠ (nxt v u).val ∧ (nxt v u).val + 1 ≠ v.val) := by decide +kernel
  let r : Dart 10 → Dart 10 → Prop := fun p q => q.1 = (p.1.2, rot p.1.2 p.1.1)
  have mv : ∀ (i : ℕ) (p : Dart 10), ∃ q : Dart 10, q.1 = step^[i] p.1 ∧ Quot.mk r p = Quot.mk r q := by
    intro i
    induction i with
    | zero => exact fun p => ⟨p, rfl, rfl⟩
    | succ i ih =>
      intro p
      obtain ⟨q, h1, h2⟩ := ih p
      refine ⟨⟨step q.1, a4 _ _ q.2⟩, ?_, h2.trans (Quot.sound rfl)⟩
      rw [Function.iterate_succ_apply', ← h1]
  have e : Quot r ≃ Fin 22 :=
    { toFun := Quot.lift (fun p => lab p.1.1 p.1.2) (by
        intro p q h
        have h : q.1 = (p.1.2, nxt p.1.2 p.1.1) := h
        show lab p.1.1 p.1.2 = lab q.1.1 q.1.2
        rw [h]; exact (a1 _ _ p.2).symm)
      invFun := fun k => Quot.mk r ⟨rep k, (a2 k).1⟩
      left_inv := by
        rintro ⟨p⟩
        obtain ⟨i, hi⟩ := a3 _ _ p.2
        obtain ⟨q, h1, h2⟩ := mv i.val ⟨rep (lab p.1.1 p.1.2), (a2 _).1⟩
        have : q = p := Subtype.ext (h1.trans hi)
        rw [this] at h2
        exact h2
      right_inv := fun k => (a2 k).2 }
  exact (Nat.card_congr e).trans (Nat.card_fin 22)

theorem genus_ten : genus 10 = 3 := by
  have hD := Pth.l1_card 10 (by omega)
  have hmem : 3 ∈ {g : ℕ | ∃ σ : Fin 10 → Equiv.Perm (Fin 10), IsRot 10 σ ∧
      2 * ((10 : ℕ) : ℤ) - (Nat.card (Dart 10) : ℤ) + 2 * (faces 10 σ : ℤ) = 4 - 4 * (g : ℤ)} := by
    refine ⟨rot, rot_isRot, ?_⟩
    rw [rot_faces]; push_cast; omega
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨3, hmem⟩ ?_)
  rintro g ⟨τ, hτ, e⟩
  by_contra hg
  have hF := (Pth.l1_faces 10 τ hτ).1
  have h24 : 3 * faces 10 τ = Nat.card (Dart 10) := by push_cast at e; omega
  have tri := tri_of_eq 10 τ hτ h24
  obtain ⟨r, hr, hf⟩ := CycBridge.cycle_of_tri (n := 10) (by omega) τ (fun v => (hτ v).1)
    (fun v u => by rw [← Perm.mem_support, (hτ v).2, @Finset.mem_filter _ _ (Classical.decPred _)]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩) tri
  have h23 : CycDefs.faces r = 23 := by omega
  have := MA.main.2.2 (show CycDefs.HasEmbeddingGenus 10 2 from ⟨r, hr, by rw [h23]; norm_num⟩)
  omega
end Ten
end

section
namespace AddE
open Equiv

/-- Insert a fixed point `N` after `a` in a cycle. -/
theorem ins {X : Type} [Finite X] [DecidableEq X] (f : Perm X) (hf : f.IsCycle) {a N : X} (ha : f a ≠ a) (hN : f N = N) :
    (f * swap a N).IsCycle := by
  have aN : a ≠ N := by rintro rfl; exact ha hN
  have g1 : (f * swap a N) a = N := by rw [Perm.mul_apply, swap_apply_left, hN]
  have g2 : (f * swap a N) N = f a := by rw [Perm.mul_apply, swap_apply_right]
  have g3 : ∀ x, x ≠ a → x ≠ N → (f * swap a N) x = f x := fun x h1 h2 => by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have sN : (f * swap a N).SameCycle a N := by
    have := (Perm.sameCycle_apply_right (f := f * swap a N)).2 (Perm.SameCycle.refl _ a)
    rwa [g1] at this
  have fixN : ∀ i : ℕ, (f ^ i) N = N := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Perm.mul_apply, ih, hN]
  have key : ∀ i : ℕ, (f * swap a N).SameCycle a ((f ^ i) a) := by
    intro i
    induction i with
    | zero => exact Perm.SameCycle.refl _ _
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases h : (f ^ i) a = a
      · rw [h, ← g2]; exact (Perm.sameCycle_apply_right).2 sN
      · have h' : (f ^ i) a ≠ N := fun e => aN ((f ^ i).injective (e.trans (fixN i).symm))
        rw [← g3 _ h h']; exact (Perm.sameCycle_apply_right).2 ih
  refine ⟨a, by rw [g1]; exact aN.symm, fun y hy => ?_⟩
  by_cases h1 : y = N
  · rw [h1]; exact sN
  by_cases h2 : y = a
  · rw [h2]
  rw [g3 y h2 h1] at hy
  obtain ⟨i, hi⟩ := hf.exists_pow_eq ha hy
  rw [← hi]; exact key i

private def C (n : ℕ) (v u : Fin n) : Prop := v ≠ u ∧ (v.val + 1) % n ≠ u.val ∧ (u.val + 1) % n ≠ v.val

open CycDefs in
/-- A triangular rotation of the darts of the cycle complement, vertex by vertex. -/
theorem split {n : ℕ} (hn : 9 ≤ n) (r : Perm (Dart n)) (hr : IsRotation r)
    (h3 : ∀ d, ((r * reversal n) ^ 3) d = d) :
    ∃ τ : Fin n → Perm (Fin n), (∀ v, (τ v).IsCycle) ∧ (∀ v u, τ v u ≠ u ↔ C n v u) ∧
      ∀ u v, C n u v → τ (τ v u) v = u := by
  classical
  have sy : ∀ {a b : Fin n}, C n a b → C n b a := fun h => ⟨h.1.symm, h.2.2, h.2.1⟩
  let t : Fin n → Fin n → Fin n := fun v u => if h : C n v u then (r ⟨(v, u), h⟩).val.2 else u
  have t1 : ∀ v u (h : C n v u), (r ⟨(v, u), h⟩).val = (v, t v u) := by
    intro v u h
    refine Prod.ext (hr.1 _) ?_
    show _ = t v u
    simp only [t, dif_pos h]
  have t2 : ∀ v u, ¬ C n v u → t v u = u := fun v u h => dif_neg h
  have t3 : ∀ v u, C n v u → C n v (t v u) := by
    intro v u h
    have := (r ⟨(v, u), h⟩).property
    rw [t1] at this; exact this
  have tinj : ∀ v, Function.Injective (t v) := by
    intro v a b e
    by_cases ha : C n v a <;> by_cases hb : C n v b
    · have : r ⟨(v, a), ha⟩ = r ⟨(v, b), hb⟩ := Subtype.ext (by rw [t1, t1, e])
      exact congrArg (fun d : Dart n => d.val.2) (r.injective this)
    · rw [t2 v b hb] at e; exact absurd (e ▸ t3 v a ha) hb
    · rw [t2 v a ha] at e; exact absurd (e.symm ▸ t3 v b hb) ha
    · rwa [t2 v a ha, t2 v b hb] at e
  let τ : Fin n → Perm (Fin n) := fun v => Equiv.ofBijective (t v) (Finite.injective_iff_bijective.mp (tinj v))
  have hτ : ∀ v u, τ v u = t v u := fun _ _ => rfl
  have ph : ∀ u v (h : C n u v), ((r * reversal n) ⟨(u, v), h⟩).val = (v, t v u) := by
    intro u v h
    exact t1 v u (sy h)
  have tri : ∀ u v, C n u v → t (t v u) v = u := by
    intro u v h
    have e1 : (r * reversal n) ⟨(u, v), h⟩ = ⟨(v, t v u), t3 _ _ (sy h)⟩ := Subtype.ext (ph u v h)
    have e2 : (r * reversal n) ⟨(v, t v u), t3 _ _ (sy h)⟩ = ⟨(t v u, t (t v u) v), t3 _ _ (sy (t3 _ _ (sy h)))⟩ :=
      Subtype.ext (ph _ _ _)
    have e3 := h3 ⟨(u, v), h⟩
    have e4 : ((r * reversal n) ^ 3) ⟨(u, v), h⟩ = (r * reversal n) ((r * reversal n) ((r * reversal n) ⟨(u, v), h⟩)) := rfl
    rw [e4, e1, e2] at e3
    have e5 := congrArg Subtype.val e3
    rw [ph] at e5
    exact (Prod.ext_iff.mp e5).1
  have ne : ∀ v u, C n v u → t v u ≠ u := by
    intro v u h e
    -- then the face through `(u, v)` returns after two steps
    have h1 := tri u v (sy h)
    rw [e] at h1
    exact (t3 u v (sy h)).1 h1.symm
  refine ⟨τ, fun v => ?_, fun v u => ⟨fun h => ?_, fun h => ne v u h⟩, tri⟩
  · obtain ⟨eq, heq⟩ := CycBridge.dart_equiv (n := n) (by omega)
    obtain ⟨d, hd⟩ : ∃ d : Dart n, d.val.1 = v := ⟨eq (v, ⟨0, by omega⟩), heq _⟩
    obtain ⟨⟨v', a⟩, ha⟩ := d
    have hd : v' = v := hd
    subst hd
    refine ⟨a, ne _ a ha, fun y hy => ?_⟩
    have hy' : C n v' y := by by_contra c; exact hy (t2 _ _ c)
    obtain ⟨i, hi⟩ := (hr.2 ⟨(v', a), ha⟩ ⟨(v', y), hy'⟩ rfl).exists_nat_pow_eq
    have pw : ∀ i : ℕ, ((r ^ i) ⟨(v', a), ha⟩).val = (v', ((τ v') ^ i) a) := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        have hc : C n v' (((τ v') ^ i) a) := by
          have := ((r ^ i) ⟨(v', a), ha⟩).property
          rw [ih] at this; exact this
        have : (r ^ i) ⟨(v', a), ha⟩ = ⟨(v', ((τ v') ^ i) a), hc⟩ := Subtype.ext ih
        rw [pow_succ', Perm.mul_apply, this, t1, pow_succ', Perm.mul_apply]
        rfl
    refine ⟨(i : ℤ), ?_⟩
    rw [zpow_natCast]
    have := pw i
    rw [hi] at this
    exact (Prod.ext_iff.mp this).2.symm
  · by_contra c; exact h (t2 _ _ c)

open OMA.S_oeis_a393289 in
/-- Joining the ends of the path turns two triangles into one face of length eight. -/
theorem add {n : ℕ} (hn : 9 ≤ n) (τ : Fin n → Perm (Fin n)) (cyc : ∀ v, (τ v).IsCycle)
    (supp : ∀ v u, τ v u ≠ u ↔ C n v u) (tri : ∀ u v, C n u v → τ (τ v u) v = u) :
    ∃ σ, IsRot n σ ∧ 3 * faces n σ + 5 = Nat.card (Dart n) := by
  classical
  have sy : ∀ {a b : Fin n}, C n a b → C n b a := fun h => ⟨h.1.symm, h.2.2, h.2.1⟩
  have nx : ∀ {v u}, C n v u → C n v (τ v u) := by
    intro v u h
    exact (supp v _).1 (fun e => (supp v u).2 h ((τ v).injective e))
  obtain ⟨z, hz⟩ : ∃ z : Fin n, z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Fin n, N.val = n - 1 := ⟨⟨n - 1, by omega⟩, rfl⟩
  have cA : ∀ v u, C n v u ↔ (adj n v u ∧ ¬ (v = z ∧ u = N) ∧ ¬ (v = N ∧ u = z)) := by
    intro v u
    have := CycBridge.cadj_iff (n := n) (by omega) v u
    simp only [CycBridge.A, CycBridge.Del, not_or] at this
    simp only [C, adj, Fin.ext_iff, hz, hN] at this ⊢
    exact this
  have zN : z ≠ N := by rw [Ne, Fin.ext_iff, hz, hN]; omega
  have czN : ¬ C n z N := fun h => ((cA _ _).1 h).2.1 ⟨rfl, rfl⟩
  have cNz : ¬ C n N z := fun h => czN (sy h)
  have fz : τ z N = N := by by_contra h; exact czN ((supp _ _).1 h)
  have fN : τ N z = z := by by_contra h; exact cNz ((supp _ _).1 h)
  obtain ⟨a, za⟩ : ∃ a, C n z a := by
    obtain ⟨x, hx, -⟩ := cyc z; exact ⟨x, (supp _ _).1 hx⟩
  obtain ⟨e, Ne'⟩ : ∃ e, C n N e := by
    obtain ⟨x, hx, -⟩ := cyc N; exact ⟨x, (supp _ _).1 hx⟩
  obtain ⟨b, hb⟩ : ∃ b, τ z a = b := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, τ N e = d := ⟨_, rfl⟩
  have zb : C n z b := hb ▸ nx za
  have Nd : C n N d := hd ▸ nx Ne'
  have b1 : τ b z = a := by have := tri a z (sy za); rwa [hb] at this
  have b2 : τ a b = z := by have := tri z b zb; rwa [b1] at this
  have d1 : τ d N = e := by have := tri e N (sy Ne'); rwa [hd] at this
  have d2 : τ e d = N := by have := tri N d Nd; rwa [d1] at this
  have nz : ∀ {x}, C n z x → x ≠ z ∧ x ≠ N := fun h => ⟨h.1.symm, fun k => czN (k ▸ h)⟩
  have nN : ∀ {x}, C n N x → x ≠ z ∧ x ≠ N := fun h => ⟨fun k => cNz (k ▸ h), h.1.symm⟩
  let σ : Fin n → Perm (Fin n) := fun v => if v = z then τ z * swap a N else if v = N then τ N * swap e z else τ v
  have s0 : σ z = τ z * swap a N := if_pos rfl
  have sN : σ N = τ N * swap e z := by simp only [σ, if_neg zN.symm, if_true]
  have s1 : ∀ v, v ≠ z → v ≠ N → σ v = τ v := fun v h1 h2 => by simp only [σ, if_neg h1, if_neg h2]
  have za' : σ z a = N := by rw [s0, Perm.mul_apply, swap_apply_left, fz]
  have zN' : σ z N = b := by rw [s0, Perm.mul_apply, swap_apply_right, hb]
  have zx : ∀ x, x ≠ a → x ≠ N → σ z x = τ z x := fun x h1 h2 => by
    rw [s0, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have Ne2 : σ N e = z := by rw [sN, Perm.mul_apply, swap_apply_left, fN]
  have Nz' : σ N z = d := by rw [sN, Perm.mul_apply, swap_apply_right, hd]
  have Nx : ∀ x, x ≠ e → x ≠ z → σ N x = τ N x := fun x h1 h2 => by
    rw [sN, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have ssupp : ∀ v u, σ v u ≠ u ↔ adj n v u := by
    intro v u
    have cv := cA v u
    by_cases h1 : v = z
    · subst h1
      by_cases h2 : u = N
      · subst h2
        rw [zN']
        refine iff_of_true (nz zb).2 ?_
        simp only [adj, ne_eq, Fin.ext_iff, hz, hN]; omega
      · have hcv : C n v u ↔ adj n v u := by
          rw [cv]; exact ⟨fun h => h.1, fun h => ⟨h, fun k => h2 k.2, fun k => zN k.1⟩⟩
        rw [← hcv]
        by_cases h3 : u = a
        · subst h3; rw [za']; exact iff_of_true (nz za).2.symm za
        · rw [zx u h3 h2]; exact supp _ _
    by_cases h1' : v = N
    · subst h1'
      by_cases h2 : u = z
      · subst h2
        rw [Nz']
        refine iff_of_true (nN Nd).1 ?_
        simp only [adj, ne_eq, Fin.ext_iff, hz, hN]; omega
      · have hcv : C n v u ↔ adj n v u := by
          rw [cv]; exact ⟨fun h => h.1, fun h => ⟨h, fun k => h1 k.1, fun k => h2 k.2⟩⟩
        rw [← hcv]
        by_cases h3 : u = e
        · subst h3; rw [Ne2]; exact iff_of_true (nN Ne').1.symm Ne'
        · rw [Nx u h3 h2]; exact supp _ _
    rw [s1 v h1 h1', supp, cv]
    exact ⟨fun h => h.1, fun h => ⟨h, fun k => h1 k.1, fun k => h1' k.1⟩⟩
  have scyc : ∀ v, (σ v).IsCycle := by
    intro v
    by_cases h1 : v = z
    · rw [h1, s0]; exact ins _ (cyc z) ((supp _ _).2 za) fz
    by_cases h2 : v = N
    · rw [h2, sN]; exact ins _ (cyc N) ((supp _ _).2 Ne') fN
    rw [s1 v h1 h2]; exact cyc v
  have hrot : IsRot n σ := by
    intro v
    refine ⟨scyc v, ?_⟩
    ext u
    rw [Perm.mem_support, ssupp, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
  have asy : ∀ {a b : Fin n}, adj n a b → adj n b a := Pth.l1_symm
  have snx : ∀ p : Dart n, adj n p.1.2 (σ p.1.2 p.1.1) := by
    intro p
    exact (ssupp _ _).1 (fun k => (ssupp _ _).2 (asy p.2) ((σ _).injective k))
  let f0 : Dart n → Dart n := fun p => ⟨(p.1.2, σ p.1.2 p.1.1), snx p⟩
  have finj : Function.Injective f0 := by
    intro p q k
    have k' := Prod.ext_iff.mp (Subtype.ext_iff.mp k)
    have h2 : p.1.2 = q.1.2 := k'.1
    have h3 : σ p.1.2 p.1.1 = σ q.1.2 q.1.1 := k'.2
    rw [h2] at h3
    exact Subtype.ext (Prod.ext ((σ q.1.2).injective h3) h2)
  let f : Perm (Dart n) := Equiv.ofBijective f0 (Finite.injective_iff_bijective.mp finj)
  have hf : ∀ p, (f p).1 = (p.1.2, σ p.1.2 p.1.1) := fun p => rfl
  -- the face of length eight
  let P : Fin 8 → Fin n × Fin n := ![(a, z), (z, N), (N, d), (d, e), (e, N), (N, z), (z, b), (b, a)]
  have az := nz za
  have bz := nz zb
  have eN := nN Ne'
  have dN := nN Nd
  have ab : C n a b := (supp a b).1 (by rw [b2]; exact bz.1.symm)
  have de : C n d e := sy ((supp e d).1 (by rw [d2]; exact dN.2.symm))
  have aA : ∀ {x y}, C n x y → adj n x y := fun h => ((cA _ _).1 h).1
  have Nza : adj n N z := by simp only [adj, ne_eq, Fin.ext_iff, hz, hN]; omega
  have Pa : ∀ i, adj n (P i).1 (P i).2 := by
    intro i
    fin_cases i
    · exact aA (sy za)
    · exact asy Nza
    · exact aA Nd
    · exact aA de
    · exact aA (sy Ne')
    · exact Nza
    · exact aA zb
    · exact aA (sy ab)
  have Pn : ∀ i : Fin 8, ((P i).2, σ (P i).2 (P i).1) = P (i + 1) := by
    intro i
    fin_cases i
    · show (z, σ z a) = (z, N); rw [za']
    · show (N, σ N z) = (N, d); rw [Nz']
    · show (d, σ d N) = (d, e); rw [s1 d dN.1 dN.2, d1]
    · show (e, σ e d) = (e, N); rw [s1 e eN.1 eN.2, d2]
    · show (N, σ N e) = (N, z); rw [Ne2]
    · show (z, σ z N) = (z, b); rw [zN']
    · show (b, σ b z) = (b, a); rw [s1 b bz.1 bz.2, b1]
    · show (a, σ a b) = (a, z); rw [s1 a az.1 az.2, b2]
  have dab : ¬ (d = b ∧ e = a) := by
    rintro ⟨h1, h2⟩
    rw [h1, h2, b2] at d2; exact zN d2
  have Pinj : Function.Injective P := by
    intro i j h
    have h1 := (Prod.ext_iff.mp h).1
    have h2 := (Prod.ext_iff.mp h).2
    obtain ⟨a1, a2⟩ := az; obtain ⟨b1', b2'⟩ := bz; obtain ⟨e1, e2⟩ := eN; obtain ⟨d1', d2'⟩ := dN
    clear h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h1 a1 | exact absurd h1 a2 | exact absurd h1 b1' | exact absurd h1 b2'
      | exact absurd h1 e1 | exact absurd h1 e2 | exact absurd h1 d1' | exact absurd h1 d2' | exact absurd h1 zN
      | exact absurd h1.symm a1 | exact absurd h1.symm a2 | exact absurd h1.symm b1' | exact absurd h1.symm b2'
      | exact absurd h1.symm e1 | exact absurd h1.symm e2 | exact absurd h1.symm d1' | exact absurd h1.symm d2' | exact absurd h1.symm zN
      | exact absurd h2 a1 | exact absurd h2 a2 | exact absurd h2 b1' | exact absurd h2 b2'
      | exact absurd h2 e1 | exact absurd h2 e2 | exact absurd h2 d1' | exact absurd h2 d2' | exact absurd h2 zN
      | exact absurd h2.symm a1 | exact absurd h2.symm a2 | exact absurd h2.symm b1' | exact absurd h2.symm b2'
      | exact absurd h2.symm e1 | exact absurd h2.symm e2 | exact absurd h2.symm d1' | exact absurd h2.symm d2' | exact absurd h2.symm zN
      | exact (dab (And.intro (show d = b from h1) (show e = a from h2))).elim
      | exact (dab (And.intro (show d = b from Eq.symm h1) (show e = a from Eq.symm h2))).elim
  let q : Fin 8 → Dart n := fun i => ⟨P i, Pa i⟩
  have qinj : Function.Injective q := fun i j h => Pinj (congrArg Subtype.val h)
  have fq : ∀ i, f (q i) = q (i + 1) := fun i => Subtype.ext (Pn i)
  let Q : Dart n → Prop := fun x => ∃ i, q i = x
  have hQ : ∀ x, Q (f x) ↔ Q x := by
    intro x
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i - 1, f.injective ?_⟩
      rw [fq, sub_add_cancel, hi]
    · rintro ⟨i, rfl⟩; exact ⟨i + 1, (fq i).symm⟩
  have fpow : ∀ (k : ℕ) (i : Fin 8), (f ^ k) (q i) = q (i + Fin.ofNat 8 k) := by
    intro k
    induction k with
    | zero => intro i; exact congrArg q (by revert i; decide)
    | succ k ih =>
      intro i
      rw [pow_succ', Perm.mul_apply, ih, fq]
      congr 1
      apply Fin.ext
      simp only [Fin.val_add, Fin.ofNat, Fin.val_one]
      omega
  have c8 := Del.count_free f Q hQ 8 (by omega) (by
      rintro x ⟨i, rfl⟩
      rw [fpow]; exact congrArg q (by revert i; decide)) (by
      rintro x ⟨i, rfl⟩ k k0 k8 h
      rw [fpow] at h
      have h := congrArg Fin.val (qinj h)
      simp only [Fin.val_add, Fin.ofNat] at h
      have := i.isLt
      omega)
  have cQ : Nat.card {x // Q x} = 8 := (Nat.card_range_of_injective qinj).trans (Nat.card_fin 8)
  -- away from it nothing changed
  have away : ∀ x : Dart n, ¬ Q x → C n x.1.1 x.1.2 ∧ (f x).1 = (x.1.2, τ x.1.2 x.1.1) := by
    rintro ⟨⟨u, v⟩, hx⟩ hq
    have no : ∀ i, P i ≠ (u, v) := fun i k => hq ⟨i, Subtype.ext k⟩
    have n1 : ¬ (u = z ∧ v = N) := fun k => no 1 (by rw [k.1, k.2]; rfl)
    have n5 : ¬ (u = N ∧ v = z) := fun k => no 5 (by rw [k.1, k.2]; rfl)
    have n0 : ¬ (u = a ∧ v = z) := fun k => no 0 (by rw [k.1, k.2]; rfl)
    have n4 : ¬ (u = e ∧ v = N) := fun k => no 4 (by rw [k.1, k.2]; rfl)
    refine ⟨(cA _ _).2 ⟨hx, n1, n5⟩, ?_⟩
    show (v, σ v u) = (v, τ v u)
    by_cases h1 : v = z
    · subst h1; rw [zx u (fun k => n0 ⟨k, rfl⟩) (fun k => n5 ⟨k, rfl⟩)]
    by_cases h2 : v = N
    · subst h2; rw [Nx u (fun k => n4 ⟨k, rfl⟩) (fun k => n1 ⟨k, rfl⟩)]
    rw [s1 v h1 h2]
  have c3 := Del.count_free f (fun x => ¬ Q x) (fun x => not_congr (hQ x)) 3 (by omega) (by
      intro x hx
      obtain ⟨c1, e1⟩ := away x hx
      have hx2 := (not_congr (hQ x)).2 hx
      obtain ⟨c2, e2⟩ := away _ hx2
      have hx3 := (not_congr (hQ _)).2 hx2
      obtain ⟨-, e3⟩ := away _ hx3
      show f (f (f x)) = x
      apply Subtype.ext
      have t1 := tri _ _ c1
      have t2 := tri _ _ c2
      rw [e1] at t2
      simp only [t1] at t2
      rw [e3, e2, e1]
      simp only [t1, t2]) (by
      intro x hx i i0 i3
      obtain ⟨c1, e1⟩ := away x hx
      have hx2 := (not_congr (hQ x)).2 hx
      obtain ⟨-, e2⟩ := away _ hx2
      interval_cases i
      · intro h
        have h : f x = x := h
        rw [h] at e1
        exact c1.1 (congrArg Prod.fst e1)
      · intro h
        have h : f (f x) = x := h
        rw [h, e1] at e2
        exact (supp _ _).2 (sy c1) (congrArg Prod.fst e2).symm)
  have tot := Nat.card_congr (Equiv.sumCompl (fun c : Quotient (Perm.SameCycle.setoid f) => Q c.out))
  have tot' := Nat.card_congr (Equiv.sumCompl Q)
  rw [Nat.card_sum] at tot tot'
  have hF : faces n σ = Nat.card (Quotient (Perm.SameCycle.setoid f)) := by
    unfold faces
    refine Nat.card_congr ⟨Quot.lift (Quotient.mk (Perm.SameCycle.setoid f)) ?_, Quotient.lift (s := Perm.SameCycle.setoid f) (Quot.mk _) ?_, ?_, ?_⟩
    · intro a b h
      have h : b = f a := Subtype.ext (h.trans (hf a).symm)
      subst h
      exact Quotient.sound (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
    · intro a b h
      obtain ⟨i, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq (show f.SameCycle a b from h)
      clear h
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (Quot.sound (hf _))
    · rintro ⟨x⟩; rfl
    · rintro ⟨x⟩; rfl
  refine ⟨σ, hrot, ?_⟩
  rw [hF]
  omega

open OMA.S_oeis_a393289 in
/-- The orders 0 and 9 modulo 12. -/
theorem fam (n : ℕ) (hn : 8 ≤ n) (h : n % 12 = 0 ∨ n % 12 = 9) :
    (genus n : ℤ) = ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉ := by
  have hn9 : 9 ≤ n := by omega
  obtain ⟨r, hr, h3⟩ := MB.main n hn9 h
  obtain ⟨τ, c, s, t⟩ := split hn9 r hr h3
  obtain ⟨σ, hσ, hf⟩ := add hn9 τ c s t
  obtain ⟨g, hg⟩ : ∃ g, n * n + 24 = 9 * n + 12 * g := by
    rcases h with h | h
    · obtain ⟨q, rfl⟩ : ∃ q, n = 12*q+12 := ⟨n/12-1, by omega⟩
      exact ⟨12*(q*q)+15*q+5, by ring⟩
    · obtain ⟨q, rfl⟩ : ∃ q, n = 12*q+9 := ⟨n/12, by omega⟩
      exact ⟨12*(q*q)+9*q+2, by ring⟩
  have hD := Pth.l1_card n (by omega)
  have hD' : (Nat.card (Dart n) : ℤ) + 3 * (n:ℤ) = (n:ℤ) * n + 2 := by exact_mod_cast hD
  have hg' : (n:ℤ) * n + 24 = 9 * n + 12 * g := by exact_mod_cast hg
  have hf' : 3 * (faces n σ : ℤ) + 5 = Nat.card (Dart n) := by exact_mod_cast hf
  have hmem : g ∈ {g : ℕ | ∃ σ : Fin n → Equiv.Perm (Fin n), IsRot n σ ∧
      2 * (n : ℤ) - (Nat.card (Dart n) : ℤ) + 2 * (faces n σ : ℤ) = 4 - 4 * (g : ℤ)} := ⟨σ, hσ, by omega⟩
  have hG : genus n = g := by
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨g, hmem⟩ ?_)
    rintro g' ⟨τ', hτ, e⟩
    have hF := (Pth.l1_faces n τ' hτ).1
    have hF' : 3 * (faces n τ' : ℤ) ≤ (Nat.card (Dart n) : ℤ) := by exact_mod_cast hF
    omega
  have hq : (n : ℚ) * n + 24 = 9 * n + 12 * g := by exact_mod_cast hg
  rw [hG, eq_comm, Int.ceil_eq_iff]
  push_cast
  constructor <;> nlinarith
end AddE
end

end PathA

namespace OMA.R_oeis_a393289_R2_H1_R1

/-- The orders n % 12 = 4. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n % 12 = 4 →
    (OMA.S_oeis_a393289.genus n : ℤ) = ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉

/-- The orders n % 12 = 5. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n % 12 = 5 →
    (OMA.S_oeis_a393289.genus n : ℤ) = ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉

/-- The orders (n % 12 = 8 ∨ n % 36 = 13 ∨ n % 36 = 25). -/
def H3 : Prop :=
  ∀ n : ℕ, 8 ≤ n → (n % 12 = 8 ∨ n % 36 = 13 ∨ n % 36 = 25) →
    (OMA.S_oeis_a393289.genus n : ℤ) = ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉

theorem main : H1 → H2 → H3 → OMA.R_oeis_a393289_R2.H1 := by
  intro a b c
  refine ⟨PathA.Ten.genus_ten, fun n hn h => ?_⟩
  rcases h with h | h | h | h | h | h | h
  · exact PathA.AddE.fam n hn (.inl h)
  · exact a n hn h
  · exact b n hn h
  · exact c n hn (.inl h)
  · exact PathA.AddE.fam n hn (.inr h)
  · exact c n hn (.inr (.inl h))
  · exact c n hn (.inr (.inr h))

end OMA.R_oeis_a393289_R2_H1_R1
