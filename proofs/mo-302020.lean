import OMAStatements.S_mo_302020
/- References:
Oscar Randal-Williams, comments on Fibre restriction and Leray–Hirsch, 2018, https://mathoverflow.net/questions/302020/fibre-restriction-and-leray-hirsch
Repository proof proofs/mo-158066.lean, direct-sum construction from coordinate projections.
-/

-- Problem: mo-302020 (statement written in this run, statements/mo-302020.lean)
-- Credit: @julianibarz

open OMA.S_mo_302020
open scoped BigOperators

namespace OMA.Mo302020

noncomputable abbrev projection {R : Type*} [CommRing R]
    (G : ℕ → AddSubgroup R) [GradedRing G] (d : ℕ) : R →+ R :=
  GradedRing.proj G d

lemma projection_of_mem {R : Type*} [CommRing R]
    (G : ℕ → AddSubgroup R) [GradedRing G] {d t : ℕ}
    {x : R} (hx : x ∈ G d) :
    projection G t x = if t = d then x else 0 := by
  classical
  by_cases ht : t = d
  · subst t
    rw [if_pos rfl, GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_same G hx
  · rw [if_neg ht]
    change (DirectSum.decompose G x t : R) = 0
    rw [DirectSum.decompose_of_mem_ne G hx (Ne.symm ht)]

lemma projection_shift {B E : Type*} [CommRing B] [CommRing E]
    (G : ℕ → AddSubgroup B) [GradedRing G] (H : ℕ → AddSubgroup E) [GradedRing H]
    (f : B →+* E) (hf : ∀ d x, x ∈ G d → f x ∈ H d)
    {t : ℕ} {y : E} (hy : y ∈ H t) (d : ℕ) (x : B) :
    projection H d (f x * y) = if t ≤ d then f (projection G (d - t) x) * y else 0 := by
  refine DirectSum.Decomposition.inductionOn G
    (motive := fun x => projection H d (f x * y) =
      if t ≤ d then f (projection G (d - t) x) * y else 0) ?_ ?_ ?_ x
  · simp
  · intro u a
    rw [projection_of_mem H (SetLike.mul_mem_graded (hf u a a.property) hy),
      projection_of_mem G a.property]
    by_cases h : d = u + t
    · have ht : t ≤ d := by omega
      have hu : d - t = u := by omega
      rw [if_pos h, if_pos ht, if_pos hu]
    · by_cases ht : t ≤ d
      · have hu : d - t ≠ u := by omega
        rw [if_neg h, if_pos ht, if_neg hu, map_zero, zero_mul]
      · rw [if_neg h, if_neg ht]
  · intro a b ha hb
    by_cases ht : t ≤ d <;> simp [map_add, add_mul, ha, hb, ht]

lemma int_mul_mu_nonzero {h s : ℕ} (hs : s ≤ h) (c : ℤ) (hc : c ≠ 0) :
    (c : CPnCohomology h) * muClass h ^ s ≠ 0 := by
  intro hz
  let I : Ideal (Polynomial ℤ) := Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (h + 1)}
  have hm : Ideal.Quotient.mk I (Polynomial.C c * Polynomial.X ^ s) = 0 := by
    simpa [I, muClass] using hz
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
  have he := Polynomial.X_pow_dvd_iff.mp hd s (by omega)
  exact hc (by simpa [Polynomial.coeff_C_mul] using he)

lemma pow_in_degree {R : Type*} [CommRing R]
    (G : ℕ → AddSubgroup R) [GradedRing G] {x : R}
    (hx : x ∈ G 2) (n : ℕ) : x ^ n ∈ G (2 * n) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.mul_zero]
    exact (inferInstance : SetLike.GradedMonoid G).one_mem
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact SetLike.mul_mem_graded ih hx

theorem criterion {B E : Type*} [CommRing B] [CommRing E]
    (G : ℕ → AddSubgroup B) [GradedRing G] (H : ℕ → AddSubgroup E) [GradedRing H]
    (h s : ℕ) (f : B →+* E) (χ : E) (i : E →+* CPnCohomology h)
    (hs : s ≤ h) (hl : IsLerayHirsch h B G E H f χ i) :
    (∀ ϑ : E, ϑ ∈ H (2 * s) → i ϑ = muClass h ^ s → ϑ = χ ^ s) ↔
      ∀ j ∈ Finset.Icc 1 s, Subsingleton (G (2 * j)) := by
  classical
  obtain ⟨hzero, hf, hχ, hex, hi, hkill⟩ := hl
  have hp := pow_in_degree H hχ
  constructor
  · intro hu j hj
    have hj' := Finset.mem_Icc.mp hj
    let k : Fin (h + 1) := ⟨s - j, by omega⟩
    have hk : 2 * j + 2 * (k : ℕ) = 2 * s := by dsimp [k]; omega
    have hz (a : G (2 * j)) : (a : B) = 0 := by
      have ha : f (a : B) * χ ^ (k : ℕ) ∈ H (2 * s) := by
        rw [← hk]
        exact SetLike.mul_mem_graded (hf _ _ a.property) (hp k)
      have hb := hu (χ ^ s + f (a : B) * χ ^ (k : ℕ))
        ((H _).add_mem (hp s) ha) (by simp [hi, hkill _ _ (by omega) a.property])
      have hc : f (a : B) * χ ^ (k : ℕ) = 0 := by
        exact add_left_cancel (show χ ^ s + _ = χ ^ s + 0 by simpa using hb)
      obtain ⟨u, _, hunique⟩ := hex 0
      have hsingle : (fun l : Fin (h + 1) => if k = l then (a : B) else 0) = u := by
        apply hunique
        symm
        rw [Finset.sum_eq_single k]
        · simpa using hc
        · intro l _ hl
          simp [Ne.symm hl]
        · simp
      have hnil : (fun _ : Fin (h + 1) => (0 : B)) = u := hunique _ (by simp)
      simpa using congrFun (hsingle.trans hnil.symm) k
    exact ⟨fun a b => Subtype.ext ((hz a).trans (hz b).symm)⟩
  · intro hvan ϑ hϑ hr
    obtain ⟨a, ha, _⟩ := hex ϑ
    have hproj : ϑ = ∑ l : Fin (h + 1),
        if 2 * (l : ℕ) ≤ 2 * s then f (projection G (2 * s - 2 * (l : ℕ)) (a l)) *
          χ ^ (l : ℕ) else 0 := by
      calc
        ϑ = projection H (2 * s) ϑ := by simp [projection_of_mem H hϑ]
        _ = (∑ l : Fin (h + 1), projection H (2 * s) (f (a l) * χ ^ (l : ℕ))) := by
          rw [ha, map_sum]
        _ = _ := Finset.sum_congr rfl fun l _ => projection_shift G H f hf (hp l) _ _
    let k : Fin (h + 1) := ⟨s, by omega⟩
    have heq : ϑ = f (projection G 0 (a k)) * χ ^ s := by
      rw [hproj, Finset.sum_eq_single k]
      · simp [k]
      · intro l _ hl
        by_cases hle : 2 * (l : ℕ) ≤ 2 * s
        · have hlt : (l : ℕ) < s := by
            have hn : (l : ℕ) ≠ s := fun e => hl (Fin.ext e)
            omega
          have hd : 2 * s - 2 * (l : ℕ) = 2 * (s - (l : ℕ)) := by omega
          haveI := hvan (s - (l : ℕ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hpz : projection G (2 * s - 2 * (l : ℕ)) (a l) = 0 := by
            rw [hd]
            exact congrArg Subtype.val
              (Subsingleton.elim (DirectSum.decompose G (a l) _) 0)
          simp [hle, hpz]
        · simp [hle]
      · simp
    obtain ⟨c, hc⟩ := hzero _ (DirectSum.decompose G (a k) 0).property
    change projection G 0 (a k) = _ at hc
    rw [hc, map_intCast] at heq
    have hz : ((c - 1 : ℤ) : CPnCohomology h) * muClass h ^ s = 0 := by
      rw [heq, map_mul, map_intCast, map_pow, hi] at hr
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, hr, sub_self]
    have hc1 : c = 1 := by
      by_contra hn
      exact int_mul_mu_nonzero hs _ (sub_ne_zero.mpr hn) hz
    simpa [hc1] using heq

end OMA.Mo302020

open scoped BigOperators DirectSum
open Module

namespace OMA.Mo302020

noncomputable section

variable {A : Type*} [CommRing A] {J : Type*} [Fintype J] [DecidableEq J]

def degree (b : Basis J ℤ A) (w : J → ℕ) (d : ℕ) : AddSubgroup A where
  carrier := {x | ∀ j, w j ≠ d → b.repr x j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy j hj
    simp [hx j hj, hy j hj]
  neg_mem' := by
    intro x hx j hj
    simp [hx j hj]

lemma basis_mem (b : Basis J ℤ A) (w : J → ℕ) (j : J) :
    b j ∈ degree b w (w j) := by
  intro i hi
  have hij : j ≠ i := by rintro rfl; exact hi rfl
  simp [Basis.repr_self, Finsupp.single_apply, hij, Ne.symm hij]

lemma coord_sum (b : Basis J ℤ A) (a : J → ℤ) (j : J) :
    b.repr (∑ i, a i • b i) j = a j := by
  simp only [map_sum, Finsupp.finset_sum_apply, map_zsmul, Finsupp.smul_apply,
    Basis.repr_self]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Finsupp.single_apply, hi, Ne.symm hi]
  · simp

lemma basis_expansion (b : Basis J ℤ A) (x : A) : (∑ i, b.repr x i • b i) = x := by
  exact b.sum_repr x

def piece (b : Basis J ℤ A) (w : J → ℕ) (d : ℕ) (x : A) : degree b w d :=
  ⟨∑ i, (if w i = d then b.repr x i else 0) • b i, by
    intro j hj
    rw [coord_sum, if_neg hj]⟩

lemma repr_piece (b : Basis J ℤ A) (w : J → ℕ) (d : ℕ) (x : A) (j : J) :
    b.repr (piece b w d x : A) j = if w j = d then b.repr x j else 0 :=
  coord_sum b _ j

def split (b : Basis J ℤ A) (w : J → ℕ) (x : A) :
    ⨁ d : ℕ, degree b w d :=
  ∑ d ∈ Finset.univ.image w, DirectSum.of (fun d => degree b w d) d (piece b w d x)

lemma split_zero (b : Basis J ℤ A) (w : J → ℕ) : split b w 0 = 0 := by
  unfold split
  apply Finset.sum_eq_zero
  intro d _
  have hz : piece b w d 0 = 0 := by
    apply Subtype.ext
    apply b.repr.injective
    ext j
    simp [repr_piece]
  rw [hz, map_zero]

lemma split_add (b : Basis J ℤ A) (w : J → ℕ) (x y : A) :
    split b w (x + y) = split b w x + split b w y := by
  simp only [split, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [← map_add]
  congr 1
  apply Subtype.ext
  apply b.repr.injective
  ext j
  change b.repr (piece b w d (x + y) : A) j =
    b.repr ((piece b w d x : A) + (piece b w d y : A)) j
  simp only [map_add, Finsupp.add_apply, repr_piece]
  split <;> simp_all

lemma join_split (b : Basis J ℤ A) (w : J → ℕ) (x : A) :
    DirectSum.coeAddMonoidHom (degree b w) (split b w x) = x := by
  apply b.repr.injective
  ext j
  simp only [split, map_sum, DirectSum.coeAddMonoidHom_of, Finsupp.finset_sum_apply,
    repr_piece]
  rw [Finset.sum_eq_single_of_mem (w j) (Finset.mem_image_of_mem _ (Finset.mem_univ _))]
  · simp
  · intro d _ hd
    exact if_neg hd.symm

lemma split_join (b : Basis J ℤ A) (w : J → ℕ) (x : ⨁ d : ℕ, degree b w d) :
    split b w (DirectSum.coeAddMonoidHom (degree b w) x) = x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, split_zero]
  | add x y hx hy => rw [map_add, split_add, hx, hy]
  | of d x =>
    rw [DirectSum.coeAddMonoidHom_of]
    have hp (e : ℕ) (he : e ≠ d) : piece b w e (x : A) = 0 := by
      apply Subtype.ext
      apply b.repr.injective
      ext j
      rw [repr_piece]
      split
      · rename_i hj
        simpa using x.property j (hj.trans_ne he)
      · simp
    by_cases hd : d ∈ Finset.univ.image w
    · unfold split
      rw [Finset.sum_eq_single_of_mem d hd]
      · congr 1
        apply Subtype.ext
        apply b.repr.injective
        ext j
        rw [repr_piece]
        split
        · rfl
        · rename_i hj
          exact (x.property j hj).symm
      · intro e _ he
        rw [hp e he, map_zero]
    · have hz : x = 0 := by
        apply Subtype.ext
        apply b.repr.injective
        ext j
        have hj : w j ≠ d := fun h => hd (h ▸ Finset.mem_image_of_mem w (Finset.mem_univ j))
        simpa using x.property j hj
      rw [hz, map_zero]
      exact split_zero b w

def gradedBasis (b : Basis J ℤ A) (w : J → ℕ)
    (h1 : (1 : A) ∈ degree b w 0)
    (hm : ∀ i j, b i * b j ∈ degree b w (w i + w j)) :
    GradedRing (degree b w) where
  one_mem := h1
  mul_mem d e x y hx hy := by
    rw [← basis_expansion b x, ← basis_expansion b y, Finset.sum_mul]
    apply AddSubgroup.sum_mem
    intro i _
    rw [Finset.mul_sum]
    apply AddSubgroup.sum_mem
    intro j _
    by_cases hi : w i = d
    · by_cases hj : w j = e
      · have heq : (b.repr x i • b i) * (b.repr y j • b j) =
            b.repr x i • (b.repr y j • (b i * b j)) := by
          simp only [zsmul_eq_mul]
          ring
        rw [heq, ← hi, ← hj]
        exact (degree b w _).zsmul_mem ((degree b w _).zsmul_mem (hm i j) _) _
      · rw [hy j hj, zero_smul, mul_zero]
        exact (degree b w _).zero_mem
    · rw [hx i hi, zero_smul, zero_mul]
      exact (degree b w _).zero_mem
  decompose' := split b w
  left_inv := join_split b w
  right_inv := split_join b w

end

end OMA.Mo302020

open OMA.S_mo_302020
open Polynomial (X monic_X_pow)
open Module TrivSqZeroExt

namespace OMA.Mo302020

noncomputable section

def dualEquiv (A : Type*) [CommRing A] : DualNumber A ≃ₗ[ℤ] A × A where
  toFun x := (x.fst, x.snd)
  invFun x := ⟨x.1, x.2⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun x => by cases x; rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def dualBasis {A J : Type*} [CommRing A] (b : Basis J ℤ A) :
    Basis (J ⊕ J) ℤ (DualNumber A) :=
  (b.prod b).map (dualEquiv A).symm

lemma dualBasis_left {A J : Type*} [CommRing A] (b : Basis J ℤ A) (j : J) :
    dualBasis b (Sum.inl j) = inl (b j) := by
  apply TrivSqZeroExt.ext
  · exact Basis.prod_apply_inl_fst _ _ _
  · exact Basis.prod_apply_inl_snd _ _ _

lemma dualBasis_right {A J : Type*} [CommRing A] (b : Basis J ℤ A) (j : J) :
    dualBasis b (Sum.inr j) = inr (b j) := by
  apply TrivSqZeroExt.ext
  · exact Basis.prod_apply_inr_fst _ _ _
  · exact Basis.prod_apply_inr_snd _ _ _

def dualWeight {J : Type*} (w : J → ℕ) : J ⊕ J → ℕ :=
  Sum.elim w (fun j => w j + 2)

def dualGrading {A J : Type*} [CommRing A] [Fintype J] [DecidableEq J]
    (b : Basis J ℤ A) (w : J → ℕ) (j₀ : J) (hb₀ : b j₀ = 1) (hw₀ : w j₀ = 0)
    (hm : ∀ i j, b i * b j = 0 ∨ ∃ k, b k = b i * b j ∧ w k = w i + w j) :
    GradedRing (degree (dualBasis b) (dualWeight w)) := by
  refine gradedBasis _ _ ?_ ?_
  · simpa [dualBasis_left, hb₀, dualWeight, hw₀] using
      basis_mem (dualBasis b) (dualWeight w) (Sum.inl j₀)
  · have hinl (x y : A) : (inl x : DualNumber A) * inl y = inl (x * y) :=
      ((inlHom A A).map_mul x y).symm
    have hleft (x y : A) : (inl x : DualNumber A) * inr y = inr (x * y) := by
      apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, mul_comm]
    rintro (i | i) (j | j)
    · rw [dualBasis_left, dualBasis_left, hinl]
      rcases hm i j with h | ⟨k, hk, hw⟩
      · simpa [h] using (degree (dualBasis b) (dualWeight w) _).zero_mem
      · simpa [dualBasis_left, dualWeight, hk, hw] using
          basis_mem (dualBasis b) (dualWeight w) (Sum.inl k)
    · rw [dualBasis_left, dualBasis_right, hleft]
      rcases hm i j with h | ⟨k, hk, hw⟩
      · simpa [h] using (degree (dualBasis b) (dualWeight w) _).zero_mem
      · simpa [dualBasis_right, dualWeight, hk, hw, Nat.add_assoc] using
          basis_mem (dualBasis b) (dualWeight w) (Sum.inr k)
    · rw [mul_comm, add_comm, dualBasis_right, dualBasis_left, hleft]
      rcases hm j i with h | ⟨k, hk, hw⟩
      · simpa [h] using (degree (dualBasis b) (dualWeight w) _).zero_mem
      · simpa [dualBasis_right, dualWeight, hk, hw, Nat.add_assoc] using
          basis_mem (dualBasis b) (dualWeight w) (Sum.inr k)
    · rw [dualBasis_right, dualBasis_right, TrivSqZeroExt.inr_mul_inr]
      exact (degree (dualBasis b) (dualWeight w) _).zero_mem

lemma fibreMonic (h : ℕ) : (X ^ (h + 1) : Polynomial ℤ).Monic := monic_X_pow _

def fibrePowerBasis (h : ℕ) : PowerBasis ℤ (CPnCohomology h) :=
  AdjoinRoot.powerBasis' (fibreMonic h)

lemma fibreDim (h : ℕ) : (fibrePowerBasis h).dim = h + 1 := by
  change (X ^ (h + 1) : Polynomial ℤ).natDegree = h + 1
  simp

def fibreBasis (h : ℕ) : Basis (Fin (h + 1)) ℤ (CPnCohomology h) :=
  (fibrePowerBasis h).basis.reindex (finCongr (fibreDim h))

lemma fibreBasis_apply (h : ℕ) (j : Fin (h + 1)) :
    fibreBasis h j = muClass h ^ (j : ℕ) := by
  rw [fibreBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

lemma fibre_root_nilpotent (h : ℕ) : muClass h ^ (h + 1) = 0 := by
  unfold muClass
  rw [← map_pow]
  exact AdjoinRoot.mk_self

def baseBasis : Basis (Unit ⊕ Unit) ℤ (DualNumber ℤ) :=
  dualBasis (Basis.singleton Unit ℤ)

def baseWeight : Unit ⊕ Unit → ℕ := dualWeight (fun _ : Unit => 0)

def baseGrading : GradedRing (degree baseBasis baseWeight) :=
  dualGrading _ _ () (by simp) rfl (by
    intro i j
    right
    exact ⟨(), by simp, rfl⟩)

def totalBasis (h : ℕ) : Basis (Fin (h + 1) ⊕ Fin (h + 1)) ℤ
    (DualNumber (CPnCohomology h)) :=
  dualBasis (fibreBasis h)

def totalWeight (h : ℕ) : Fin (h + 1) ⊕ Fin (h + 1) → ℕ :=
  dualWeight (fun j : Fin (h + 1) => 2 * (j : ℕ))

def totalGrading (h : ℕ) : GradedRing (degree (A := DualNumber (CPnCohomology h)) (totalBasis h) (totalWeight h)) := by
  refine dualGrading (fibreBasis h) (fun j : Fin (h + 1) => 2 * (j : ℕ))
    0 (by simp [fibreBasis_apply]) (by simp) ?_
  intro i j
  simp only [fibreBasis_apply, ← pow_add]
  by_cases hij : (i : ℕ) + (j : ℕ) < h + 1
  · exact Or.inr ⟨⟨_, hij⟩, rfl, by dsimp; omega⟩
  · exact Or.inl (pow_eq_zero_of_le (by omega) (fibre_root_nilpotent h))

def baseToTotal (h : ℕ) : DualNumber ℤ →+* DualNumber (CPnCohomology h) where
  toFun x := ⟨(x.fst : CPnCohomology h), (x.snd : CPnCohomology h)⟩
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · change ((x.fst + y.fst : ℤ) : CPnCohomology h) = (x.fst : CPnCohomology h) + y.fst
      rw [Int.cast_add]
    · change ((x.snd + y.snd : ℤ) : CPnCohomology h) = (x.snd : CPnCohomology h) + y.snd
      rw [Int.cast_add]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · change ((x.fst * y.fst : ℤ) : CPnCohomology h) =
        (x.fst : CPnCohomology h) * y.fst
      rw [Int.cast_mul]
    · change ((x.fst * y.snd + x.snd * y.fst : ℤ) : CPnCohomology h) =
        (x.fst : CPnCohomology h) * y.snd + (x.snd : CPnCohomology h) * y.fst
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul]

def restrictFibre (h : ℕ) : DualNumber (CPnCohomology h) →+* CPnCohomology h :=
  (TrivSqZeroExt.fstHom (CPnCohomology h) (CPnCohomology h) (CPnCohomology h)).toRingHom

def liftMu (h : ℕ) : DualNumber (CPnCohomology h) := inl (muClass h)

lemma baseBasis_left : baseBasis (.inl ()) = inl (1 : ℤ) := by
  simp [baseBasis, dualBasis_left]

lemma baseBasis_right : baseBasis (.inr ()) = inr (1 : ℤ) := by
  simp [baseBasis, dualBasis_right]

lemma base_expansion (x : DualNumber ℤ) :
    x = (baseBasis.repr x (.inl ())) • inl (1 : ℤ) +
      (baseBasis.repr x (.inr ())) • inr (1 : ℤ) := by
  simpa [Fintype.sum_sum_type, baseBasis_left, baseBasis_right] using
    (basis_expansion baseBasis x).symm

lemma base_degree_zero (d : ℕ) (x : DualNumber ℤ)
    (hx : x ∈ degree baseBasis baseWeight d) (hd : d ≠ 0) :
    baseBasis.repr x (.inl ()) = 0 :=
  hx _ (by simpa [baseWeight, dualWeight] using hd.symm)

lemma base_degree_two (d : ℕ) (x : DualNumber ℤ)
    (hx : x ∈ degree baseBasis baseWeight d) (hd : d ≠ 2) :
    baseBasis.repr x (.inr ()) = 0 :=
  hx _ (by simpa [baseWeight, dualWeight] using hd.symm)

lemma total_one (h : ℕ) : totalBasis h (.inl 0) = 1 := by
  simp [totalBasis, dualBasis_left, fibreBasis_apply]

lemma total_eps (h : ℕ) : totalBasis h (.inr 0) = inr 1 := by
  simp [totalBasis, dualBasis_right, fibreBasis_apply]

lemma baseToTotal_expansion (h : ℕ) (x : DualNumber ℤ) :
    baseToTotal h x =
      baseBasis.repr x (.inl ()) • (1 : DualNumber (CPnCohomology h)) +
      baseBasis.repr x (.inr ()) • (inr 1 : DualNumber (CPnCohomology h)) := by
  have hmap1 : baseToTotal h (inl 1) = 1 := by
    apply TrivSqZeroExt.ext <;> simp [baseToTotal]
  have hmap2 : baseToTotal h (inr 1) = inr 1 := by
    apply TrivSqZeroExt.ext
    · change ((0 : ℤ) : CPnCohomology h) = 0
      exact Int.cast_zero
    · change ((1 : ℤ) : CPnCohomology h) = 1
      exact Int.cast_one
  let f : DualNumber ℤ →+ DualNumber (CPnCohomology h) := (baseToTotal h).toAddMonoidHom
  have hxmap := congrArg f (base_expansion x)
  rw [f.map_add, map_zsmul f, map_zsmul f] at hxmap
  change baseToTotal h x =
    baseBasis.repr x (.inl ()) • baseToTotal h (inl 1) +
    baseBasis.repr x (.inr ()) • baseToTotal h (inr 1) at hxmap
  rwa [hmap1, hmap2] at hxmap

lemma baseToTotal_graded (h d : ℕ) (x : DualNumber ℤ)
    (hx : x ∈ degree baseBasis baseWeight d) :
    baseToTotal h x ∈ degree (A := DualNumber (CPnCohomology h)) (totalBasis h) (totalWeight h) d := by
  let D := degree (A := DualNumber (CPnCohomology h)) (totalBasis h) (totalWeight h)
  change baseToTotal h x ∈ D d
  have h1 : (1 : DualNumber (CPnCohomology h)) ∈ D 0 := by
    simpa [D, total_one, totalWeight, dualWeight] using
      basis_mem (A := DualNumber (CPnCohomology h)) (totalBasis h) (totalWeight h) (.inl 0)
  have h2 : (inr 1 : DualNumber (CPnCohomology h)) ∈ D 2 := by
    simpa [D, total_eps, totalWeight, dualWeight] using
      basis_mem (A := DualNumber (CPnCohomology h)) (totalBasis h) (totalWeight h) (.inr 0)
  rw [baseToTotal_expansion h x]
  apply (D d).add_mem
  · by_cases hd : d = 0
    · subst d
      exact (D 0).zsmul_mem h1 _
    · rw [base_degree_zero d x hx hd, zero_smul]
      exact (D d).zero_mem
  · by_cases hd : d = 2
    · subst d
      exact (D 2).zsmul_mem h2 _
    · rw [base_degree_two d x hx hd, zero_smul]
      exact (D d).zero_mem

def dualSnd (A : Type*) [CommRing A] : DualNumber A →+ A where
  toFun x := x.snd
  map_zero' := rfl
  map_add' _ _ := rfl

lemma model_term (h : ℕ) (k : Fin (h + 1)) (a : DualNumber ℤ) :
    (baseToTotal h a * liftMu h ^ (k : ℕ)).fst = a.fst • fibreBasis h k ∧
    (baseToTotal h a * liftMu h ^ (k : ℕ)).snd = a.snd • fibreBasis h k := by
  have hpow : liftMu h ^ (k : ℕ) = inl (muClass h ^ (k : ℕ)) :=
    ((inlHom (CPnCohomology h) (CPnCohomology h)).map_pow _ _).symm
  rw [hpow, fibreBasis_apply]
  change ((a.fst : CPnCohomology h) * muClass h ^ (k : ℕ) = _) ∧
    ((a.fst : CPnCohomology h) * 0 + (a.snd : CPnCohomology h) * muClass h ^ (k : ℕ) = _)
  simp [zsmul_eq_mul]

lemma sum_model_fst (h : ℕ) (a : Fin (h + 1) → DualNumber ℤ) :
    (∑ k, baseToTotal h (a k) * liftMu h ^ (k : ℕ)).fst =
      ∑ k, (a k).fst • fibreBasis h k := by
  change restrictFibre h (∑ k, baseToTotal h (a k) * liftMu h ^ (k : ℕ)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact (model_term h k (a k)).1

lemma sum_model_snd (h : ℕ) (a : Fin (h + 1) → DualNumber ℤ) :
    (∑ k, baseToTotal h (a k) * liftMu h ^ (k : ℕ)).snd =
      ∑ k, (a k).snd • fibreBasis h k := by
  change dualSnd _ (∑ k, baseToTotal h (a k) * liftMu h ^ (k : ℕ)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact (model_term h k (a k)).2

lemma modelLH (h : ℕ) (hh : 1 ≤ h) :
    IsLerayHirsch h (DualNumber ℤ) (degree baseBasis baseWeight)
      (DualNumber (CPnCohomology h)) (degree (A := DualNumber (CPnCohomology h)) (totalBasis h) (totalWeight h))
      (baseToTotal h) (liftMu h) (restrictFibre h) := by
  refine ⟨?_, baseToTotal_graded h, ?_, ?_, rfl, ?_⟩
  · intro x hx
    refine ⟨baseBasis.repr x (.inl ()), ?_⟩
    nth_rw 1 [base_expansion x]
    rw [base_degree_two 0 x hx (by decide), zero_smul, add_zero]
    change (baseBasis.repr x (.inl ())) • (1 : DualNumber ℤ) = _
    simp [zsmul_eq_mul]
  · let j : Fin (h + 1) := ⟨1, by omega⟩
    simpa [totalBasis, totalWeight, dualWeight, dualBasis_left, fibreBasis_apply, j, liftMu] using
      basis_mem (A := DualNumber (CPnCohomology h)) (totalBasis h) (totalWeight h) (.inl j)
  · intro x
    let a : Fin (h + 1) → DualNumber ℤ := fun k =>
      ⟨(fibreBasis h).repr x.fst k, (fibreBasis h).repr x.snd k⟩
    refine ⟨a, TrivSqZeroExt.ext ?_ ?_, ?_⟩
    · rw [sum_model_fst]
      exact (basis_expansion (fibreBasis h) x.fst).symm
    · rw [sum_model_snd]
      exact (basis_expansion (fibreBasis h) x.snd).symm
    · intro b hb
      have hF := congrArg TrivSqZeroExt.fst hb
      have hS := congrArg TrivSqZeroExt.snd hb
      rw [sum_model_fst] at hF
      rw [sum_model_snd] at hS
      funext k
      apply TrivSqZeroExt.ext
      · have hFk := congrArg (fun p => (fibreBasis h).repr p k) hF
        rw [coord_sum] at hFk
        exact hFk.symm
      · have hSk := congrArg (fun p => (fibreBasis h).repr p k) hS
        rw [coord_sum] at hSk
        exact hSk.symm
  · intro d x hd hx
    have hF := congrArg TrivSqZeroExt.fst (base_expansion x)
    change x.fst = baseBasis.repr x (.inl ()) * 1 + baseBasis.repr x (.inr ()) * 0 at hF
    simp [base_degree_zero d x hx (by omega)] at hF
    change (x.fst : CPnCohomology h) = 0
    simp [hF]

end
end OMA.Mo302020
open OMA.Mo302020 OMA.S_mo_302020

theorem OMA.solution : type_of% @OMA.S_mo_302020.main := by
  constructor
  · intro B E _ _ G _ H _ h s f χ i _ hs hl
    exact OMA.Mo302020.criterion G H h s f χ i hs hl
  · intro h s hs hsh
    let H := degree (A := DualNumber (CPnCohomology h)) (totalBasis h) (totalWeight h)
    letI : GradedRing H := totalGrading h
    let e : DualNumber (CPnCohomology h) := TrivSqZeroExt.inr 1
    have he : e ∈ H 2 := by
      simpa [e, H, total_eps, totalWeight, dualWeight] using
        basis_mem (A := DualNumber (CPnCohomology h)) (totalBasis h) (totalWeight h) (.inr 0)
    have hl := modelLH h (by omega)
    have hχ := pow_in_degree H hl.2.2.1
    refine ⟨DualNumber ℤ, inferInstance, degree baseBasis baseWeight, baseGrading,
      DualNumber (CPnCohomology h), inferInstance, H, inferInstance,
      baseToTotal h, liftMu h, restrictFibre h, liftMu h ^ s + e * liftMu h ^ (s - 1),
      hl, (H _).add_mem (hχ s) ?_, ?_, ?_⟩
    · have hm := SetLike.mul_mem_graded he (hχ (s - 1))
      have hd : 2 + 2 * (s - 1) = 2 * s := by omega
      rwa [hd] at hm
    · have hzero : restrictFibre h e = 0 := rfl
      simp [hzero, hl.2.2.2.2.1]
    · intro heq
      have hz : e * liftMu h ^ (s - 1) = 0 := by
        exact add_left_cancel (show liftMu h ^ s + _ = liftMu h ^ s + 0 by simpa using heq)
      have hpow : liftMu h ^ (s - 1) = TrivSqZeroExt.inl (muClass h ^ (s - 1)) :=
        ((TrivSqZeroExt.inlHom (CPnCohomology h) (CPnCohomology h)).map_pow _ _).symm
      have hf := congrArg TrivSqZeroExt.snd hz
      rw [hpow] at hf
      have hf' : muClass h ^ (s - 1) = 0 := by
        change (0 : CPnCohomology h) * 0 + 1 * muClass h ^ (s - 1) = 0 at hf
        simpa using hf
      exact int_mul_mu_nonzero (by omega : s - 1 ≤ h) 1 (by norm_num) (by simp [hf'])
