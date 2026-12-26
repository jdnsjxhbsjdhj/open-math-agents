import OMAStatements.S_mo_410561
import Mathlib

open OMA.S_mo_410561

namespace OMA410561

lemma strict_pow_zero {n : ℕ} {R : Type u} [CommRing R] (σ : Equiv.Perm (Fin n))
    (N : Matrix (Fin n) (Fin n) R) (hN : ∀ i j : Fin n, σ j ≤ σ i → N i j = 0) :
    ∀ (m : ℕ) (i j : Fin n), (σ j).1 < (σ i).1 + m → (N ^ m) i j = 0 := by
  intro m
  induction m with
  | zero =>
    intro i j hij
    rw [pow_zero]
    exact Matrix.one_apply_ne (fun h => by subst h; omega)
  | succ m ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : (σ k).1 < (σ i).1 + m
    · rw [ih i k h1, zero_mul]
    · have h2 : σ j ≤ σ k := by
        show (σ j).1 ≤ (σ k).1; omega
      rw [hN k j h2, mul_zero]

lemma strict_pow_ge {n : ℕ} {R : Type u} [CommRing R] (σ : Equiv.Perm (Fin n))
    (N : Matrix (Fin n) (Fin n) R) (hN : ∀ i j : Fin n, σ j ≤ σ i → N i j = 0) :
    ∀ (m : ℕ) (i j : Fin n), σ j ≤ σ i → (N ^ m) i j = 0 ∨ (m = 0 ∧ i = j) := by
  intro m
  induction m with
  | zero =>
    intro i j hji
    by_cases heq : i = j
    · exact Or.inr ⟨rfl, heq⟩
    · left; rw [pow_zero, Matrix.one_apply_ne heq]
  | succ m ih =>
    intro i j hji
    left
    have hlt : (σ j).1 < (σ i).1 + (m + 1) := by
      have : (σ j).1 ≤ (σ i).1 := hji; omega
    exact strict_pow_zero σ N hN (m + 1) i j hlt

lemma part1 (R : Type u) [CommRing R] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsVolodin σ (1 : Matrix (Fin n) (Fin n) R) ∧
    (∀ A B : Matrix (Fin n) (Fin n) R, IsVolodin σ A → IsVolodin σ B → IsVolodin σ (A * B)) ∧
    (∀ A : Matrix (Fin n) (Fin n) R, IsVolodin σ A →
      (A - 1) ^ n = 0 ∧
      IsVolodin σ (∑ k ∈ Finset.range n, (-(A - 1)) ^ k) ∧
      A * (∑ k ∈ Finset.range n, (-(A - 1)) ^ k) = 1 ∧
      (∑ k ∈ Finset.range n, (-(A - 1)) ^ k) * A = 1 ∧
      A.det = 1) := by
  have hone : IsVolodin σ (1 : Matrix (Fin n) (Fin n) R) :=
    ⟨fun i => Matrix.one_apply_eq i,
     fun i j hlt => Matrix.one_apply_ne (fun heq => by subst heq; exact lt_irrefl _ hlt)⟩
  have hmul : ∀ A B : Matrix (Fin n) (Fin n) R, IsVolodin σ A → IsVolodin σ B →
      IsVolodin σ (A * B) := fun A B ⟨hAd, hAu⟩ ⟨hBd, hBu⟩ =>
    ⟨fun i => by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hAd i, hBd i, mul_one]
      · intro k _ hki
        rcases lt_or_gt_of_ne (fun h => hki (σ.injective h)) with hlt | hgt
        · rw [hAu i k hlt, zero_mul]
        · rw [hBu k i hgt, mul_zero]
      · simp,
     fun i j hlt => by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : σ k < σ i
      · rw [hAu i k h1, zero_mul]
      · rw [hBu k j (lt_of_lt_of_le hlt (le_of_not_gt h1)), mul_zero]⟩
  refine ⟨hone, hmul, fun A hA => ?_⟩
  let N := A - 1
  have hN : ∀ i j : Fin n, σ j ≤ σ i → N i j = 0 := fun i j hle => by
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hij : j = i := σ.injective heq
      subst hij; simp [N, hA.1 j]
    · have hij : i ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
      simp [N, hA.2 i j hlt, Matrix.one_apply_ne hij]
  have hNnil : N ^ n = 0 := by
    ext i j
    refine strict_pow_zero σ N hN n i j ?_
    have := (σ j).2; omega
  have hnegN : ∀ i j : Fin n, σ j ≤ σ i → (-N) i j = 0 := fun i j hle => by
    simp [hN i j hle]
  let S := ∑ k ∈ Finset.range n, (-N) ^ k
  have hnegN_nil : (-N) ^ n = 0 := by
    ext i j; exact strict_pow_zero σ (-N) hnegN n i j (by have := (σ j).2; omega)
  have hSvol : IsVolodin σ S := by
    cases n with
    | zero =>
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m =>
      constructor
      · intro i
        change (∑ k ∈ Finset.range (m + 1), (-N) ^ k) i i = 1
        rw [Matrix.sum_apply, Finset.sum_eq_single 0]
        · simp [pow_zero]
        · intro k _ hk
          rcases strict_pow_ge σ (-N) hnegN k i i le_rfl with hz | ⟨h0, _⟩
          · exact hz
          · exact absurd h0 hk
        · simp
      · intro i j hlt
        change (∑ k ∈ Finset.range (m + 1), (-N) ^ k) i j = 0
        rw [Matrix.sum_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        rcases strict_pow_ge σ (-N) hnegN k i j (le_of_lt hlt) with hz | ⟨_, heq⟩
        · exact hz
        · subst heq; exact absurd hlt (lt_irrefl _)
  have hA_eq : A = 1 - (-N) := by dsimp only [N]; abel
  have hAS : A * S = 1 := by
    have hcomm : (1 - (-N)) * S = S * (1 - (-N)) := by
      dsimp only [S]
      rw [sub_mul, mul_sub, one_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_succ', ← pow_succ]
    rw [hA_eq, hcomm]
    dsimp only [S]
    have hg : ∀ m : ℕ, (∑ k ∈ Finset.range m, (-N) ^ k) * (1 - (-N)) = 1 - (-N) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, add_mul, ihm, mul_sub, mul_one, ← pow_succ]
        abel
    rw [hg n, hnegN_nil, sub_zero]
  have hSA : S * A = 1 := by
    rw [hA_eq]
    have hg : ∀ m : ℕ, (∑ k ∈ Finset.range m, (-N) ^ k) * (1 - (-N)) = 1 - (-N) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ t iht =>
        rw [Finset.sum_range_succ, add_mul, iht, mul_sub, mul_one, ← pow_succ]
        abel
    rw [hg n, hnegN_nil, sub_zero]
  have hdet : A.det = 1 := by
    let P : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => if σ i = j then 1 else 0
    have hconj : (P.transpose * A * P) = Matrix.of fun i j => A (σ.symm i) (σ.symm j) := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm j)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm i)]
        · simp [P]
        · intro k _ hk
          have hne : σ k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
          simp [P, hne]
        · simp
      · intro k _ hk
        have hne : σ k ≠ j := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
        simp [P, hne]
      · simp
    have htri : (P.transpose * A * P).BlockTriangular id := by
      intro i j hij
      rw [hconj]; change A (σ.symm i) (σ.symm j) = 0
      apply hA.2
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hij
    have hdetP : P.det * P.transpose.det = 1 := by
      rw [← Matrix.det_mul]
      have hPPt : P * P.transpose = 1 := by
        ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
        · by_cases hij : i = j
          · subst hij; simp [P]
          · simp [P, Matrix.one_apply_ne hij, show σ j ≠ σ i from fun h => hij (σ.injective h.symm)]
        · intro k _ hk; simp [P, hk.symm]
        · simp
      rw [hPPt, Matrix.det_one]
    have hdet_conj : (P.transpose * A * P).det = A.det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, mul_comm P.transpose.det, hdetP, one_mul]
    rw [← hdet_conj, Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [hconj]; exact hA.1 (σ.symm i)
  exact ⟨hNnil, hSvol, hAS, hSA, hdet⟩

lemma single_mul_single_eq {n : ℕ} {R : Type u} [Ring R] (i j k l : Fin n) (a b : R) :
    Matrix.single i j a * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else 0 := by
  ext r c
  rw [Matrix.mul_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl, Finset.sum_eq_single j]
    · simp only [Matrix.single_apply]
      by_cases h1 : i = r ∧ l = c
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · simp only [h1, ↓reduceIte]
        by_cases hri : i = r
        · have hlc : l ≠ c := fun hc => h1 ⟨hri, hc⟩
          simp [hri, hlc]
        · simp [hri]
    · intro x _ hx; simp [Matrix.single_apply, hx.symm]
    · simp
  · rw [if_neg hjk]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hxj : x = j
    · subst hxj; simp [Matrix.single_apply, Ne.symm hjk]
    · simp only [Matrix.single_apply,
        if_neg (show ¬ (i = r ∧ j = x) by rintro ⟨_, h⟩; exact hxj h.symm), zero_mul]

lemma part2 (R : Type u) [Ring R] (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    elemMat i j (0 : R) = 1 ∧
    (∀ a b : R, elemMat i j a * elemMat i j b = elemMat i j (a + b)) ∧
    (∀ a : R, elemMat i j a * elemMat i j (-a) = 1) := by
  have h0 : elemMat i j (0 : R) = 1 := by simp [elemMat]
  have hadd : ∀ a b : R, elemMat i j a * elemMat i j b = elemMat i j (a + b) := fun a b => by
    unfold elemMat
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul,
      single_mul_single_eq, if_neg hij.symm, add_zero, add_assoc]
    congr 1
    ext r c; simp only [Matrix.add_apply, Matrix.single_apply]
    by_cases hrc : i = r ∧ j = c <;> simp [hrc, add_comm]
  exact ⟨h0, hadd, fun a => by rw [hadd, add_neg_cancel, h0]⟩

lemma part3 (R : Type u) [Ring R] (n : ℕ) (i j k : Fin n)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    elemMat i j a * elemMat j k b * elemMat i j (-a) * elemMat j k (-b) =
    elemMat i k (a * b) := by
  have h1 : elemMat i j a * elemMat j k b =
      1 + Matrix.single i j a + Matrix.single j k b + Matrix.single i k (a * b) := by
    unfold elemMat
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul,
      single_mul_single_eq, if_pos rfl]
    abel
  have h2 : elemMat i j (-a) * elemMat j k (-b) =
      1 + Matrix.single i j (-a) + Matrix.single j k (-b) + Matrix.single i k (a * b) := by
    unfold elemMat
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul,
      single_mul_single_eq, if_pos rfl, neg_mul_neg]
    abel
  rw [h1, mul_assoc, h2]
  have hneg : ∀ (u v : Fin n) (x : R), Matrix.single u v (-x) = -Matrix.single u v x :=
    fun u v x => by ext r c; simp only [Matrix.single_apply, Matrix.neg_apply]; split_ifs <;> simp
  simp only [hneg, add_mul, mul_add, one_mul, mul_one, neg_mul, mul_neg,
    single_mul_single_eq, if_pos rfl, if_neg hij.symm, if_neg hjk.symm,
    if_neg hik.symm, if_neg hij, if_neg hjk, if_neg hik,
    zero_mul, mul_zero, neg_zero, add_zero, zero_add]
  unfold elemMat
  simp only [ite_true]
  abel

lemma part4 (R : Type u) [Ring R] (n : ℕ) (i j k l : Fin n)
    (hij : i ≠ j) (hkl : k ≠ l) (hil : i ≠ l) (hjk : j ≠ k) (a b : R) :
    elemMat i j a * elemMat k l b = elemMat k l b * elemMat i j a := by
  unfold elemMat
  rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, mul_one,
    single_mul_single_eq, single_mul_single_eq,
    if_neg hjk, if_neg hil.symm, add_zero, add_zero, one_mul]
  abel

lemma part5 (R : Type u) [CommRing R] (n : ℕ) (σ : Equiv.Perm (Fin n)) (i j : Fin n)
    (hij : i ≠ j) (a : R) :
    IsVolodin σ (elemMat i j a) ↔ σ i < σ j ∨ a = 0 := by
  constructor
  · rintro ⟨_, hup⟩
    by_cases hlt : σ i < σ j
    · exact Or.inl hlt
    · right
      have hgt : σ j < σ i := lt_of_le_of_ne (le_of_not_gt hlt) (fun h => hij (σ.injective h.symm))
      have h := hup i j hgt
      simp [elemMat, Matrix.one_apply_ne hij, Matrix.single_apply] at h
      exact h
  · intro h
    constructor
    · intro r; simp [elemMat, Matrix.single_apply]
      intro h1 h2; exact absurd (h1.trans h2.symm) hij
    · intro r c hgt
      rcases h with hlt | rfl
      · have hne : ¬ (i = r ∧ j = c) := by
          rintro ⟨rfl, rfl⟩; exact lt_asymm hlt hgt
        have hrc : r ≠ c := fun heq => by subst heq; exact lt_irrefl _ hgt
        simp [elemMat, Matrix.one_apply_ne hrc, Matrix.single_apply, hne]
      · have hrc : r ≠ c := fun heq => by subst heq; exact lt_irrefl _ hgt
        simp [elemMat, Matrix.one_apply_ne hrc]

lemma part6 (R : Type u) [CommRing R] (n : ℕ) (i j k : Fin n)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∃ σ : Equiv.Perm (Fin n), ∀ a b : R,
      IsVolodin σ (elemMat i j a) ∧
      IsVolodin σ (elemMat j k b) ∧
      IsVolodin σ (elemMat i k (a * b)) := by
  have hlt : ∃ σ : Equiv.Perm (Fin n), σ i < σ j ∧ σ j < σ k := by
    have hn : 3 ≤ n := by
      have : Fintype.card (Fin 3) ≤ Fintype.card (Fin n) :=
        Fintype.card_le_of_injective (![i, j, k] : Fin 3 → Fin n) (by
          intro a b hab
          fin_cases a <;> fin_cases b <;> simp_all [hij, hjk, hik, hij.symm, hjk.symm, hik.symm])
      simpa using this
    let p0 : Fin n := ⟨0, by omega⟩
    let p1 : Fin n := ⟨1, by omega⟩
    let p2 : Fin n := ⟨2, by omega⟩
    let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i p0
    let j' := σ₁ j
    have hj'_ne : j' ≠ p0 := fun h => by
      have h1 : σ₁ i = p0 := Equiv.swap_apply_left i p0
      exact hij (σ₁.injective (h1.trans h.symm))
    let σ₂ : Equiv.Perm (Fin n) := Equiv.swap j' p1
    let σ₁₂ := σ₁.trans σ₂
    have hp01 : p0 ≠ p1 := fun h => by
      have := congrArg Fin.val h; change 0 = 1 at this; omega
    have hp02 : p0 ≠ p2 := fun h => by
      have := congrArg Fin.val h; change 0 = 2 at this; omega
    have hp12 : p1 ≠ p2 := fun h => by
      have := congrArg Fin.val h; change 1 = 2 at this; omega
    have hi12 : σ₁₂ i = p0 := by
      change σ₂ (σ₁ i) = p0
      have h1 : σ₁ i = p0 := Equiv.swap_apply_left i p0
      rw [h1, Equiv.swap_apply_of_ne_of_ne hj'_ne.symm hp01]
    have hj12 : σ₁₂ j = p1 := Equiv.swap_apply_left j' p1
    let k' := σ₁₂ k
    have hk'_ne0 : k' ≠ p0 := fun h => hik (σ₁₂.injective (hi12.trans h.symm))
    have hk'_ne1 : k' ≠ p1 := fun h => hjk (σ₁₂.injective (hj12.trans h.symm))
    let σ₃ : Equiv.Perm (Fin n) := Equiv.swap k' p2
    refine ⟨σ₁₂.trans σ₃, ?_, ?_⟩
    · change σ₃ (σ₁₂ i) < σ₃ (σ₁₂ j)
      rw [hi12, hj12, Equiv.swap_apply_of_ne_of_ne hk'_ne0.symm hp02,
        Equiv.swap_apply_of_ne_of_ne hk'_ne1.symm hp12]
      change (0 : ℕ) < 1; omega
    · change σ₃ (σ₁₂ j) < σ₃ (σ₁₂ k)
      rw [hj12, Equiv.swap_apply_of_ne_of_ne hk'_ne1.symm hp12,
        Equiv.swap_apply_left k' p2]
      change (1 : ℕ) < 2; omega
  obtain ⟨σ, h1, h2⟩ := hlt
  refine ⟨σ, fun a b => ⟨(part5 R n σ i j hij a).mpr (Or.inl h1),
    (part5 R n σ j k hjk b).mpr (Or.inl h2),
    (part5 R n σ i k hik (a * b)).mpr (Or.inl (lt_trans h1 h2))⟩⟩

end OMA410561

theorem OMA.solution : type_of% @OMA.S_mo_410561.main :=
  ⟨OMA410561.part1, OMA410561.part2, OMA410561.part3, OMA410561.part4, OMA410561.part5, OMA410561.part6⟩
