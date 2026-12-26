import OMAReductions.R_arxiv_2608_03281_R1_H1_R2
import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Unified elementary proof of BOTH:
  - `OMA.R_arxiv_2608_03281_R1_H1_R2.H1`: `lr a b c ≤ lr (a ⊓ b) (a ⊔ b) c` (LPP lattice inequality)
  - `OMA.R_arxiv_2608_03281_R1_H1_R2.H2`: `a ≤ b → u = ⌊(a+b)/2⌋ → v = ⌈(a+b)/2⌉ → lr a b c ≤ lr u v c`
via David E. Speyer's 2026 skep + L-log-concavity proof (arXiv:2601.05007):
  1. Ahlswede-Daykin 4-function theorem on integer boxes + midpoint L-log-concavity.
  2. Direct Buch bijection between `IsLittlewoodRichardsonTableau` and Knutson-Tao hives.
  3. Octahedron recurrence bijection between hives and skeps + `SkepCommutative`.
  4. Boundedness of skep halves and deduction of `H1` and `H2`.
-/

namespace OMA.Proof_LPP_Skeps

open OMA.S_arxiv_2608_03281 OMA.R_arxiv_2608_03281_R1_H1_R2 YoungDiagram
open scoped Classical

/-! ### Section 1: Ahlswede-Daykin 4-Function Theorem & Midpoint L-log-concavity -/

private lemma ad_bool (f1 f2 f3 f4 : Bool → ℕ)
    (h : ∀ u v : Bool, f1 u * f2 v ≤ f3 (u && v) * f4 (u || v)) :
    (f1 false + f1 true) * (f2 false + f2 true) ≤
      (f3 false + f3 true) * (f4 false + f4 true) := by
  have h00 : (f1 false : ℤ) * (f2 false : ℤ) ≤ (f3 false : ℤ) * (f4 false : ℤ) := by
    exact_mod_cast h false false
  have h11 : (f1 true : ℤ) * (f2 true : ℤ) ≤ (f3 true : ℤ) * (f4 true : ℤ) := by
    exact_mod_cast h true true
  have h01 : (f1 false : ℤ) * (f2 true : ℤ) ≤ (f3 false : ℤ) * (f4 true : ℤ) := by
    exact_mod_cast h false true
  have h10 : (f1 true : ℤ) * (f2 false : ℤ) ≤ (f3 false : ℤ) * (f4 true : ℤ) := by
    exact_mod_cast h true false
  suffices hcross : (f1 false : ℤ) * (f2 true : ℤ) + (f1 true : ℤ) * (f2 false : ℤ) ≤
      (f3 false : ℤ) * (f4 true : ℤ) + (f3 true : ℤ) * (f4 false : ℤ) by
    have hZ : ((f1 false : ℤ) + (f1 true : ℤ)) * ((f2 false : ℤ) + (f2 true : ℤ)) ≤
        ((f3 false : ℤ) + (f3 true : ℤ)) * ((f4 false : ℤ) + (f4 true : ℤ)) := by linarith
    exact_mod_cast hZ
  by_cases hz : (f3 false : ℤ) * (f4 true : ℤ) = 0
  · have h1 : (f1 false : ℤ) * (f2 true : ℤ) = 0 := by nlinarith
    have h2 : (f1 true : ℤ) * (f2 false : ℤ) = 0 := by nlinarith
    have h3 : (0 : ℤ) ≤ (f3 true : ℤ) * (f4 false : ℤ) := by positivity
    linarith
  · have hpos : (0 : ℤ) < (f3 false : ℤ) * (f4 true : ℤ) := by
      have : (0 : ℤ) ≤ (f3 false : ℤ) * (f4 true : ℤ) := by positivity
      omega
    have hprod1 : (0 : ℤ) ≤
        ((f3 false : ℤ) * (f4 true : ℤ) - (f1 false : ℤ) * (f2 true : ℤ)) *
        ((f3 false : ℤ) * (f4 true : ℤ) - (f1 true : ℤ) * (f2 false : ℤ)) :=
      mul_nonneg (by linarith) (by linarith)
    have hprod2 : ((f1 false : ℤ) * (f2 false : ℤ)) * ((f1 true : ℤ) * (f2 true : ℤ)) ≤
        ((f3 false : ℤ) * (f4 false : ℤ)) * ((f3 true : ℤ) * (f4 true : ℤ)) :=
      mul_le_mul h00 h11 (by positivity) (by positivity)
    have hmul : (f3 false : ℤ) * (f4 true : ℤ) *
        ((f1 false : ℤ) * (f2 true : ℤ) + (f1 true : ℤ) * (f2 false : ℤ)) ≤
        (f3 false : ℤ) * (f4 true : ℤ) *
        ((f3 false : ℤ) * (f4 true : ℤ) + (f3 true : ℤ) * (f4 false : ℤ)) := by nlinarith
    exact le_of_mul_le_mul_left hmul hpos

private lemma ad_boolVec : ∀ (m : ℕ) (f1 f2 f3 f4 : (Fin m → Bool) → ℕ),
    (∀ u v : Fin m → Bool,
      f1 u * f2 v ≤ f3 (fun i => u i && v i) * f4 (fun i => u i || v i)) →
    (∑ u : Fin m → Bool, f1 u) * (∑ v : Fin m → Bool, f2 v) ≤
      (∑ u : Fin m → Bool, f3 u) * (∑ v : Fin m → Bool, f4 v)
  | 0, f1, f2, f3, f4, h => by
    have h0 := h Fin.elim0 Fin.elim0
    have heq1 : (fun i : Fin 0 => Fin.elim0 i && Fin.elim0 i) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    have heq2 : (fun i : Fin 0 => Fin.elim0 i || Fin.elim0 i) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [heq1, heq2] at h0
    have hu : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    simp only [hu, Finset.sum_singleton]
    exact h0
  | m + 1, f1, f2, f3, f4, h => by
    let splitSum (f : (Fin (m + 1) → Bool) → ℕ) (b : Bool) : ℕ :=
      ∑ u : Fin m → Bool, f (Fin.cons b u)
    have hsum_eq (f : (Fin (m + 1) → Bool) → ℕ) :
        ∑ u : Fin (m + 1) → Bool, f u = splitSum f false + splitSum f true := by
      let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun u => (u 0, fun i => u i.succ)
          left_inv := fun ⟨b, u⟩ => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun u => funext fun i => by refine Fin.cases ?_ ?_ i <;> simp }
      rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp [splitSum, e, add_comm]
    rw [hsum_eq f1, hsum_eq f2, hsum_eq f3, hsum_eq f4]
    refine ad_bool (splitSum f1) (splitSum f2) (splitSum f3) (splitSum f4) fun b1 b2 => ?_
    refine ad_boolVec m (fun u => f1 (Fin.cons b1 u)) (fun v => f2 (Fin.cons b2 v))
      (fun u => f3 (Fin.cons (b1 && b2) u)) (fun v => f4 (Fin.cons (b1 || b2) v)) fun u v => ?_
    have hstep := h (Fin.cons b1 u) (Fin.cons b2 v)
    have h1 : (fun i : Fin (m + 1) => Fin.cons (α := fun _ => Bool) b1 u i && Fin.cons (α := fun _ => Bool) b2 v i) =
        Fin.cons (b1 && b2) (fun i => u i && v i) := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp
    have h2 : (fun i : Fin (m + 1) => Fin.cons (α := fun _ => Bool) b1 u i || Fin.cons (α := fun _ => Bool) b2 v i) =
        Fin.cons (b1 || b2) (fun i => u i || v i) := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp
    rw [h1, h2] at hstep
    exact hstep

private lemma ad_finRange (m M : ℕ) (f1 f2 f3 f4 : (Fin m → Fin (M + 1)) → ℕ)
    (h : ∀ u v : Fin m → Fin (M + 1),
      f1 u * f2 v ≤ f3 (fun i => min (u i) (v i)) * f4 (fun i => max (u i) (v i))) :
    (∑ u : Fin m → Fin (M + 1), f1 u) * (∑ v : Fin m → Fin (M + 1), f2 v) ≤
      (∑ u : Fin m → Fin (M + 1), f3 u) * (∑ v : Fin m → Fin (M + 1), f4 v) := by
  let emb : (Fin m → Fin (M + 1)) → (Fin (m * M) → Bool) := fun u k =>
    let i : Fin m := ⟨k.val / M, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M m]; exact k.isLt)⟩
    let j : ℕ := k.val % M
    decide (j < (u i).val)
  have hemb_inj : Function.Injective emb := by
    intro u v huv
    funext i
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj : (u i).val < M := by have := (v i).isLt; omega
      have hMpos : 0 < M := by omega
      have hk : i.val * M + (u i).val < m * M := by
        have h1 : (i.val + 1) * M ≤ m * M := Nat.mul_le_mul_right M i.isLt
        nlinarith
      have heq := congrFun huv ⟨i.val * M + (u i).val, hk⟩
      have hdiv : (i.val * M + (u i).val) / M = i.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hj, zero_add]
      have hmod : (i.val * M + (u i).val) % M = (u i).val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      simp only [emb, hdiv, hmod, Fin.eta] at heq
      have hf : decide ((u i).val < (u i).val) = false := decide_eq_false (lt_irrefl _)
      have ht : decide ((u i).val < (v i).val) = true := decide_eq_true hlt
      rw [hf, ht] at heq
      cases heq
    · have hj : (v i).val < M := by have := (u i).isLt; omega
      have hMpos : 0 < M := by omega
      have hk : i.val * M + (v i).val < m * M := by
        have h1 : (i.val + 1) * M ≤ m * M := Nat.mul_le_mul_right M i.isLt
        nlinarith
      have heq := congrFun huv ⟨i.val * M + (v i).val, hk⟩
      have hdiv : (i.val * M + (v i).val) / M = i.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hj, zero_add]
      have hmod : (i.val * M + (v i).val) % M = (v i).val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      simp only [emb, hdiv, hmod, Fin.eta] at heq
      have ht : decide ((v i).val < (u i).val) = true := decide_eq_true hgt
      have hf : decide ((v i).val < (v i).val) = false := decide_eq_false (lt_irrefl _)
      rw [ht, hf] at heq
      cases heq
  have hemb_min (u v : Fin m → Fin (M + 1)) :
      (fun k => emb u k && emb v k) = emb (fun i => min (u i) (v i)) := by
    funext k
    simp only [emb, Bool.and_eq_true, decide_eq_true_eq]
    let idx : Fin m := ⟨k.val / M, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M m]; exact k.isLt)⟩
    by_cases h1 : k.val % M < (u idx).val ∧ k.val % M < (v idx).val
    · have hm : k.val % M < (min (u idx) (v idx)).val := by
        by_cases hle : u idx ≤ v idx
        · rw [min_eq_left hle]; exact h1.1
        · rw [min_eq_right (le_of_not_ge hle)]; exact h1.2
      simp [idx, h1.1, h1.2, hm]
    · have hm : ¬ k.val % M < (min (u idx) (v idx)).val := by
        by_cases hle : u idx ≤ v idx
        · rw [min_eq_left hle]; intro hc
          exact h1 ⟨hc, lt_of_lt_of_le hc (Fin.le_def.mp hle)⟩
        · rw [min_eq_right (le_of_not_ge hle)]; intro hc
          exact h1 ⟨lt_of_lt_of_le hc (Fin.le_def.mp (le_of_not_ge hle)), hc⟩
      have hband : (decide (k.val % M < (u idx).val) &&
          decide (k.val % M < (v idx).val)) = false := by
        by_cases ha : k.val % M < (u idx).val
        · have hb : ¬ k.val % M < (v idx).val := fun hb => h1 ⟨ha, hb⟩
          simp [ha, hb]
        · simp [ha]
      rw [hband, decide_eq_false hm]
  have hemb_max (u v : Fin m → Fin (M + 1)) :
      (fun k => emb u k || emb v k) = emb (fun i => max (u i) (v i)) := by
    funext k
    simp only [emb]
    let idx : Fin m := ⟨k.val / M, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M m]; exact k.isLt)⟩
    by_cases h1 : k.val % M < (u idx).val ∨ k.val % M < (v idx).val
    · have hm : k.val % M < (max (u idx) (v idx)).val := by
        by_cases hle : u idx ≤ v idx
        · rw [max_eq_right hle]
          rcases h1 with h1a | h1b
          · exact lt_of_lt_of_le h1a (Fin.le_def.mp hle)
          · exact h1b
        · rw [max_eq_left (le_of_not_ge hle)]
          rcases h1 with h1a | h1b
          · exact h1a
          · exact lt_of_lt_of_le h1b (Fin.le_def.mp (le_of_not_ge hle))
      have hbor : (decide (k.val % M < (u idx).val) ||
          decide (k.val % M < (v idx).val)) = true := by
        rcases h1 with h1a | h1b
        · simp [h1a]
        · simp [h1b]
      rw [hbor, decide_eq_true hm]
    · push Not at h1
      have hm : ¬ k.val % M < (max (u idx) (v idx)).val := by
        by_cases hle : u idx ≤ v idx
        · rw [max_eq_right hle]; omega
        · rw [max_eq_left (le_of_not_ge hle)]; omega
      have hbor : (decide (k.val % M < (u idx).val) ||
          decide (k.val % M < (v idx).val)) = false := by
        simp [not_lt_of_ge h1.1, not_lt_of_ge h1.2]
      rw [hbor, decide_eq_false hm]
  let lift (f : (Fin m → Fin (M + 1)) → ℕ) (w : Fin (m * M) → Bool) : ℕ :=
    if h : ∃ u, emb u = w then f (Classical.choose h) else 0
  have hlift_emb (f : (Fin m → Fin (M + 1)) → ℕ) (u : Fin m → Fin (M + 1)) :
      lift f (emb u) = f u := by
    have hex : ∃ u', emb u' = emb u := ⟨u, rfl⟩
    simp only [lift, dif_pos hex]
    congr 1
    exact hemb_inj (Classical.choose_spec hex)
  have hsum_lift (f : (Fin m → Fin (M + 1)) → ℕ) :
      ∑ w : Fin (m * M) → Bool, lift f w = ∑ u : Fin m → Fin (M + 1), f u := by
    have hsupp : ∑ w : Fin (m * M) → Bool, lift f w =
        ∑ w ∈ Finset.univ.image emb, lift f w := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun w _ hnot => ?_
      have hne : ¬ ∃ u, emb u = w := fun ⟨u, hu⟩ =>
        hnot (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩)
      simp [lift, hne]
    rw [hsupp, Finset.sum_image (fun a _ b _ hab => hemb_inj hab)]
    refine Finset.sum_congr rfl fun u _ => hlift_emb f u
  rw [← hsum_lift f1, ← hsum_lift f2, ← hsum_lift f3, ← hsum_lift f4]
  refine ad_boolVec (m * M) (lift f1) (lift f2) (lift f3) (lift f4) fun w1 w2 => ?_
  by_cases h1 : ∃ u, emb u = w1
  · by_cases h2 : ∃ v, emb v = w2
    · obtain ⟨u, rfl⟩ := h1
      obtain ⟨v, rfl⟩ := h2
      have hemb_min' : (fun k => emb u k && emb v k) = emb (fun i => min (u i) (v i)) := hemb_min u v
      have hemb_max' : (fun k => emb u k || emb v k) = emb (fun i => max (u i) (v i)) := hemb_max u v
      rw [hemb_min', hemb_max']
      have h1u := hlift_emb f1 u
      have h2v := hlift_emb f2 v
      have h3m := hlift_emb f3 (fun i => min (u i) (v i))
      have h4M := hlift_emb f4 (fun i => max (u i) (v i))
      change lift f1 (emb u) * lift f2 (emb v) ≤
        lift f3 (emb (fun i => min (u i) (v i))) * lift f4 (emb (fun i => max (u i) (v i)))
      rw [h1u, h2v, h3m, h4M]
      exact h u v
    · simp [lift, h2]
  · simp [lift, h1]

/-- Log-supermodularity of box-bounded fiber counts of a lattice-closed predicate on `ι → ℤ`. -/
private lemma ad_intBox {α β : Type*} [Fintype β] [DecidableEq β]
    (K : (α → ℤ) → (β → ℤ) → Prop)
    (hK : ∀ x1 x2 y1 y2, K x1 y1 → K x2 y2 →
      K (fun i => min (x1 i) (x2 i)) (fun j => min (y1 j) (y2 j)) ∧
      K (fun i => max (x1 i) (x2 i)) (fun j => max (y1 j) (y2 j)))
    (L : ℤ) (M : ℕ) (x1 x2 : α → ℤ) :
    let box : Finset (β → Fin (M + 1)) := Finset.univ
    let dec (y : β → Fin (M + 1)) : β → ℤ := fun j => L + (y j).val
    let cnt (x : α → ℤ) : ℕ := (box.filter (fun y => K x (dec y))).card
    cnt x1 * cnt x2 ≤
      cnt (fun i => min (x1 i) (x2 i)) * cnt (fun i => max (x1 i) (x2 i)) := by
  intro box dec cnt
  let e : Fin (Fintype.card β) ≃ β := (Fintype.equivFin β).symm
  let enc (u : Fin (Fintype.card β) → Fin (M + 1)) : β → Fin (M + 1) := fun j => u (e.symm j)
  let eqv : (Fin (Fintype.card β) → Fin (M + 1)) ≃ (β → Fin (M + 1)) :=
    Equiv.arrowCongr e (Equiv.refl _)
  let ind (x : α → ℤ) (u : Fin (Fintype.card β) → Fin (M + 1)) : ℕ :=
    if K x (dec (eqv u)) then 1 else 0
  have hcnt (x : α → ℤ) : cnt x = ∑ u : Fin (Fintype.card β) → Fin (M + 1), ind x u := by
    simp only [cnt, box, Finset.card_filter]
    rw [← Fintype.sum_equiv eqv (fun u => if K x (dec (eqv u)) then 1 else 0)
      (fun y => if K x (dec y) then 1 else 0) (fun _ => rfl)]
  rw [hcnt, hcnt, hcnt, hcnt]
  refine ad_finRange (Fintype.card β) M (ind x1) (ind x2)
    (ind (fun i => min (x1 i) (x2 i))) (ind (fun i => max (x1 i) (x2 i))) fun u v => ?_
  dsimp only [ind]
  by_cases h1 : K x1 (dec (eqv u))
  · by_cases h2 : K x2 (dec (eqv v))
    · have hmin : dec (eqv (fun i => min (u i) (v i))) =
          fun j => min (dec (eqv u) j) (dec (eqv v) j) := by
        funext j
        simp only [dec, eqv, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
        by_cases hle : u (e.symm j) ≤ v (e.symm j)
        · rw [min_eq_left hle, min_eq_left (by have := Fin.le_def.mp hle; omega)]
        · have hlt := le_of_not_ge hle
          rw [min_eq_right hlt, min_eq_right (by have := Fin.le_def.mp hlt; omega)]
      have hmax : dec (eqv (fun i => max (u i) (v i))) =
          fun j => max (dec (eqv u) j) (dec (eqv v) j) := by
        funext j
        simp only [dec, eqv, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
        by_cases hle : u (e.symm j) ≤ v (e.symm j)
        · rw [max_eq_right hle, max_eq_right (by have := Fin.le_def.mp hle; omega)]
        · have hlt := le_of_not_ge hle
          rw [max_eq_left hlt, max_eq_left (by have := Fin.le_def.mp hlt; omega)]
      obtain ⟨hKm, hKM⟩ := hK x1 x2 (dec (eqv u)) (dec (eqv v)) h1 h2
      rw [if_pos h1, if_pos h2, hmin, hmax, if_pos hKm, if_pos hKM]
    · simp [h2]
  · simp [h1]

/-- Midpoint L-log-concavity for a nested pair from translation invariance + log-supermodularity. -/
private lemma lLogConcave_avg {n : ℕ} (F : (Fin n → ℤ) → ℕ)
    (hT : ∀ x : Fin n → ℤ, F (fun i => x i + 1) = F x)
    (hS : ∀ x y : Fin n → ℤ,
      F x * F y ≤ F (fun i => min (x i) (y i)) * F (fun i => max (x i) (y i))) :
    ∀ (M : ℕ) (a b : Fin n → ℤ),
      (∀ i, a i ≤ b i) → (∑ i : Fin n, (b i - a i).toNat) ≤ M →
      F a * F b ≤ F (fun i => (a i + b i) / 2) * F (fun i => (a i + b i + 1) / 2)
  | 0, a, b, hab, hM => by
    have heq : b = a := by
      funext i
      have h0 : (b i - a i).toNat = 0 := by
        have hle : (b i - a i).toNat ≤ ∑ j : Fin n, (b j - a j).toNat :=
          Finset.single_le_sum (f := fun j => (b j - a j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have := hab i
      omega
    subst b
    have hu : (fun i => (a i + a i) / 2) = a := funext fun i => by omega
    have hv : (fun i => (a i + a i + 1) / 2) = a := funext fun i => by omega
    rw [hu, hv]
  | M + 1, a, b, hab, hM => by
    by_cases hclose : ∀ i : Fin n, b i ≤ a i + 1
    · have hu : (fun i => (a i + b i) / 2) = a := funext fun i => by
        have := hab i; have := hclose i; omega
      have hv : (fun i => (a i + b i + 1) / 2) = b := funext fun i => by
        have := hab i; have := hclose i; omega
      rw [hu, hv]
    · push Not at hclose
      obtain ⟨i0, hi0⟩ := hclose
      let a1 : Fin n → ℤ := fun i => min (a i + 1) (b i)
      let b1 : Fin n → ℤ := fun i => max (a i) (b i - 1)
      let a2 : Fin n → ℤ := fun i => min (a1 i) (b1 i)
      let b2 : Fin n → ℤ := fun i => max (a1 i) (b1 i)
      have hstep1 : F a * F b ≤ F a1 * F b1 := by
        have h1 : F (fun i => a i + 1) = F a := hT a
        have h2 : F (fun i => b1 i + 1) = F b1 := hT b1
        have hmax : (fun i => max (a i + 1) (b i)) = fun i => b1 i + 1 := by
          funext i; dsimp only [b1]; omega
        rw [← h1, ← h2, ← hmax]
        exact hS (fun i => a i + 1) b
      have hstep2 : F a1 * F b1 ≤ F a2 * F b2 := hS a1 b1
      have hle2 : ∀ i, a2 i ≤ b2 i := fun i => by dsimp only [a2, b2]; omega
      have hsum2 : ∀ i, a2 i + b2 i = a i + b i := fun i => by
        dsimp only [a2, b2, a1, b1]
        have := hab i
        omega
      have hdrop_le : ∀ i, (b2 i - a2 i).toNat ≤ (b i - a i).toNat := fun i => by
        dsimp only [a2, b2, a1, b1]
        have := hab i
        omega
      have hdrop_lt : (b2 i0 - a2 i0).toNat < (b i0 - a i0).toNat := by
        dsimp only [a2, b2, a1, b1]
        omega
      have hsum_lt : (∑ i : Fin n, (b2 i - a2 i).toNat) < ∑ i : Fin n, (b i - a i).toNat :=
        Finset.sum_lt_sum (fun i _ => hdrop_le i) ⟨i0, Finset.mem_univ _, hdrop_lt⟩
      have hih := lLogConcave_avg F hT hS M a2 b2 hle2 (by omega)
      have hu_eq : (fun i => (a2 i + b2 i) / 2) = fun i => (a i + b i) / 2 :=
        funext fun i => by rw [hsum2 i]
      have hv_eq : (fun i => (a2 i + b2 i + 1) / 2) = fun i => (a i + b i + 1) / 2 :=
        funext fun i => by rw [hsum2 i]
      rw [hu_eq, hv_eq] at hih
      exact (hstep1.trans hstep2).trans hih

/-! ### Section 2: Direct Buch Bijection Between LR Tableaux and Knutson-Tao Hives -/

private abbrev Delta (n : ℕ) := {p : Fin (n + 1) × Fin (n + 1) // p.1.val + p.2.val ≤ n}

private def IsHive (n : ℕ) (h : ℕ → ℕ → ℤ) : Prop :=
  (∀ i j : ℕ, i + j + 2 ≤ n → h (i + 1) j + h i (j + 1) ≥ h i j + h (i + 1) (j + 1)) ∧
  (∀ i j : ℕ, 1 ≤ i → i + j + 1 ≤ n → h i (j + 1) + h i j ≥ h (i - 1) (j + 1) + h (i + 1) j) ∧
  (∀ i j : ℕ, 1 ≤ j → i + j + 1 ≤ n → h (i + 1) j + h i j ≥ h (i + 1) (j - 1) + h i (j + 1))

private def HasHiveBdry (n : ℕ) (a b c : YoungDiagram) (h : ℕ → ℕ → ℤ) : Prop :=
  h n 0 = 0 ∧
  (∀ r < n, h (n - 1 - r) 0 - h (n - r) 0 = (a.rowLen r : ℤ)) ∧
  (∀ k < n, h 0 (k + 1) - h 0 k = (b.rowLen k : ℤ)) ∧
  (∀ r < n, h (n - 1 - r) (r + 1) - h (n - r) r = (c.rowLen r : ℤ))

private def extDelta (n : ℕ) (f : Delta n → ℤ) (i j : ℕ) : ℤ :=
  if h : i + j ≤ n then f ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h⟩ else 0

private def resDelta (n : ℕ) (f : ℕ → ℕ → ℤ) : Delta n → ℤ :=
  fun p => f p.val.1.val p.val.2.val

private lemma extDelta_apply {n : ℕ} (f : Delta n → ℤ) {i j : ℕ} (hij : i + j ≤ n) :
    extDelta n f i j = f ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hij⟩ := by
  simp [extDelta, hij]

private lemma extDelta_resDelta {n : ℕ} (f : ℕ → ℕ → ℤ) {i j : ℕ} (hij : i + j ≤ n) :
    extDelta n (resDelta n f) i j = f i j := by
  simp [extDelta, resDelta, hij]

private lemma resDelta_extDelta {n : ℕ} (f : Delta n → ℤ) :
    resDelta n (extDelta n f) = f := by
  funext ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
  simp [resDelta, extDelta, hij]

private lemma rowLen_eq_zero_of_card_le {μ : YoungDiagram} {r : ℕ} (h : μ.card ≤ r) :
    μ.rowLen r = 0 := by
  by_contra hne
  have hmem : (r, 0) ∈ μ := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
  have hlt := row_lt_card hmem
  omega

private lemma card_eq_sum_rowLen {μ : YoungDiagram} {n : ℕ} (hn : μ.card ≤ n) :
    μ.card = ∑ r ∈ Finset.range n, μ.rowLen r := by
  have hpart : μ.cells = (Finset.range n).biUnion (fun r => μ.row r) := by
    ext ⟨r, j⟩
    simp only [mem_cells, Finset.mem_biUnion, Finset.mem_range, mem_row_iff]
    constructor
    · intro hrj
      exact ⟨r, lt_of_lt_of_le (row_lt_card hrj) hn, hrj, rfl⟩
    · rintro ⟨_, _, hrj, rfl⟩
      exact hrj
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun r => μ.row r) := by
    intro r1 _ r2 _ hne
    change Disjoint (μ.row r1) (μ.row r2)
    rw [Finset.disjoint_left]
    intro p h1 h2
    have e1 := (mem_row_iff.mp h1).2
    have e2 := (mem_row_iff.mp h2).2
    exact hne (e1.symm.trans e2)
  change μ.cells.card = _
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun r _ => (YoungDiagram.rowLen_eq_card (μ := μ) (i := r)).symm

/-- Entry counts `m(r, k)` of an LR tableau `T : Filling c a` in row `r` with label `k`. -/
private noncomputable def lrCount {a c : YoungDiagram} (T : Filling c a) (r k : ℕ) : ℕ :=
  (Finset.univ.filter fun x : SkewBox c a => x.val.1 = r ∧ (T x).val = k).card

/-- Cumulative hive associated to an LR tableau `T`. -/
private noncomputable def hiveOfLR (n : ℕ) {a c : YoungDiagram} (T : Filling c a)
    (i j : ℕ) : ℤ :=
  (∑ r ∈ Finset.range (n - i), (a.rowLen r : ℤ)) +
  ∑ r ∈ Finset.range (n - i), ∑ k ∈ Finset.range j, (lrCount T r k : ℤ)

/-- Entry count `m(r, k)` recovered from a hive `h`. -/
private def hiveMat (n : ℕ) (h : ℕ → ℕ → ℤ) (r k : ℕ) : ℤ :=
  if k < r then
    (h (n - 1 - r) (k + 1) - h (n - 1 - r) k) - (h (n - r) (k + 1) - h (n - r) k)
  else if k = r then
    h (n - 1 - r) (r + 1) - h (n - 1 - r) r
  else 0

private lemma hiveMat_nonneg {n : ℕ} {a b c : YoungDiagram} {h : ℕ → ℕ → ℤ}
    (hh : IsHive n h) (hb : HasHiveBdry n a b c h) :
    ∀ r < n, ∀ k < n, 0 ≤ hiveMat n h r k := by
  intro r hr k hk
  unfold hiveMat
  split_ifs with hkr heq
  · have h1 := hh.1 (n - 1 - r) k (by omega)
    have hsub : n - 1 - r + 1 = n - r := by omega
    rw [hsub] at h1
    linarith
  · subst k
    -- Prove by downward induction on k from n - 1 down to r that h(n-1-k, k+1) - h(n-1-k, k) >= 0
    suffices hdiag : ∀ d : ℕ, d < n → 0 ≤ h d (n - d) - h d (n - 1 - d) by
      have := hdiag (n - 1 - r) (by omega)
      have e1 : n - (n - 1 - r) = r + 1 := by omega
      have e2 : n - 1 - (n - 1 - r) = r := by omega
      rw [e1, e2] at this
      exact this
    intro d
    induction d with
    | zero =>
      intro _
      have hlast := hb.2.2.1 (n - 1) (by omega)
      have e1 : n - 1 + 1 = n := by omega
      rw [e1] at hlast
      simp only [Nat.sub_zero]
      linarith [Nat.cast_nonneg (α := ℤ) (b.rowLen (n - 1))]
    | succ d' ih =>
      intro hd
      have hprev := ih (by omega)
      -- Use H-III at (i = d', j = n - 1 - d')
      have h3' := hh.2.2 d' (n - 1 - d') (by omega) (by omega)
      have e1 : n - 1 - d' - 1 = n - 1 - (d' + 1) := by omega
      have e2 : n - 1 - d' + 1 = n - d' := by omega
      have e3 : n - (d' + 1) = n - 1 - d' := by omega
      rw [e1, e2] at h3'
      rw [e3]
      linarith
  · exact le_rfl

private lemma hive_eq_sum_hiveMat {n : ℕ} {a b c : YoungDiagram} {h : ℕ → ℕ → ℤ}
    (hb : HasHiveBdry n a b c h) {i j : ℕ} (hij : i + j ≤ n) :
    h i j = (∑ r ∈ Finset.range (n - i), (a.rowLen r : ℤ)) +
      ∑ r ∈ Finset.range (n - i), ∑ k ∈ Finset.range j, hiveMat n h r k := by
  -- Induction on j for fixed i
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero, add_zero]
    -- Show h i 0 = sum_{r < n - i} a_r by induction on (n - i)
    suffices hbot : ∀ m ≤ n, h (n - m) 0 = ∑ r ∈ Finset.range m, (a.rowLen r : ℤ) by
      have := hbot (n - i) (by omega)
      rw [show n - (n - i) = i by omega] at this
      exact this
    intro m
    induction m with
    | zero => intro _; simp [hb.1]
    | succ m' ih =>
      intro hm
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have ha := hb.2.1 m' (by omega)
      have e1 : n - 1 - m' = n - (m' + 1) := by omega
      rw [e1] at ha
      linarith
  | succ j' ih =>
    have hprev := ih (by omega)
    have hsplit : (∑ r ∈ Finset.range (n - i), ∑ k ∈ Finset.range (j' + 1), hiveMat n h r k) =
        (∑ r ∈ Finset.range (n - i), ∑ k ∈ Finset.range j', hiveMat n h r k) +
        ∑ r ∈ Finset.range (n - i), hiveMat n h r j' := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_range_succ _ _
    rw [hsplit]
    -- Compute telescoping sum of hiveMat n h r j' for r in range (n - i)
    suffices hcol : ∑ r ∈ Finset.range (n - i), hiveMat n h r j' = h i (j' + 1) - h i j' by
      linarith
    -- Since i + j' + 1 <= n, j' < n - i
    suffices htel : ∀ m, j' < m → m ≤ n →
        ∑ r ∈ Finset.range m, hiveMat n h r j' = h (n - m) (j' + 1) - h (n - m) j' by
      have := htel (n - i) (by omega) (by omega)
      rwa [show n - (n - i) = i by omega] at this
    intro m
    induction m with
    | zero => intro hlt; omega
    | succ m' ihm =>
      intro hlt hm
      rw [Finset.sum_range_succ]
      by_cases heq : j' = m'
      · subst heq
        have hzero : ∑ r ∈ Finset.range j', hiveMat n h r j' = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hrj : r < j' := Finset.mem_range.mp hr
          simp [hiveMat, show ¬ j' < r by omega, show j' ≠ r by omega]
        rw [hzero, zero_add]
        simp [hiveMat, show n - 1 - j' = n - (j' + 1) by omega]
      · have hprev_col := ihm (by omega) (by omega)
        rw [hprev_col]
        have hjm : j' < m' := by omega
        have hmat : hiveMat n h m' j' =
            (h (n - (m' + 1)) (j' + 1) - h (n - (m' + 1)) j') - (h (n - m') (j' + 1) - h (n - m') j') := by
          simp [hiveMat, hjm, show n - 1 - m' = n - (m' + 1) by omega]
        rw [hmat]
        linarith

private lemma hiveMat_row_sum {n : ℕ} {a b c : YoungDiagram} {h : ℕ → ℕ → ℤ}
    (hb : HasHiveBdry n a b c h) {r : ℕ} (hr : r < n) :
    ∑ k ∈ Finset.range n, hiveMat n h r k = (c.rowLen r : ℤ) - (a.rowLen r : ℤ) := by
  have hsplit : ∑ k ∈ Finset.range n, hiveMat n h r k =
      ∑ k ∈ Finset.range (r + 1), hiveMat n h r k := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    have hgt : r < k := by
      simp only [Finset.mem_range] at hk
      omega
    simp [hiveMat, show ¬ k < r by omega, show k ≠ r by omega]
  rw [hsplit, Finset.sum_range_succ]
  have hdiag : hiveMat n h r r = h (n - 1 - r) (r + 1) - h (n - 1 - r) r := by
    simp [hiveMat]
  have hrest : ∑ k ∈ Finset.range r, hiveMat n h r k =
      (h (n - 1 - r) r - h (n - 1 - r) 0) - (h (n - r) r - h (n - r) 0) := by
    suffices htel : ∀ m ≤ r,
        ∑ k ∈ Finset.range m, hiveMat n h r k =
          (h (n - 1 - r) m - h (n - 1 - r) 0) - (h (n - r) m - h (n - r) 0) from htel r le_rfl
    intro m
    induction m with
    | zero => intro _; simp
    | succ m' ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega)]
      have hmr : m' < r := by omega
      simp only [hiveMat, if_pos hmr]
      linarith
  rw [hdiag, hrest]
  have ha := hb.2.1 r hr
  have hc := hb.2.2.2 r hr
  linarith

private lemma hiveMat_col_sum {n : ℕ} {a b c : YoungDiagram} {h : ℕ → ℕ → ℤ}
    (hb : HasHiveBdry n a b c h) {k : ℕ} (hk : k < n) :
    ∑ r ∈ Finset.range n, hiveMat n h r k = (b.rowLen k : ℤ) := by
  have h1 := hive_eq_sum_hiveMat hb (i := 0) (j := k + 1) (by omega)
  have h0 := hive_eq_sum_hiveMat hb (i := 0) (j := k) (by omega)
  have hb_k := hb.2.2.1 k hk
  have hdiff : (∑ r ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), hiveMat n h r j) -
      (∑ r ∈ Finset.range n, ∑ j ∈ Finset.range k, hiveMat n h r j) =
      ∑ r ∈ Finset.range n, hiveMat n h r k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_range_succ]; ring
  simp only [Nat.sub_zero] at h1 h0
  linarith

private lemma hive_bounds {n : ℕ} {a b c : YoungDiagram} {h : ℕ → ℕ → ℤ}
    (hh : IsHive n h) (hb : HasHiveBdry n a b c h) (hc : c.card ≤ n) (hac : a ≤ c) :
    ∀ i j : ℕ, i + j ≤ n → 0 ≤ h i j ∧ h i j ≤ (c.card : ℤ) := by
  intro i j hij
  rw [hive_eq_sum_hiveMat hb hij]
  have hmat := hiveMat_nonneg hh hb
  constructor
  · refine add_nonneg (Finset.sum_nonneg fun r _ => Nat.cast_nonneg _) ?_
    refine Finset.sum_nonneg fun r hr => Finset.sum_nonneg fun k hk => ?_
    exact hmat r (by have := Finset.mem_range.mp hr; omega) k (by have := Finset.mem_range.mp hk; omega)
  · have hrow_le : ∀ r ∈ Finset.range (n - i),
        (a.rowLen r : ℤ) + ∑ k ∈ Finset.range j, hiveMat n h r k ≤ (c.rowLen r : ℤ) := by
      intro r hr
      have hrn : r < n := by have := Finset.mem_range.mp hr; omega
      have hle : ∑ k ∈ Finset.range j, hiveMat n h r k ≤ ∑ k ∈ Finset.range n, hiveMat n h r k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun k hk _ => hmat r hrn k (Finset.mem_range.mp hk))
      rw [hiveMat_row_sum hb hrn] at hle
      linarith
    have hsum1 : (∑ r ∈ Finset.range (n - i), (a.rowLen r : ℤ)) +
        ∑ r ∈ Finset.range (n - i), ∑ k ∈ Finset.range j, hiveMat n h r k ≤
        ∑ r ∈ Finset.range (n - i), (c.rowLen r : ℤ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hrow_le
    have hsum2 : ∑ r ∈ Finset.range (n - i), (c.rowLen r : ℤ) ≤
        ∑ r ∈ Finset.range n, (c.rowLen r : ℤ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ => Nat.cast_nonneg _)
    have hcard : (∑ r ∈ Finset.range n, (c.rowLen r : ℤ)) = (c.card : ℤ) := by
      exact_mod_cast (card_eq_sum_rowLen hc).symm
    linarith

/-- Every LR tableau `T` produces a valid hive `hiveOfLR n T` with boundaries `(a, b, c)`. -/
private lemma hiveOfLR_spec {n : ℕ} {a b c : YoungDiagram} {T : Filling c a}
    (hac : a ≤ c) (hcard : a.card + b.card = c.card) (hn : c.card ≤ n)
    (hT : IsLittlewoodRichardsonTableau b T) :
    IsHive n (hiveOfLR n T) ∧ HasHiveBdry n a b c (hiveOfLR n T) := by
  obtain ⟨hrow, hcol, hcont, hlat⟩ := hT
  have hlab := label_le_row ⟨hrow, hcol, hcont, hlat⟩
  have hbc : b ≤ c := content_le_of_tableau ⟨hrow, hcol, hcont, hlat⟩ (by omega)
  have hlr_zero_of_gt : ∀ r k, r < k → lrCount T r k = 0 := by
    intro r k hlt
    unfold lrCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ ⟨hx1, hx2⟩
    have := hlab k x hx2
    omega
  have hlr_row_sum : ∀ r < n, ∑ k ∈ Finset.range (r + 1), (lrCount T r k : ℤ) =
      (c.rowLen r : ℤ) - (a.rowLen r : ℤ) := by
    intro r hr
    -- Count boxes in row r of c \ a
    have hrow_card : (Finset.univ.filter fun x : SkewBox c a => x.val.1 = r).card =
        c.rowLen r - a.rowLen r := by
      have hbij : (Finset.univ.filter fun x : SkewBox c a => x.val.1 = r).card =
          (Finset.Ico (a.rowLen r) (c.rowLen r)).card := by
        refine Finset.card_bij (fun x _ => x.val.2) ?_ ?_ ?_
        · intro x hx
          have hxr : x.val.1 = r := (Finset.mem_filter.mp hx).2
          have hmem := Finset.mem_sdiff.mp x.property
          have h1 : x.val.2 < c.rowLen r := by
            have := (mem_cells _).mp hmem.1
            rw [← hxr]; exact mem_iff_lt_rowLen.mp this
          have h2 : a.rowLen r ≤ x.val.2 := by
            by_contra hlt; push Not at hlt
            have : x.val ∈ a := by
              have : (r, x.val.2) ∈ a := mem_iff_lt_rowLen.mpr hlt
              rwa [← hxr] at this
            exact hmem.2 ((mem_cells _).mpr this)
          exact Finset.mem_Ico.mpr ⟨h2, h1⟩
        · intro x hx y hy hxy
          have hxr := (Finset.mem_filter.mp hx).2
          have hyr := (Finset.mem_filter.mp hy).2
          exact Subtype.ext (Prod.ext (hxr.trans hyr.symm) hxy)
        · intro j hj
          rcases Finset.mem_Ico.mp hj with ⟨hja, hjc⟩
          have hm1 : (r, j) ∈ c.cells := (mem_cells _).mpr (mem_iff_lt_rowLen.mpr hjc)
          have hm2 : (r, j) ∉ a.cells := fun hm =>
            not_lt_of_ge hja (mem_iff_lt_rowLen.mp ((mem_cells _).mp hm))
          exact ⟨⟨(r, j), Finset.mem_sdiff.mpr ⟨hm1, hm2⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun x : SkewBox c a => x.val.1 = r)
      (t := Finset.range (r + 1)) (f := fun x => (T x).val) (by
        intro x hx
        have hxr := (Finset.mem_filter.mp hx).2
        have hl := hlab (T x).val x rfl
        rw [hxr] at hl
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
    have hsum_nat : ∑ k ∈ Finset.range (r + 1), lrCount T r k = c.rowLen r - a.rowLen r := by
      rw [← hrow_card, hfib]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold lrCount
      congr 1
      ext x
      simp [Finset.mem_filter]
    have hle : a.rowLen r ≤ c.rowLen r := row_mono hac r
    have hZ : (∑ k ∈ Finset.range (r + 1), (lrCount T r k : ℤ)) =
        ((c.rowLen r - a.rowLen r : ℕ) : ℤ) := by exact_mod_cast hsum_nat
    rw [hZ, Nat.cast_sub hle]
  have hlr_col_sum : ∀ k < n, ∑ r ∈ Finset.range n, (lrCount T r k : ℤ) = (b.rowLen k : ℤ) := by
    intro k hk
    by_cases hkc : k < c.card
    · have hc_eq := hcont ⟨k, hkc⟩
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun x : SkewBox c a => T x = ⟨k, hkc⟩)
        (t := Finset.range n) (f := fun x => x.val.1) (by
          intro x _
          have hmem : x.val ∈ c := (mem_cells _).mp (Finset.mem_sdiff.mp x.property).1
          exact Finset.mem_range.mpr (lt_of_lt_of_le (row_lt_card hmem) hn))
      have hnat : ∑ r ∈ Finset.range n, lrCount T r k = b.rowLen k := by
        rw [← hc_eq, hfib]
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold lrCount
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
        tauto
      exact_mod_cast hnat
    · have hb0 : b.rowLen k = 0 := rowLen_eq_zero_of_card_le (by omega)
      rw [hb0, Nat.cast_zero]
      refine Finset.sum_eq_zero fun r _ => ?_
      have h0 : lrCount T r k = 0 := by
        unfold lrCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ ⟨_, hxk⟩
        have := (T x).isLt
        omega
      simp [h0]
  -- Row-prefix length α(r, j) = a_r + sum_{k < j} lrCount T r k
  have halpha_eq : ∀ r j, (a.rowLen r : ℤ) + ∑ k ∈ Finset.range j, (lrCount T r k : ℤ) =
      ((a.rowLen r + (Finset.univ.filter fun x : SkewBox c a =>
        x.val.1 = r ∧ (T x).val < j).card : ℕ) : ℤ) := by
    intro r j
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun x : SkewBox c a => x.val.1 = r ∧ (T x).val < j)
      (t := Finset.range j) (f := fun x => (T x).val) (by
        intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.2)
    have hnat : ∑ k ∈ Finset.range j, lrCount T r k =
        (Finset.univ.filter fun x : SkewBox c a => x.val.1 = r ∧ (T x).val < j).card := by
      rw [hfib]
      refine Finset.sum_congr rfl fun k hk => ?_
      unfold lrCount
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact Finset.mem_range.mp hk⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    push_cast
    rw [← hnat]
    push_cast
    rfl
  -- Strict column increase: α(r+1, j+1) <= α(r, j)
  have hcol_ineq : ∀ r j : ℕ,
      a.rowLen (r + 1) + (Finset.univ.filter fun x : SkewBox c a =>
        x.val.1 = r + 1 ∧ (T x).val < j + 1).card ≤
      a.rowLen r + (Finset.univ.filter fun x : SkewBox c a =>
        x.val.1 = r ∧ (T x).val < j).card := by
    intro r j
    let s := Finset.univ.filter fun x : SkewBox c a => x.val.1 = r + 1 ∧ (T x).val < j + 1
    let t := Finset.univ.filter fun x : SkewBox c a => x.val.1 = r ∧ (T x).val < j
    -- The columns of cells in (row r+1 of a) ∪ s are a prefix of length a_{r+1} + s.card
    -- Every column col < a_{r+1} + s.card lies in (row r of a) ∪ t!
    have hsub : s.image (fun x => x.val.2) ⊆ Finset.Ico (a.rowLen (r + 1)) (c.rowLen (r + 1)) := by
      intro col hcol_mem
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hcol_mem
      have hxr := (Finset.mem_filter.mp hx).2.1
      have hmem := Finset.mem_sdiff.mp x.property
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        exact hmem.2 ((mem_cells _).mpr (by rw [← hxr] at hlt; exact mem_iff_lt_rowLen.mpr hlt))
      · exact mem_iff_lt_rowLen.mp (by rw [← hxr]; exact (mem_cells _).mp hmem.1)
    -- Every element of s has a smaller column than any cell in row r+1 with label >= j+1,
    -- so the columns in s are all < a.rowLen r + t.card!
    -- Even cleaner: map x in s to col = x.val.2, and show (range (a_{r+1}) ∪ s.image col) ⊆ (range (a_r) ∪ t.image col)!
    have hset_sub : Finset.range (a.rowLen (r + 1)) ∪ s.image (fun x => x.val.2) ⊆
        Finset.range (a.rowLen r) ∪ t.image (fun x => x.val.2) := by
      intro col hcol_mem
      rcases Finset.mem_union.mp hcol_mem with h1 | h2
      · have hlt : col < a.rowLen (r + 1) := Finset.mem_range.mp h1
        have hle : a.rowLen (r + 1) ≤ a.rowLen r := a.rowLen_anti r (r + 1) (Nat.le_succ r)
        exact Finset.mem_union_left _ (Finset.mem_range.mpr (lt_of_lt_of_le hlt hle))
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨hxr, hxT⟩ := (Finset.mem_filter.mp hx).2
        by_cases ha : x.val.2 < a.rowLen r
        · exact Finset.mem_union_left _ (Finset.mem_range.mpr ha)
        · refine Finset.mem_union_right _ ?_
          have hmc : (r, x.val.2) ∈ c := c.up_left_mem (Nat.le_succ r) le_rfl
            (by rw [show r.succ = x.val.1 by omega]; exact (mem_cells _).mp (Finset.mem_sdiff.mp x.property).1)
          have hma : (r, x.val.2) ∉ a.cells := fun hm =>
            ha (mem_iff_lt_rowLen.mp ((mem_cells _).mp hm))
          let y : SkewBox c a := ⟨(r, x.val.2), Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr hmc, hma⟩⟩
          have hyT : T y < T x := hcol y x rfl (by dsimp [y]; omega)
          exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, rfl, by have := Fin.lt_def.mp hyT; omega⟩, rfl⟩
    have hdisj_l : Disjoint (Finset.range (a.rowLen (r + 1))) (s.image (fun x => x.val.2)) := by
      rw [Finset.disjoint_left]
      intro col h1 h2
      have := (Finset.mem_Ico.mp (hsub h2)).1
      have := Finset.mem_range.mp h1
      omega
    have hinj_s : Set.InjOn (fun x : SkewBox c a => x.val.2) s := by
      intro x hx y hy hxy
      exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp hx).2.1.trans
        (Finset.mem_filter.mp hy).2.1.symm) hxy)
    have hcard_le := Finset.card_le_card hset_sub
    rw [Finset.card_union_of_disjoint hdisj_l, Finset.card_range,
      Finset.card_image_of_injOn hinj_s] at hcard_le
    have hcard_r : (Finset.range (a.rowLen r) ∪ t.image (fun x => x.val.2)).card ≤
        a.rowLen r + t.card :=
      (Finset.card_union_le _ _).trans (by rw [Finset.card_range]; exact Nat.add_le_add_left Finset.card_image_le _)
    exact hcard_le.trans hcard_r
  -- Yamanouchi lattice-word inequality: sum_{r <= R} lrCount T r (j) <= sum_{r < R} lrCount T r (j - 1)
  have hlat_ineq : ∀ R j : ℕ, 1 ≤ j →
      ∑ r ∈ Finset.range (R + 1), lrCount T r j ≤ ∑ r ∈ Finset.range R, lrCount T r (j - 1) := by
    intro R j hj
    by_cases hjc : j < c.card
    · let S_j := Finset.univ.filter fun x : SkewBox c a => x.val.1 ≤ R ∧ (T x).val = j
      let S_jm := Finset.univ.filter fun x : SkewBox c a => x.val.1 < R ∧ (T x).val = j - 1
      have hcard_Sj : S_j.card = ∑ r ∈ Finset.range (R + 1), lrCount T r j := by
        rw [Finset.card_eq_sum_card_fiberwise (s := S_j) (t := Finset.range (R + 1))
          (f := fun x => x.val.1) (fun x hx => Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2.1))]
        refine Finset.sum_congr rfl fun r hr => ?_
        unfold lrCount; congr 1; ext x
        simp only [S_j, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨by have := Finset.mem_range.mp hr; omega, h2⟩, h1⟩
      have hcard_Sjm : S_jm.card = ∑ r ∈ Finset.range R, lrCount T r (j - 1) := by
        rw [Finset.card_eq_sum_card_fiberwise (s := S_jm) (t := Finset.range R)
          (f := fun x => x.val.1) (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.1)]
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold lrCount; congr 1; ext x
        simp only [S_jm, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨by have := Finset.mem_range.mp (by assumption); omega, h2⟩, h1⟩
      rw [← hcard_Sj, ← hcard_Sjm]
      by_cases hne : S_j.Nonempty
      · -- Choose x_last in S_j maximizing row, and among those minimizing column (latest in reading order!)
        let score (x : SkewBox c a) : ℕ := x.val.1 * (c.card + 1) + (c.card - x.val.2)
        obtain ⟨x0, hx0_mem, hx0_max⟩ := S_j.exists_max_image score hne
        have hcol_lt : ∀ x : SkewBox c a, x.val.2 < c.card := by
          intro x
          have hmem : x.val ∈ c := (mem_cells _).mp (Finset.mem_sdiff.mp x.property).1
          have hsub : (Finset.range (x.val.2 + 1)).image (fun k => (x.val.1, k)) ⊆ c.cells := by
            intro p hp
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
            exact (mem_cells _).mpr (c.up_left_mem le_rfl
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hmem)
          have hcard_im : ((Finset.range (x.val.2 + 1)).image (fun k => (x.val.1, k))).card =
              x.val.2 + 1 := by
            rw [Finset.card_image_of_injective _ (fun u v huv => (Prod.mk.inj huv).2),
              Finset.card_range]
          have hle := Finset.card_le_card hsub
          rw [hcard_im] at hle
          exact Nat.lt_of_succ_le hle
        have hx0_R : x0.val.1 ≤ R := (Finset.mem_filter.mp hx0_mem).2.1
        have hx0_val : (T x0).val = j := (Finset.mem_filter.mp hx0_mem).2.2
        have hSj_sub : S_j ⊆ Finset.univ.filter
            (fun b => inReadingPrefix b.val x0.val ∧ (T b).val = j) := by
          intro b hb
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp hb).2.2⟩
          have hle_sc := hx0_max b hb
          dsimp only [score] at hle_sc
          have hb_c := hcol_lt b
          have hx0_c := hcol_lt x0
          rcases lt_trichotomy b.val.1 x0.val.1 with hlt | heq | hgt
          · exact Or.inl hlt
          · refine Or.inr ⟨heq, ?_⟩
            rw [heq] at hle_sc
            omega
          · exfalso
            have h1 : (x0.val.1 + 1) * (c.card + 1) ≤ b.val.1 * (c.card + 1) :=
              Nat.mul_le_mul_right _ hgt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hSjm_sup : Finset.univ.filter
            (fun b => inReadingPrefix b.val x0.val ∧ (T b).val = j - 1) ⊆ S_jm := by
          intro b hb
          obtain ⟨hpre, hbval⟩ := (Finset.mem_filter.mp hb).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hbval⟩
          rcases hpre with hlt | ⟨heq, hcol_le⟩
          · omega
          · exfalso
            rcases Nat.eq_or_lt_of_le hcol_le with hc_eq | hc_lt
            · have hbx : b = x0 := Subtype.ext (Prod.ext heq hc_eq.symm)
              rw [hbx] at hbval; omega
            · have := Fin.le_def.mp (hrow x0 b heq.symm hc_lt)
              omega
        have hlat_x0 := hlat x0 (j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega] at hlat_x0
        exact (Finset.card_le_card hSj_sub).trans (hlat_x0.trans (Finset.card_le_card hSjm_sup))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    · have hzero : ∑ r ∈ Finset.range (R + 1), lrCount T r j = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        unfold lrCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ ⟨_, hx⟩
        have := (T x).isLt; omega
      rw [hzero]; exact Nat.zero_le _
  -- Now verify IsHive and HasHiveBdry directly!
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- H-I
    intro i j hij
    unfold hiveOfLR
    have heq : n - i = (n - (i + 1)) + 1 := by omega
    rw [heq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hsplit : (∑ r ∈ Finset.range (n - (i + 1)), ∑ k ∈ Finset.range (j + 1), (lrCount T r k : ℤ)) =
        (∑ r ∈ Finset.range (n - (i + 1)), ∑ k ∈ Finset.range j, (lrCount T r k : ℤ)) +
        ∑ r ∈ Finset.range (n - (i + 1)), (lrCount T r j : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_range_succ _ _
    rw [hsplit]
    rw [Finset.sum_range_succ (f := fun r => ∑ k ∈ Finset.range j, (lrCount T r k : ℤ))]
    linarith [Nat.cast_nonneg (α := ℤ) (lrCount T (n - (i + 1)) j)]
  · -- H-II
    intro i j hi hij
    unfold hiveOfLR
    have e1 : n - i = (n - (i + 1)) + 1 := by omega
    have e2 : n - (i - 1) = (n - i) + 1 := by omega
    rw [e2, Finset.sum_range_succ, Finset.sum_range_succ, e1, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have hci : ((a.rowLen (n - i) + (Finset.univ.filter fun x : SkewBox c a =>
        x.val.1 = n - i ∧ (T x).val < j + 1).card : ℕ) : ℤ) ≤
        ((a.rowLen (n - (i + 1)) + (Finset.univ.filter fun x : SkewBox c a =>
        x.val.1 = n - (i + 1) ∧ (T x).val < j).card : ℕ) : ℤ) := by
      have hsub : n - (i + 1) + 1 = n - i := by omega
      rw [← hsub]
      exact_mod_cast hcol_ineq (n - (i + 1)) j
    rw [← halpha_eq (n - i) (j + 1), ← halpha_eq (n - (i + 1)) j] at hci
    rw [e1] at hci
    rw [Finset.sum_range_succ (f := fun r => ∑ k ∈ Finset.range j, (lrCount T r k : ℤ))]
    linarith
  · -- H-III
    intro i j hj hij
    unfold hiveOfLR
    have h1 : (∑ r ∈ Finset.range (n - i), ∑ k ∈ Finset.range (j + 1), (lrCount T r k : ℤ)) =
        (∑ r ∈ Finset.range (n - i), ∑ k ∈ Finset.range j, (lrCount T r k : ℤ)) +
        ∑ r ∈ Finset.range (n - i), (lrCount T r j : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_range_succ _ _
    have hj1 : j = (j - 1) + 1 := by omega
    have h2 : (∑ r ∈ Finset.range (n - (i + 1)), ∑ k ∈ Finset.range j, (lrCount T r k : ℤ)) =
        (∑ r ∈ Finset.range (n - (i + 1)), ∑ k ∈ Finset.range (j - 1), (lrCount T r k : ℤ)) +
        ∑ r ∈ Finset.range (n - (i + 1)), (lrCount T r (j - 1) : ℤ) := by
      conv_lhs => rw [hj1]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_range_succ _ _
    have hli : (∑ r ∈ Finset.range (n - i), (lrCount T r j : ℤ)) ≤
        ∑ r ∈ Finset.range (n - (i + 1)), (lrCount T r (j - 1) : ℤ) := by
      have heq : n - i = (n - (i + 1)) + 1 := by omega
      rw [heq]
      exact_mod_cast hlat_ineq (n - (i + 1)) j hj
    rw [h1, h2]
    linarith
  · -- h n 0 = 0
    simp [hiveOfLR]
  · -- HB = a
    intro r hr
    unfold hiveOfLR
    simp only [Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero, add_zero]
    have e1 : n - (n - 1 - r) = r + 1 := by omega
    have e2 : n - (n - r) = r := by omega
    rw [e1, e2, Finset.sum_range_succ]
    ring
  · -- VB = b
    intro k hk
    unfold hiveOfLR
    simp only [Nat.sub_zero]
    have h1 : (∑ r ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), (lrCount T r j : ℤ)) =
        (∑ r ∈ Finset.range n, ∑ j ∈ Finset.range k, (lrCount T r j : ℤ)) +
        ∑ r ∈ Finset.range n, (lrCount T r k : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_range_succ _ _
    rw [h1, hlr_col_sum k hk]
    ring
  · -- DB = c
    intro r hr
    unfold hiveOfLR
    have e1 : n - (n - 1 - r) = r + 1 := by omega
    have e2 : n - (n - r) = r := by omega
    rw [e1, e2, Finset.sum_range_succ, Finset.sum_range_succ]
    have hzero_prev : ∑ p ∈ Finset.range r, ∑ k ∈ Finset.range (r + 1), (lrCount T p k : ℤ) =
        ∑ p ∈ Finset.range r, ∑ k ∈ Finset.range r, (lrCount T p k : ℤ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_range_succ, hlr_zero_of_gt p r (Finset.mem_range.mp hp), Nat.cast_zero, add_zero]
    rw [hzero_prev, hlr_row_sum r hr]
    ring

/-- Recover an LR tableau `T` from a valid hive `h` with boundaries `(a, b, c)`. -/
private noncomputable def lrOfHive (n : ℕ) {a c : YoungDiagram} (h : ℕ → ℕ → ℤ) :
    Filling c a := fun x =>
  let r := x.val.1
  let col := x.val.2
  let k := (Finset.range c.card).filter (fun j =>
    (a.rowLen r : ℤ) + ∑ t ∈ Finset.range (j + 1), hiveMat n h r t > (col : ℤ))
  if hne : k.Nonempty then
    ⟨k.min' hne, Finset.mem_range.mp (Finset.mem_filter.mp (k.min'_mem hne)).1⟩
  else
    ⟨0, by
      have hmem : x.val ∈ c := (mem_cells _).mp (Finset.mem_sdiff.mp x.property).1
      exact Nat.pos_of_ne_zero (fun hc0 => by
        have := row_lt_card hmem; omega)⟩

private lemma lrOfHive_spec {n : ℕ} {a b c : YoungDiagram} {h : ℕ → ℕ → ℤ}
    (hac : a ≤ c) (hcard : a.card + b.card = c.card) (hn : c.card ≤ n)
    (hh : IsHive n h) (hb : HasHiveBdry n a b c h) :
    IsLittlewoodRichardsonTableau b (lrOfHive n (a := a) (c := c) h) ∧
    ∀ i j : ℕ, i + j ≤ n → hiveOfLR n (lrOfHive n (a := a) (c := c) h) i j = h i j := by
  have hmat := hiveMat_nonneg hh hb
  -- Prefix sum P(r, j) = a_r + sum_{t < j} hiveMat n h r t
  let P (r j : ℕ) : ℤ := (a.rowLen r : ℤ) + ∑ t ∈ Finset.range j, hiveMat n h r t
  have hP_mono : ∀ r < n, ∀ j1 j2, j1 ≤ j2 → j2 ≤ n → P r j1 ≤ P r j2 := by
    intro r hr j1 j2 h12 hj2
    dsimp only [P]
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h12)
      (fun t ht _ => hmat r hr t (by have := Finset.mem_range.mp ht; omega))
    linarith
  have hP_end : ∀ r < n, P r c.card = (c.rowLen r : ℤ) := by
    intro r hr
    dsimp only [P]
    have hsplit : ∑ t ∈ Finset.range c.card, hiveMat n h r t =
        ∑ t ∈ Finset.range n, hiveMat n h r t := by
      refine Finset.sum_subset (Finset.range_mono hn) fun t ht hnot => ?_
      have htn : t < n := Finset.mem_range.mp ht
      have htc : c.card ≤ t := by simp only [Finset.mem_range] at hnot; omega
      have hcol0 : ∑ p ∈ Finset.range n, hiveMat n h p t = 0 := by
        rw [hiveMat_col_sum hb htn, rowLen_eq_zero_of_card_le (by omega), Nat.cast_zero]
      have hle : hiveMat n h r t ≤ ∑ p ∈ Finset.range n, hiveMat n h p t :=
        Finset.single_le_sum (fun p hp => hmat p (Finset.mem_range.mp hp) t htn)
          (Finset.mem_range.mpr hr)
      linarith [hmat r hr t htn]
    rw [hsplit, hiveMat_row_sum hb hr]
    ring
  -- Characterization of lrOfHive: (lrOfHive h x).val = k <-> P r k <= col < P r (k+1)
  have hval_iff : ∀ (x : SkewBox c a) (k : ℕ), k < c.card →
      ((lrOfHive n (a := a) (c := c) h x).val = k ↔
        P x.val.1 k ≤ (x.val.2 : ℤ) ∧ (x.val.2 : ℤ) < P x.val.1 (k + 1)) := by
    intro x k hk
    have hmem_c : x.val ∈ c := (mem_cells _).mp (Finset.mem_sdiff.mp x.property).1
    have hrn : x.val.1 < n := lt_of_lt_of_le (row_lt_card hmem_c) hn
    have hcol_lt : (x.val.2 : ℤ) < P x.val.1 c.card := by
      rw [hP_end x.val.1 hrn]
      exact_mod_cast mem_iff_lt_rowLen.mp hmem_c
    have hcol_ge : P x.val.1 0 ≤ (x.val.2 : ℤ) := by
      simp only [P, Finset.range_zero, Finset.sum_empty, add_zero]
      by_contra hlt; push Not at hlt
      have : x.val.2 < a.rowLen x.val.1 := by exact_mod_cast hlt
      exact (Finset.mem_sdiff.mp x.property).2 ((mem_cells _).mpr (mem_iff_lt_rowLen.mpr this))
    let S := (Finset.range c.card).filter (fun j => P x.val.1 (j + 1) > (x.val.2 : ℤ))
    have hSne : S.Nonempty := by
      have hcpos : 0 < c.card := by omega
      refine ⟨c.card - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      rwa [show c.card - 1 + 1 = c.card by omega]
    have hlreq : (lrOfHive n (a := a) (c := c) h x).val = S.min' hSne := by
      simp [lrOfHive, S, P, hSne]
    rw [hlreq]
    constructor
    · intro hmin
      have hmem := S.min'_mem hSne
      rw [hmin] at hmem
      have hgt : (x.val.2 : ℤ) < P x.val.1 (k + 1) := (Finset.mem_filter.mp hmem).2
      refine ⟨?_, hgt⟩
      cases k with
      | zero => exact hcol_ge
      | succ k' =>
        by_contra hlt; push Not at hlt
        have hk'_mem : k' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩
        have := S.min'_le k' hk'_mem
        omega
    · rintro ⟨hle, hgt⟩
      have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hgt⟩
      have hle_min : S.min' hSne ≤ k := S.min'_le k hk_mem
      have hge_min : k ≤ S.min' hSne := by
        by_contra hlt; push Not at hlt
        have hmin_gt : (x.val.2 : ℤ) < P x.val.1 (S.min' hSne + 1) :=
          (Finset.mem_filter.mp (S.min'_mem hSne)).2
        have hpm := hP_mono x.val.1 hrn (S.min' hSne + 1) k (by omega) (by omega)
        linarith
      omega
  -- Count of k in row r of lrOfHive equals hiveMat n h r k!
  have hcount : ∀ r < n, ∀ k < n,
      (lrCount (lrOfHive n (a := a) (c := c) h) r k : ℤ) = hiveMat n h r k := by
    intro r hr k hk
    by_cases hkc : k < c.card
    · have hbij : lrCount (lrOfHive n (a := a) (c := c) h) r k =
          (Finset.Ico (P r k).toNat (P r (k + 1)).toNat).card := by
        have hPk0 : 0 ≤ P r k := le_trans (Nat.cast_nonneg _) (hP_mono r hr 0 k (Nat.zero_le _) (by omega))
        have hPk1 : 0 ≤ P r (k + 1) := le_trans hPk0 (hP_mono r hr k (k + 1) (Nat.le_succ k) (by omega))
        have hPkc : P r (k + 1) ≤ (c.rowLen r : ℤ) := by
          rw [← hP_end r hr]; exact hP_mono r hr (k + 1) c.card (by omega) hn
        have hPka : (a.rowLen r : ℤ) ≤ P r k := by
          have := hP_mono r hr 0 k (Nat.zero_le _) (by omega)
          simpa [P] using this
        refine Finset.card_bij (fun x _ => x.val.2) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxr, hxval⟩ := (Finset.mem_filter.mp hx).2
          have ⟨h1, h2⟩ := (hval_iff x k hkc).mp hxval
          rw [hxr] at h1 h2
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro x hx y hy hxy
          exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp hx).2.1.trans
            (Finset.mem_filter.mp hy).2.1.symm) hxy)
        · intro col hcol_mem
          rcases Finset.mem_Ico.mp hcol_mem with ⟨hc1, hc2⟩
          have hm1 : (r, col) ∈ c.cells := (mem_cells _).mpr (mem_iff_lt_rowLen.mpr (by omega))
          have hm2 : (r, col) ∉ a.cells := fun hm => by
            have := mem_iff_lt_rowLen.mp ((mem_cells _).mp hm)
            omega
          let x : SkewBox c a := ⟨(r, col), Finset.mem_sdiff.mpr ⟨hm1, hm2⟩⟩
          have hxval : (lrOfHive n (a := a) (c := c) h x).val = k :=
            (hval_iff x k hkc).mpr ⟨by dsimp [x]; omega, by dsimp [x]; omega⟩
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hxval⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
      have hPk0 : 0 ≤ P r k := le_trans (Nat.cast_nonneg _) (hP_mono r hr 0 k (Nat.zero_le _) (by omega))
      have hdiff : P r (k + 1) - P r k = hiveMat n h r k := by
        dsimp only [P]; rw [Finset.sum_range_succ]; ring
      have hnn := hmat r hr k hk
      omega
    · have h0_lhs : lrCount (lrOfHive n (a := a) (c := c) h) r k = 0 := by
        unfold lrCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ ⟨_, hx⟩
        have := (lrOfHive n (a := a) (c := c) h x).isLt
        omega
      have hcol0 : ∑ p ∈ Finset.range n, hiveMat n h p k = 0 := by
        rw [hiveMat_col_sum hb hk, rowLen_eq_zero_of_card_le (by omega), Nat.cast_zero]
      have hle : hiveMat n h r k ≤ ∑ p ∈ Finset.range n, hiveMat n h p k :=
        Finset.single_le_sum (fun p hp => hmat p (Finset.mem_range.mp hp) k hk)
          (Finset.mem_range.mpr hr)
      have h0_rhs : hiveMat n h r k = 0 := by linarith [hmat r hr k hk]
      rw [h0_lhs, h0_rhs, Nat.cast_zero]
  -- Now verify IsLittlewoodRichardsonTableau and hiveOfLR = h!
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- Weakly increasing in rows
    intro x y hxy hlt
    have hx := (hval_iff x (lrOfHive n h x).val (lrOfHive n h x).isLt).mp rfl
    have hy := (hval_iff y (lrOfHive n h y).val (lrOfHive n h y).isLt).mp rfl
    rw [hxy] at hx
    have hrn : y.val.1 < n := lt_of_lt_of_le (row_lt_card ((mem_cells _).mp (Finset.mem_sdiff.mp y.property).1)) hn
    by_contra hgt
    have hlt_val : (lrOfHive n h y).val + 1 ≤ (lrOfHive n h x).val := by
      have := Fin.lt_def.mp (lt_of_not_ge hgt); omega
    have hpm := hP_mono y.val.1 hrn ((lrOfHive n h y).val + 1) (lrOfHive n h x).val hlt_val
      (le_of_lt (lt_of_lt_of_le (lrOfHive n h x).isLt hn))
    omega
  · -- Strictly increasing in columns (from Hive H-II!)
    intro x y hcol_eq hrow_lt
    have hx := (hval_iff x (lrOfHive n h x).val (lrOfHive n h x).isLt).mp rfl
    have hy := (hval_iff y (lrOfHive n h y).val (lrOfHive n h y).isLt).mp rfl
    have hy_rn : y.val.1 < n := lt_of_lt_of_le (row_lt_card ((mem_cells _).mp (Finset.mem_sdiff.mp y.property).1)) hn
    -- Show P (r + 1) (j + 1) <= P r j for all r + 1 < n and j + 1 <= n via H-II!
    have hP_step : ∀ r j, r + 1 < n → j + 1 ≤ n → P (r + 1) (j + 1) ≤ P r j := by
      intro r j hr1 hj1
      by_cases hjr : j ≤ r
      · have h2 := hh.2.1 (n - 1 - r) j (by omega) (by omega)
        have h_eq1 := hive_eq_sum_hiveMat hb (i := n - 1 - r) (j := j + 1) (by omega)
        have h_eq2 := hive_eq_sum_hiveMat hb (i := n - 1 - r) (j := j) (by omega)
        have h_eq3 := hive_eq_sum_hiveMat hb (i := n - 1 - r - 1) (j := j + 1) (by omega)
        have h_eq4 := hive_eq_sum_hiveMat hb (i := n - 1 - r + 1) (j := j) (by omega)
        have e1 : n - (n - 1 - r) = r + 1 := by omega
        have e2 : n - (n - 1 - r - 1) = r + 2 := by omega
        have e3 : n - (n - 1 - r + 1) = r := by omega
        rw [e1] at h_eq1 h_eq2
        rw [e2] at h_eq3
        rw [e3] at h_eq4
        rw [Finset.sum_range_succ (f := fun p => ∑ k ∈ Finset.range (j + 1), hiveMat n h p k)] at h_eq1 h_eq3
        rw [Finset.sum_range_succ (f := fun p => (a.rowLen p : ℤ))] at h_eq1 h_eq3 h_eq2
        rw [Finset.sum_range_succ (f := fun p => ∑ k ∈ Finset.range j, hiveMat n h p k)] at h_eq2
        rw [Finset.sum_range_succ (f := fun p => ∑ k ∈ Finset.range (j + 1), hiveMat n h p k)] at h_eq3
        rw [Finset.sum_range_succ (f := fun p => (a.rowLen p : ℤ))] at h_eq3
        dsimp only [P]
        linarith
      · -- j > r: P r j = P r (r + 1) = c_r >= c_{r+1} >= P (r+1) (j+1)
        have hPr : P r j = (c.rowLen r : ℤ) := by
          dsimp only [P]
          have hsub : ∑ t ∈ Finset.range j, hiveMat n h r t = ∑ t ∈ Finset.range n, hiveMat n h r t := by
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun t _ hnot => ?_
            have htj : j ≤ t := by simp only [Finset.mem_range] at hnot; omega
            simp [hiveMat, show ¬ t < r by omega, show t ≠ r by omega]
          rw [hsub, hiveMat_row_sum hb (by omega)]; ring
        have hPr1 : P (r + 1) (j + 1) ≤ (c.rowLen (r + 1) : ℤ) := by
          dsimp only [P]
          have hle : ∑ t ∈ Finset.range (j + 1), hiveMat n h (r + 1) t ≤
              ∑ t ∈ Finset.range n, hiveMat n h (r + 1) t :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj1)
              (fun t ht _ => hmat (r + 1) hr1 t (Finset.mem_range.mp ht))
          rw [hiveMat_row_sum hb hr1] at hle
          linarith
        have hc_anti : (c.rowLen (r + 1) : ℤ) ≤ (c.rowLen r : ℤ) := by
          exact_mod_cast c.rowLen_anti r (r + 1) (Nat.le_succ r)
        linarith
    -- By induction on row difference, P y.1 (j + 1) <= P x.1 j (even stronger: P (x.1 + 1) (j + 1) <= P x.1 j and P y.1 (j+1) <= P (x.1 + 1) (j+1))
    have hP_anti_row : ∀ r1 r2 j, r1 ≤ r2 → r2 < n → j ≤ n → P r2 j ≤ P r1 j := by
      intro r1 r2 j h12 hr2 hjn
      induction h12 with
      | refl => exact le_rfl
      | @step m hm ih =>
        have hm1 : m + 1 < n := hr2
        have hstep1 : P (m + 1) j ≤ P m j := by
          cases j with
          | zero =>
            simp only [P, Finset.range_zero, Finset.sum_empty, add_zero]
            exact_mod_cast a.rowLen_anti m (m + 1) (Nat.le_succ m)
          | succ j' =>
            exact (hP_step m j' hm1 hjn).trans (hP_mono m (by omega) j' (j' + 1) (Nat.le_succ _) hjn)
        exact hstep1.trans (ih (by omega))
    by_contra hle
    have hle_val : (lrOfHive n h y).val ≤ (lrOfHive n h x).val := Fin.le_def.mp (le_of_not_gt hle)
    have h1 : P y.val.1 ((lrOfHive n h y).val + 1) ≤ P (x.val.1 + 1) ((lrOfHive n h y).val + 1) :=
      hP_anti_row (x.val.1 + 1) y.val.1 ((lrOfHive n h y).val + 1) hrow_lt hy_rn
        (by have := (lrOfHive n h y).isLt; omega)
    have h2 : P (x.val.1 + 1) ((lrOfHive n h y).val + 1) ≤ P x.val.1 (lrOfHive n h y).val :=
      hP_step x.val.1 (lrOfHive n h y).val (by omega) (by have := (lrOfHive n h y).isLt; omega)
    have h3 : P x.val.1 (lrOfHive n h y).val ≤ P x.val.1 (lrOfHive n h x).val :=
      hP_mono x.val.1 (by omega) _ _ hle_val (by have := (lrOfHive n h x).isLt; omega)
    rw [hcol_eq] at hx
    omega
  · -- Content = b
    intro i
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun x : SkewBox c a => lrOfHive n (a := a) (c := c) h x = i)
      (t := Finset.range n) (f := fun x => x.val.1) (by
        intro x _
        exact Finset.mem_range.mpr (lt_of_lt_of_le
          (row_lt_card ((mem_cells _).mp (Finset.mem_sdiff.mp x.property).1)) hn))
    rw [hfib]
    have hZ : (∑ r ∈ Finset.range n,
        (((Finset.univ.filter fun x : SkewBox c a => lrOfHive n (a := a) (c := c) h x = i).filter
          fun x => x.val.1 = r).card : ℤ)) = (b.rowLen i.val : ℤ) := by
      rw [← hiveMat_col_sum hb (lt_of_lt_of_le i.isLt hn)]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [← hcount r (Finset.mem_range.mp hr) i.val (lt_of_lt_of_le i.isLt hn)]
      refine congrArg (Nat.cast (R := ℤ)) (congrArg Finset.card ?_)
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      tauto
    exact_mod_cast hZ
  · -- Lattice word condition (from Hive H-III!)
    intro last k hk
    let T := lrOfHive n (a := a) (c := c) h
    have hR_lt : last.val.1 < n := lt_of_lt_of_le
      (row_lt_card ((mem_cells _).mp (Finset.mem_sdiff.mp last.property).1)) hn
    -- Upper bound prefixCount T last (k+1) <= sum_{r <= last.1} lrCount T r (k+1)
    have hub : prefixCount T last (k + 1) ≤ ∑ r ∈ Finset.range (last.val.1 + 1), lrCount T r (k + 1) := by
      unfold prefixCount
      have hsub : (Finset.univ.filter fun x : SkewBox c a =>
          inReadingPrefix x.val last.val ∧ (T x).val = k + 1) ⊆
          (Finset.univ.filter fun x : SkewBox c a => x.val.1 ≤ last.val.1 ∧ (T x).val = k + 1) := by
        intro x hx
        obtain ⟨hpre, hval⟩ := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hval⟩
        rcases hpre with hlt | ⟨heq, _⟩ <;> omega
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun x : SkewBox c a => x.val.1 ≤ last.val.1 ∧ (T x).val = k + 1)
        (t := Finset.range (last.val.1 + 1)) (f := fun x => x.val.1)
        (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2.1))]
      refine le_of_eq (Finset.sum_congr rfl fun r hr => ?_)
      unfold lrCount; congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hrr : r ≤ last.val.1 := by have := Finset.mem_range.mp hr; omega
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ hrr, h2⟩, h1⟩
    -- Lower bound sum_{r < last.1} lrCount T r k <= prefixCount T last k
    have hlb : ∑ r ∈ Finset.range last.val.1, lrCount T r k ≤ prefixCount T last k := by
      unfold prefixCount
      have hsub : (Finset.univ.filter fun x : SkewBox c a => x.val.1 < last.val.1 ∧ (T x).val = k) ⊆
          (Finset.univ.filter fun x : SkewBox c a => inReadingPrefix x.val last.val ∧ (T x).val = k) := by
        intro x hx
        obtain ⟨hlt, hval⟩ := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hlt, hval⟩
      refine le_trans ?_ (Finset.card_le_card hsub)
      rw [Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun x : SkewBox c a => x.val.1 < last.val.1 ∧ (T x).val = k)
        (t := Finset.range last.val.1) (f := fun x => x.val.1)
        (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.1)]
      refine le_of_eq (Finset.sum_congr rfl fun r hr => ?_)
      unfold lrCount; congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hrr : r < last.val.1 := Finset.mem_range.mp hr
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ hrr, h2⟩, h1⟩
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    -- Middle inequality from Hive H-III: sum_{r <= R} hiveMat r (k+1) <= sum_{r < R} hiveMat r k!
    have hmidZ : (∑ r ∈ Finset.range (last.val.1 + 1), (lrCount T r (k + 1) : ℤ)) ≤
        ∑ r ∈ Finset.range last.val.1, (lrCount T r k : ℤ) := by
      have hk1n : k + 1 < n := lt_of_lt_of_le hk hn
      have hL : (∑ r ∈ Finset.range (last.val.1 + 1), (lrCount T r (k + 1) : ℤ)) =
          ∑ r ∈ Finset.range (last.val.1 + 1), hiveMat n h r (k + 1) :=
        Finset.sum_congr rfl fun r hr => hcount r (by have := Finset.mem_range.mp hr; omega) (k + 1) hk1n
      have hR : (∑ r ∈ Finset.range last.val.1, (lrCount T r k : ℤ)) =
          ∑ r ∈ Finset.range last.val.1, hiveMat n h r k :=
        Finset.sum_congr rfl fun r hr => hcount r (by have := Finset.mem_range.mp hr; omega) k (by omega)
      rw [hL, hR]
      by_cases hkr : k + 1 ≤ last.val.1
      · have h3 := hh.2.2 (n - 1 - last.val.1) (k + 1) (by omega) (by omega)
        have e1 := hive_eq_sum_hiveMat hb (i := n - 1 - last.val.1 + 1) (j := k + 1) (by omega)
        have e2 := hive_eq_sum_hiveMat hb (i := n - 1 - last.val.1) (j := k + 1) (by omega)
        have e3 := hive_eq_sum_hiveMat hb (i := n - 1 - last.val.1 + 1) (j := k) (by omega)
        have e4 := hive_eq_sum_hiveMat hb (i := n - 1 - last.val.1) (j := k + 2) (by omega)
        have s1 : n - (n - 1 - last.val.1 + 1) = last.val.1 := by omega
        have s2 : n - (n - 1 - last.val.1) = last.val.1 + 1 := by omega
        rw [s1] at e1 e3
        rw [s2] at e2 e4
        have hd1 : (∑ r ∈ Finset.range last.val.1, ∑ j ∈ Finset.range (k + 1), hiveMat n h r j) -
            (∑ r ∈ Finset.range last.val.1, ∑ j ∈ Finset.range k, hiveMat n h r j) =
            ∑ r ∈ Finset.range last.val.1, hiveMat n h r k := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_range_succ]; ring
        have hd2 : (∑ r ∈ Finset.range (last.val.1 + 1), ∑ j ∈ Finset.range (k + 2), hiveMat n h r j) -
            (∑ r ∈ Finset.range (last.val.1 + 1), ∑ j ∈ Finset.range (k + 1), hiveMat n h r j) =
            ∑ r ∈ Finset.range (last.val.1 + 1), hiveMat n h r (k + 1) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_range_succ]; ring
        have hsubk : k + 1 - 1 = k := by omega
        rw [hsubk] at h3
        linarith
      · -- k + 1 > last.val.1: every r <= last.val.1 has r < k + 1, so hiveMat r (k + 1) = 0!
        have h0 : ∑ r ∈ Finset.range (last.val.1 + 1), hiveMat n h r (k + 1) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hrr := Finset.mem_range.mp hr
          simp [hiveMat, show ¬ k + 1 < r by omega, show k + 1 ≠ r by omega]
        rw [h0]
        exact Finset.sum_nonneg fun r hr => hmat r (by have := Finset.mem_range.mp hr; omega) k (by omega)
    have hmid : ∑ r ∈ Finset.range (last.val.1 + 1), lrCount T r (k + 1) ≤
        ∑ r ∈ Finset.range last.val.1, lrCount T r k := by exact_mod_cast hmidZ
    exact hub.trans (hmid.trans hlb)
  · -- hiveOfLR (lrOfHive h) = h on Delta n
    intro i j hij
    rw [hive_eq_sum_hiveMat hb hij]
    unfold hiveOfLR
    congr 1
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun k hk => ?_
    exact hcount r (by have := Finset.mem_range.mp hr; omega) k (by have := Finset.mem_range.mp hk; omega)

private lemma lrOfHive_hiveOfLR {n : ℕ} {a b c : YoungDiagram} {T : Filling c a}
    (hac : a ≤ c) (hcard : a.card + b.card = c.card) (hn : c.card ≤ n)
    (hT : IsLittlewoodRichardsonTableau b T) :
    lrOfHive n (a := a) (c := c) (hiveOfLR n T) = T := by
  have ⟨hh, hb⟩ := hiveOfLR_spec hac hcard hn hT
  have hmat_eq : ∀ r < n, ∀ k < n, hiveMat n (hiveOfLR n T) r k = (lrCount T r k : ℤ) := by
    intro r hr k hk
    have hlab := label_le_row hT
    unfold hiveMat
    split_ifs with hkr heq
    · unfold hiveOfLR
      have e1 : n - (n - 1 - r) = r + 1 := by omega
      have e2 : n - (n - r) = r := by omega
      rw [e1, e2]
      have hdiff (m : ℕ) : (∑ p ∈ Finset.range m, ∑ j ∈ Finset.range (k + 1), (lrCount T p j : ℤ)) -
          (∑ p ∈ Finset.range m, ∑ j ∈ Finset.range k, (lrCount T p j : ℤ)) =
          ∑ p ∈ Finset.range m, (lrCount T p k : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_range_succ]; ring
      have hd1 := hdiff (r + 1)
      have hd2 := hdiff r
      rw [Finset.sum_range_succ (f := fun p => (lrCount T p k : ℤ))] at hd1
      rw [Finset.sum_range_succ (f := fun p => (a.rowLen p : ℤ))]
      linarith
    · subst k
      unfold hiveOfLR
      have e1 : n - (n - 1 - r) = r + 1 := by omega
      rw [e1]
      have hdiff : (∑ p ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1), (lrCount T p j : ℤ)) -
          (∑ p ∈ Finset.range (r + 1), ∑ j ∈ Finset.range r, (lrCount T p j : ℤ)) =
          ∑ p ∈ Finset.range (r + 1), (lrCount T p r : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_range_succ]; ring
      rw [Finset.sum_range_succ (f := fun p => (lrCount T p r : ℤ))] at hdiff
      have hzero : ∑ p ∈ Finset.range r, (lrCount T p r : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have h0 : lrCount T p r = 0 := by
          unfold lrCount
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x _ ⟨hx1, hx2⟩
          have := hlab r x hx2
          have := Finset.mem_range.mp hp
          omega
        simp [h0]
      rw [hzero, zero_add] at hdiff
      linarith
    · have h0 : lrCount T r k = 0 := by
        unfold lrCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ ⟨hx1, hx2⟩
        have := hlab k x hx2
        omega
      simp [h0]
  -- Now compare on each x : SkewBox c a using row monotonicity of T
  funext x
  apply Fin.ext
  have hmem_c : x.val ∈ c := (mem_cells _).mp (Finset.mem_sdiff.mp x.property).1
  have hrn : x.val.1 < n := lt_of_lt_of_le (row_lt_card hmem_c) hn
  have hTx_lt : (T x).val < c.card := (T x).isLt
  -- For any j <= c.card, a_r + sum_{t < j} lrCount T r t = |{col < c_r : col < a_r or T(r,col) < j}|
  -- Since T is weakly increasing along row r, (T x).val = k <-> P r k <= x.2 < P r (k+1)!
  let P (j : ℕ) : ℤ := (a.rowLen x.val.1 : ℤ) + ∑ t ∈ Finset.range j, hiveMat n (hiveOfLR n T) x.val.1 t
  have hP_card : ∀ j ≤ c.card, P j =
      ((a.rowLen x.val.1 + (Finset.univ.filter fun y : SkewBox c a =>
        y.val.1 = x.val.1 ∧ (T y).val < j).card : ℕ) : ℤ) := by
    intro j hj
    dsimp only [P]
    have hsum : ∑ t ∈ Finset.range j, hiveMat n (hiveOfLR n T) x.val.1 t =
        ∑ t ∈ Finset.range j, (lrCount T x.val.1 t : ℤ) :=
      Finset.sum_congr rfl fun t ht => hmat_eq x.val.1 hrn t (by have := Finset.mem_range.mp ht; omega)
    rw [hsum]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun y : SkewBox c a => y.val.1 = x.val.1 ∧ (T y).val < j)
      (t := Finset.range j) (f := fun y => (T y).val)
      (fun y hy => Finset.mem_range.mpr (Finset.mem_filter.mp hy).2.2)
    have hnat : ∑ t ∈ Finset.range j, lrCount T x.val.1 t =
        (Finset.univ.filter fun y : SkewBox c a => y.val.1 = x.val.1 ∧ (T y).val < j).card := by
      rw [hfib]
      refine Finset.sum_congr rfl fun t ht => ?_
      unfold lrCount; congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have htlt := Finset.mem_range.mp ht
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ htlt⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    push_cast
    rw [← hnat]
    push_cast; rfl
  have hle_P : P (T x).val ≤ (x.val.2 : ℤ) := by
    rw [hP_card (T x).val (le_of_lt hTx_lt)]
    have hsub : Finset.range (a.rowLen x.val.1) ∪
        (Finset.univ.filter fun y : SkewBox c a => y.val.1 = x.val.1 ∧ (T y).val < (T x).val).image
          (fun y => y.val.2) ⊆ Finset.range x.val.2 := by
      intro col hcol_mem
      rcases Finset.mem_union.mp hcol_mem with h1 | h2
      · have hlt := Finset.mem_range.mp h1
        have hge : a.rowLen x.val.1 ≤ x.val.2 := by
          by_contra hc; push Not at hc
          exact (Finset.mem_sdiff.mp x.property).2 ((mem_cells _).mpr (mem_iff_lt_rowLen.mpr hc))
        exact Finset.mem_range.mpr (lt_of_lt_of_le hlt hge)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨hy1, hy2⟩ := (Finset.mem_filter.mp hy).2
        refine Finset.mem_range.mpr ?_
        by_contra hge; push Not at hge
        rcases Nat.eq_or_lt_of_le hge with heq | hlt
        · have hyx : y = x := Subtype.ext (Prod.ext hy1 heq.symm)
          rw [hyx] at hy2; omega
        · have := Fin.le_def.mp (hT.1 x y hy1.symm hlt)
          omega
    have hdisj : Disjoint (Finset.range (a.rowLen x.val.1))
        ((Finset.univ.filter fun y : SkewBox c a => y.val.1 = x.val.1 ∧ (T y).val < (T x).val).image
          (fun y => y.val.2)) := by
      rw [Finset.disjoint_left]
      intro col h1 h2
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
      have hy1 := (Finset.mem_filter.mp hy).2.1
      have hlt := Finset.mem_range.mp h1
      rw [← hy1] at hlt
      exact (Finset.mem_sdiff.mp y.property).2 ((mem_cells _).mpr (mem_iff_lt_rowLen.mpr hlt))
    have hinj : Set.InjOn (fun y : SkewBox c a => y.val.2)
        (Finset.univ.filter fun y : SkewBox c a => y.val.1 = x.val.1 ∧ (T y).val < (T x).val) := by
      intro y1 hy1 y2 hy2 hyeq
      exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp hy1).2.1.trans
        (Finset.mem_filter.mp hy2).2.1.symm) hyeq)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range, Finset.card_range,
      Finset.card_image_of_injOn hinj] at hc
    exact_mod_cast hc
  have hlt_P : (x.val.2 : ℤ) < P ((T x).val + 1) := by
    rw [hP_card ((T x).val + 1) hTx_lt]
    have hsub : Finset.range (x.val.2 + 1) ⊆ Finset.range (a.rowLen x.val.1) ∪
        (Finset.univ.filter fun y : SkewBox c a => y.val.1 = x.val.1 ∧ (T y).val < (T x).val + 1).image
          (fun y => y.val.2) := by
      intro col hcol_mem
      have hcol_le : col ≤ x.val.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hcol_mem)
      by_cases ha : col < a.rowLen x.val.1
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr ha)
      · refine Finset.mem_union_right _ ?_
        have hmc : (x.val.1, col) ∈ c := c.up_left_mem le_rfl hcol_le hmem_c
        have hma : (x.val.1, col) ∉ a.cells := fun hm =>
          ha (mem_iff_lt_rowLen.mp ((mem_cells _).mp hm))
        let y : SkewBox c a := ⟨(x.val.1, col), Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr hmc, hma⟩⟩
        have hy_le : (T y).val ≤ (T x).val := by
          rcases Nat.eq_or_lt_of_le hcol_le with heq | hlt
          · have hyx : y = x := Subtype.ext (Prod.ext rfl heq)
            rw [hyx]
          · exact Fin.le_def.mp (hT.1 y x rfl hlt)
        exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, by omega⟩, rfl⟩
    have hc := Finset.card_le_card hsub
    have hcr : (Finset.range (a.rowLen x.val.1) ∪
        (Finset.univ.filter fun y : SkewBox c a => y.val.1 = x.val.1 ∧ (T y).val < (T x).val + 1).image
          (fun y => y.val.2)).card ≤
        a.rowLen x.val.1 +
          (Finset.univ.filter fun y : SkewBox c a => y.val.1 = x.val.1 ∧ (T y).val < (T x).val + 1).card := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_range]
      exact Nat.add_le_add_left Finset.card_image_le _
    rw [Finset.card_range] at hc
    have : x.val.2 < a.rowLen x.val.1 +
        (Finset.univ.filter fun y : SkewBox c a => y.val.1 = x.val.1 ∧ (T y).val < (T x).val + 1).card := by
      omega
    exact_mod_cast this
  -- Use the characterization of lrOfHive (which picks the minimal j with P(j+1) > x.2)
  let S := (Finset.range c.card).filter (fun j => P (j + 1) > (x.val.2 : ℤ))
  have hmemS : (T x).val ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hTx_lt, hlt_P⟩
  have hSne : S.Nonempty := ⟨(T x).val, hmemS⟩
  have hlreq : (lrOfHive n (a := a) (c := c) (hiveOfLR n T) x).val = S.min' hSne := by
    simp [lrOfHive, S, P, hSne]
  rw [hlreq]
  have hle_m : S.min' hSne ≤ (T x).val := S.min'_le _ hmemS
  have hge_m : (T x).val ≤ S.min' hSne := by
    by_contra hlt; push Not at hlt
    have hm_gt : (x.val.2 : ℤ) < P (S.min' hSne + 1) := (Finset.mem_filter.mp (S.min'_mem hSne)).2
    have hP_le : P (S.min' hSne + 1) ≤ P (T x).val := by
      dsimp only [P]
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : S.min' hSne + 1 ≤ (T x).val))
        (fun t ht _ => hiveMat_nonneg hh hb x.val.1 hrn t (by have := Finset.mem_range.mp ht; omega))
      linarith
    linarith
  omega

/-- The finite set of integer hives on `Delta n` with boundaries `(a, b, c)`. -/
private noncomputable def hiveSet (n : ℕ) (a b c : YoungDiagram) :
    Finset (Delta n → Fin (c.card + 1)) :=
  Finset.univ.filter fun f =>
    IsHive n (extDelta n (fun p => ((f p).val : ℤ))) ∧
    HasHiveBdry n a b c (extDelta n (fun p => ((f p).val : ℤ)))

private lemma lr_eq_card_hiveSet {n : ℕ} {a b c : YoungDiagram}
    (hac : a ≤ c) (hcard : a.card + b.card = c.card) (hn : c.card ≤ n) :
    lr a b c = (hiveSet n a b c).card := by
  unfold lr
  rw [if_pos ⟨hac, hcard⟩]
  refine Finset.card_bij (fun T hT =>
      fun p => ⟨(hiveOfLR n T p.val.1.val p.val.2.val).toNat, by
        have ⟨hh, hb⟩ := hiveOfLR_spec hac hcard hn (Finset.mem_filter.mp hT).2
        have hbd := hive_bounds hh hb hn hac p.val.1.val p.val.2.val p.property
        omega⟩) ?_ ?_ ?_
  · intro T hT
    have ⟨hh, hb⟩ := hiveOfLR_spec hac hcard hn (Finset.mem_filter.mp hT).2
    have hbd := hive_bounds hh hb hn hac
    have hfn : ∀ i j, i + j ≤ n →
        extDelta n (fun p => (((hiveOfLR n T p.val.1.val p.val.2.val).toNat : ℕ) : ℤ)) i j =
          hiveOfLR n T i j := by
      intro i j hij
      rw [extDelta_apply _ hij]
      exact Int.toNat_of_nonneg (hbd i j hij).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      rw [hfn _ _ (by omega), hfn _ _ (by omega), hfn _ _ (by omega), hfn _ _ (by omega)]
      exact hh.1 i j hij
    · intro i j hi hij
      rw [hfn _ _ (by omega), hfn _ _ (by omega), hfn _ _ (by omega), hfn _ _ (by omega)]
      exact hh.2.1 i j hi hij
    · intro i j hj hij
      rw [hfn _ _ (by omega), hfn _ _ (by omega), hfn _ _ (by omega), hfn _ _ (by omega)]
      exact hh.2.2 i j hj hij
    · rw [hfn n 0 (by omega)]; exact hb.1
    · intro r hr; rw [hfn _ _ (by omega), hfn _ _ (by omega)]; exact hb.2.1 r hr
    · intro k hk; rw [hfn _ _ (by omega), hfn _ _ (by omega)]; exact hb.2.2.1 k hk
    · intro r hr; rw [hfn _ _ (by omega), hfn _ _ (by omega)]; exact hb.2.2.2 r hr
  · intro T1 hT1 T2 hT2 heq
    have ⟨hh1, hb1⟩ := hiveOfLR_spec hac hcard hn (Finset.mem_filter.mp hT1).2
    have ⟨hh2, hb2⟩ := hiveOfLR_spec hac hcard hn (Finset.mem_filter.mp hT2).2
    have hbd1 := hive_bounds hh1 hb1 hn hac
    have hbd2 := hive_bounds hh2 hb2 hn hac
    have hagree : ∀ i j, i + j ≤ n → hiveOfLR n T1 i j = hiveOfLR n T2 i j := by
      intro i j hij
      have h1 := congrArg Fin.val (congrFun heq ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hij⟩)
      dsimp only at h1
      have := (hbd1 i j hij).1
      have := (hbd2 i j hij).1
      omega
    have hlr1 := lrOfHive_hiveOfLR hac hcard hn (Finset.mem_filter.mp hT1).2
    have hlr2 := lrOfHive_hiveOfLR hac hcard hn (Finset.mem_filter.mp hT2).2
    rw [← hlr1, ← hlr2]
    -- lrOfHive only depends on hiveMat which only depends on hive values inside Delta n
    funext x
    have hmem_c : x.val ∈ c := (mem_cells _).mp (Finset.mem_sdiff.mp x.property).1
    have hrn : x.val.1 < n := lt_of_lt_of_le (row_lt_card hmem_c) hn
    have hmeq : ∀ t < c.card, hiveMat n (hiveOfLR n T1) x.val.1 t =
        hiveMat n (hiveOfLR n T2) x.val.1 t := by
      intro t ht
      unfold hiveMat
      split_ifs with htr hte
      · rw [hagree _ _ (by omega), hagree _ _ (by omega), hagree _ _ (by omega), hagree _ _ (by omega)]
      · rw [hagree _ _ (by omega), hagree _ _ (by omega)]
      · rfl
    simp only [lrOfHive]
    have hfilt : ((Finset.range c.card).filter fun j =>
        (a.rowLen x.val.1 : ℤ) + ∑ t ∈ Finset.range (j + 1), hiveMat n (hiveOfLR n T1) x.val.1 t > (x.val.2 : ℤ)) =
        (Finset.range c.card).filter fun j =>
        (a.rowLen x.val.1 : ℤ) + ∑ t ∈ Finset.range (j + 1), hiveMat n (hiveOfLR n T2) x.val.1 t > (x.val.2 : ℤ) := by
      refine Finset.filter_congr fun j hj => ?_
      have hjc := Finset.mem_range.mp hj
      have hs : ∑ t ∈ Finset.range (j + 1), hiveMat n (hiveOfLR n T1) x.val.1 t =
          ∑ t ∈ Finset.range (j + 1), hiveMat n (hiveOfLR n T2) x.val.1 t :=
        Finset.sum_congr rfl fun t ht => hmeq t (by have := Finset.mem_range.mp ht; omega)
      rw [hs]
    simp only [hfilt]
  · intro f hf
    obtain ⟨hh, hb⟩ := (Finset.mem_filter.mp hf).2
    let hfun : ℕ → ℕ → ℤ := extDelta n (fun p => ((f p).val : ℤ))
    obtain ⟨hT, hinv⟩ := lrOfHive_spec hac hcard hn hh hb
    refine ⟨lrOfHive n (a := a) (c := c) hfun, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩, ?_⟩
    funext p
    apply Fin.ext
    dsimp only
    rw [hinv p.val.1.val p.val.2.val p.property]
    simp [hfun, extDelta_apply _ p.property]

/-! ### Section 3: Skeps, Octahedron Recurrence, Wavefront Propagation, and `SkepCommutative` -/

private def cornerPt (n k : ℕ) : ℕ × ℕ :=
  if k ≤ n then (n - k, 0) else (0, k - n)

private def IsSkep (n : ℕ) (g : ℕ → ℕ → ℤ) : Prop :=
  (∀ i j : ℕ, i + j + 3 ≤ n → g i j - g (i + 1) (j + 1) ≤ g (i + 1) j - g (i + 2) (j + 1)) ∧
  (∀ i j : ℕ, i + j + 3 ≤ n → g i j - g (i + 1) (j + 1) ≤ g i (j + 1) - g (i + 1) (j + 2)) ∧
  (∀ i j : ℕ, 2 ≤ j → i + j ≤ n → g i j - g (i + 1) (j - 1) ≤ g i (j - 1) - g (i + 1) (j - 2)) ∧
  (∀ i j : ℕ, 1 ≤ j → i + j + 1 ≤ n → g i j - g (i + 1) (j - 1) ≤ g (i + 1) j - g (i + 2) (j - 1)) ∧
  (2 ≤ n → 0 ≤ g 0 0 - g 1 1)

private def skepPart1 (n : ℕ) (g : ℕ → ℕ → ℤ) (r : ℕ) : ℤ :=
  let p1 := cornerPt n (2 * r + 1)
  let p0 := cornerPt n (2 * r)
  g p1.1 p1.2 - g p0.1 p0.2

private def skepPart2 (n : ℕ) (g : ℕ → ℕ → ℤ) (r : ℕ) : ℤ :=
  let p2 := cornerPt n (2 * r + 2)
  let p1 := cornerPt n (2 * r + 1)
  g p2.1 p2.2 - g p1.1 p1.2

private def skepOuter (n : ℕ) (g : ℕ → ℕ → ℤ) (r : ℕ) : ℤ :=
  let p2 := cornerPt n (2 * r + 2)
  let p0 := cornerPt n (2 * r)
  g p2.1 p2.2 - g p0.1 p0.2

private def HasSkepBdry (n : ℕ) (a b c : YoungDiagram) (g : ℕ → ℕ → ℤ) : Prop :=
  g n 0 = 0 ∧
  (∀ r < n, skepPart1 n g r = (a.rowLen r : ℤ)) ∧
  (∀ r < n, skepPart2 n g r = (b.rowLen r : ℤ)) ∧
  (∀ r < n, g (n - 1 - r) (r + 1) - g (n - r) r = (c.rowLen r : ℤ))

private def InTet (n i j : ℕ) (t : ℤ) : Prop :=
  |t| ≤ ((n : ℤ) - (i : ℤ) - (j : ℤ)) ∧ ((i : ℤ) + (j : ℤ) + t + (n : ℤ)) % 2 = 0

private def octStep (prev2 prev1 : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  (if i = 0 ∧ j = 0 then prev1 1 0 + prev1 0 1
   else if j = 0 then prev1 (i - 1) 0 + prev1 (i + 1) 0
   else if i = 0 then prev1 0 (j - 1) + prev1 0 (j + 1)
   else max (prev1 (i - 1) j + prev1 (i + 1) j) (prev1 i (j - 1) + prev1 i (j + 1))) - prev2 i j

private def IsOct (n : ℕ) (H : ℕ → ℕ → ℤ → ℤ) : Prop :=
  ∀ (i j : ℕ) (t : ℤ), InTet n i j t → InTet n i j (t - 2) →
    H i j t + H i j (t - 2) =
      if i = 0 ∧ j = 0 then H 1 0 (t - 1) + H 0 1 (t - 1)
      else if j = 0 then H (i - 1) 0 (t - 1) + H (i + 1) 0 (t - 1)
      else if i = 0 then H 0 (j - 1) (t - 1) + H 0 (j + 1) (t - 1)
      else max (H (i - 1) j (t - 1) + H (i + 1) j (t - 1))
               (H i (j - 1) (t - 1) + H i (j + 1) (t - 1))

private def octFlip (H : ℕ → ℕ → ℤ → ℤ) : ℕ → ℕ → ℤ → ℤ :=
  fun i j t => H i j (-t)

private lemma isOct_flip {n : ℕ} {H : ℕ → ℕ → ℤ → ℤ} (hH : IsOct n H) :
    IsOct n (octFlip H) := by
  intro i j t ht1 ht2
  have h1 : InTet n i j (2 - t) := by
    rcases ht2 with ⟨ha, hp⟩
    refine ⟨by rw [show 2 - t = -(t - 2) by ring, abs_neg]; exact ha, by omega⟩
  have h2 : InTet n i j (-t) := by
    rcases ht1 with ⟨ha, hp⟩
    refine ⟨by rw [abs_neg]; exact ha, by omega⟩
  have ho := hH i j (2 - t) h1 (by simpa [show 2 - t - 2 = -t by ring] using h2)
  have heq1 : -(t - 2) = 2 - t := by ring
  have heq2 : -(t - 1) = 2 - t - 1 := by ring
  dsimp only [octFlip]
  rw [heq1, heq2, add_comm]
  simpa [show 2 - t - 2 = -t by ring] using ho

private def octSliceHive (n : ℕ) (h : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, i, j => h i j
  | 1, i, j => h i j
  | s + 2, i, j =>
    if i + j = s + 2 then h i j
    else octStep (octSliceHive n h s) (octSliceHive n h (s + 1)) i j

private def octFromHiveBottom (n : ℕ) (h : ℕ → ℕ → ℤ) (i j : ℕ) (t : ℤ) : ℤ :=
  octSliceHive n h (t + (n : ℤ)).toNat i j

private lemma octFromHiveBottom_bottom {n : ℕ} (h : ℕ → ℕ → ℤ) {i j : ℕ} (hij : i + j ≤ n) :
    octFromHiveBottom n h i j ((i : ℤ) + (j : ℤ) - (n : ℤ)) = h i j := by
  unfold octFromHiveBottom
  have hto : ((i : ℤ) + (j : ℤ) - (n : ℤ) + (n : ℤ)).toNat = i + j := by omega
  rw [hto]
  cases hsum : i + j with
  | zero => simp [octSliceHive]
  | succ s =>
    cases s with
    | zero => simp [octSliceHive]
    | succ s' => simp [octSliceHive, hsum]

private lemma octFromHiveBottom_isOct {n : ℕ} (h : ℕ → ℕ → ℤ) :
    IsOct n (octFromHiveBottom n h) := by
  intro i j t ht1 ht2
  rcases ht1 with ⟨ha1, _⟩
  rcases ht2 with ⟨ha2, _⟩
  have ⟨ha2l, _⟩ := abs_le.mp ha2
  have ht_ge : -(n : ℤ) + 2 ≤ t := by omega
  have hne : i + j ≠ (t + (n : ℤ)).toNat := by omega
  have hs : (t + (n : ℤ)).toNat = ((t - 2 + (n : ℤ)).toNat) + 2 := by omega
  have hs1 : (t - 1 + (n : ℤ)).toNat = ((t - 2 + (n : ℤ)).toNat) + 1 := by omega
  unfold octFromHiveBottom
  rw [hs, octSliceHive, if_neg (by omega), hs1]
  unfold octStep
  ring

private def octUp (g : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, i, j => g i j
  | 1, i, j => g i j
  | k + 2, i, j => octStep (octUp g k) (octUp g (k + 1)) i j

private def octDown (g : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, i, j => g i j
  | 1, i, j => g i j
  | k + 2, i, j => octStep (octDown g k) (octDown g (k + 1)) i j

private def octFromSkepBottom (g : ℕ → ℕ → ℤ) (i j : ℕ) (t : ℤ) : ℤ :=
  if -1 ≤ t then octUp g (t + 1).toNat i j else octDown g (-t).toNat i j

private lemma octFromSkepBottom_zero (g : ℕ → ℕ → ℤ) (i j : ℕ) :
    octFromSkepBottom g i j 0 = g i j := by
  simp [octFromSkepBottom, octUp]

private lemma octFromSkepBottom_neg_one (g : ℕ → ℕ → ℤ) (i j : ℕ) :
    octFromSkepBottom g i j (-1) = g i j := by
  simp [octFromSkepBottom, octUp]

private lemma octFromSkepBottom_isOct {n : ℕ} (g : ℕ → ℕ → ℤ) :
    IsOct n (octFromSkepBottom g) := by
  intro i j t _ _
  by_cases h1 : 1 ≤ t
  · have hm2 : -1 ≤ t - 2 := by omega
    have hm1 : -1 ≤ t - 1 := by omega
    have hm0 : -1 ≤ t := by omega
    have hto0 : (t + 1).toNat = (t - 2 + 1).toNat + 2 := by omega
    have hto1 : (t - 1 + 1).toNat = (t - 2 + 1).toNat + 1 := by omega
    simp only [octFromSkepBottom, if_pos hm0, if_pos hm1, if_pos hm2, hto0, hto1, octUp, octStep]
    ring
  · by_cases h0 : t = 0
    · subst h0
      have e1 : (-1 : ℤ) ≤ 0 := by omega
      have e2 : (-1 : ℤ) ≤ 0 - 1 := by omega
      have e3 : ¬ (-1 : ℤ) ≤ 0 - 2 := by omega
      simp only [octFromSkepBottom, if_pos e1, if_pos e2, if_neg e3]
      have h2 : (-(0 - 2 : ℤ)).toNat = 2 := by decide
      have h1' : ((0 : ℤ) + 1).toNat = 1 := by decide
      have h0' : ((0 - 1 : ℤ) + 1).toNat = 0 := by decide
      rw [h2, h1', h0']
      simp only [octUp, octDown, octStep]
      ring
    · have hle : t ≤ -1 := by omega
      have hn2 : ¬ (-1 : ℤ) ≤ t - 2 := by omega
      have hto2 : (-(t - 2)).toNat = (-t).toNat + 2 := by omega
      have hto1 : (-(t - 1)).toNat = (-t).toNat + 1 := by omega
      by_cases ht1 : t = -1
      · subst ht1
        have hm0 : (-1 : ℤ) ≤ -1 := le_rfl
        have hn1 : ¬ (-1 : ℤ) ≤ (-1 : ℤ) - 1 := by omega
        simp only [octFromSkepBottom, if_pos hm0, if_neg hn1, if_neg hn2, hto2, hto1]
        have h1' : ((-1 : ℤ) + 1).toNat = 0 := by decide
        have h0' : (-(-1 : ℤ)).toNat = 1 := by decide
        rw [h1', h0']
        simp only [octUp, octDown, octStep]
        ring
      · have hn0 : ¬ (-1 : ℤ) ≤ t := by omega
        have hn1 : ¬ (-1 : ℤ) ≤ t - 1 := by omega
        simp only [octFromSkepBottom, if_neg hn0, if_neg hn1, if_neg hn2, hto2, hto1, octDown, octStep]
        ring

private lemma isOct_unique_hiveBottom {n : ℕ} {H1 H2 : ℕ → ℕ → ℤ → ℤ}
    (h1 : IsOct n H1) (h2 : IsOct n H2)
    (hbase : ∀ i j : ℕ, i + j ≤ n → H1 i j ((i : ℤ) + j - n) = H2 i j ((i : ℤ) + j - n)) :
    ∀ (i j : ℕ) (t : ℤ), InTet n i j t → H1 i j t = H2 i j t := by
  suffices h : ∀ s : ℕ, ∀ (i j : ℕ) (t : ℤ), InTet n i j t → (t + (n : ℤ)).toNat = s →
      H1 i j t = H2 i j t by
    intro i j t ht
    exact h (t + (n : ℤ)).toNat i j t ht rfl
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro i j t ht hs
    rcases ht with ⟨ha, hp⟩
    by_cases hbot : t = (i : ℤ) + j - n
    · have := abs_le.mp ha; rw [hbot]; exact hbase i j (by omega)
    · have hgt : (i : ℤ) + j - n < t := by
        have := neg_le_of_abs_le ha
        omega
      have ht2 : InTet n i j (t - 2) := by
        refine ⟨?_, by omega⟩
        rw [abs_le]
        have ⟨ha1, ha2⟩ := abs_le.mp ha
        constructor <;> omega
      have hne0 : 2 ≤ s := by omega
      have heq2 : H1 i j (t - 2) = H2 i j (t - 2) :=
        ih (s - 2) (by omega) i j (t - 2) ht2 (by omega)
      have ho1 := h1 i j t ⟨ha, hp⟩ ht2
      have ho2 := h2 i j t ⟨ha, hp⟩ ht2
      have hnb : ∀ i' j', InTet n i' j' (t - 1) → H1 i' j' (t - 1) = H2 i' j' (t - 1) :=
        fun i' j' ht' => ih (s - 1) (by omega) i' j' (t - 1) ht' (by omega)
      have ⟨ha1, ha2⟩ := abs_le.mp ha
      split_ifs at ho1 ho2 with hij hj hi
      · rcases hij with ⟨rfl, rfl⟩
        rw [hnb 1 0 ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩,
            hnb 0 1 ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩, heq2] at ho1
        linarith
      · subst hj
        rw [hnb (i - 1) 0 ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩,
            hnb (i + 1) 0 ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩, heq2] at ho1
        linarith
      · subst hi
        rw [hnb 0 (j - 1) ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩,
            hnb 0 (j + 1) ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩, heq2] at ho1
        linarith
      · rw [hnb (i - 1) j ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩,
            hnb (i + 1) j ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩,
            hnb i (j - 1) ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩,
            hnb i (j + 1) ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩, heq2] at ho1
        linarith

private lemma isOct_unique_skepBottom {n : ℕ} {H1 H2 : ℕ → ℕ → ℤ → ℤ}
    (h1 : IsOct n H1) (h2 : IsOct n H2)
    (h0 : ∀ i j : ℕ, i + j ≤ n → (i + j + n) % 2 = 0 → H1 i j 0 = H2 i j 0)
    (hm1 : ∀ i j : ℕ, i + j + 1 ≤ n → (i + j + n) % 2 = 1 → H1 i j (-1) = H2 i j (-1)) :
    ∀ (i j : ℕ) (t : ℤ), InTet n i j t → H1 i j t = H2 i j t := by
  have hup : ∀ k : ℕ, ∀ i j : ℕ, InTet n i j (k : ℤ) → H1 i j (k : ℤ) = H2 i j (k : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i j ht
      cases k with
      | zero =>
        rcases ht with ⟨ha, hp⟩
        have := abs_le.mp ha
        exact h0 i j (by omega) (by omega)
      | succ k' =>
        have ht2 : InTet n i j ((k' + 1 : ℕ) - 2 : ℤ) := by
          rcases ht with ⟨ha, hp⟩
          have ⟨ha1, ha2⟩ := abs_le.mp ha
          refine ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩
        have heq2 : H1 i j ((k' + 1 : ℕ) - 2 : ℤ) = H2 i j ((k' + 1 : ℕ) - 2 : ℤ) := by
          cases k' with
          | zero =>
            rcases ht2 with ⟨ha, hp⟩
            have := abs_le.mp ha
            exact hm1 i j (by omega) (by omega)
          | succ k'' =>
            have : ((k'' + 1 + 1 : ℕ) - 2 : ℤ) = (k'' : ℤ) := by omega
            rw [this]
            exact ih k'' (by omega) i j (this ▸ ht2)
        have hnb : ∀ i' j', InTet n i' j' ((k' + 1 : ℕ) - 1 : ℤ) →
            H1 i' j' ((k' + 1 : ℕ) - 1 : ℤ) = H2 i' j' ((k' + 1 : ℕ) - 1 : ℤ) := by
          intro i' j' ht'
          have : ((k' + 1 : ℕ) - 1 : ℤ) = (k' : ℤ) := by omega
          rw [this]
          exact ih k' (by omega) i' j' (this ▸ ht')
        have ho1 := h1 i j (k' + 1 : ℕ) ht ht2
        have ho2 := h2 i j (k' + 1 : ℕ) ht ht2
        have ⟨ha1, ha2⟩ := abs_le.mp ht.1
        have hp := ht.2
        split_ifs at ho1 ho2 with hij hj hi
        · rcases hij with ⟨rfl, rfl⟩
          rw [hnb 1 0 ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩,
              hnb 0 1 ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩, heq2] at ho1
          linarith
        · subst hj
          rw [hnb (i - 1) 0 ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩,
              hnb (i + 1) 0 ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩, heq2] at ho1
          linarith
        · subst hi
          rw [hnb 0 (j - 1) ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩,
              hnb 0 (j + 1) ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩, heq2] at ho1
          linarith
        · rw [hnb (i - 1) j ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩,
              hnb (i + 1) j ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩,
              hnb i (j - 1) ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩,
              hnb i (j + 1) ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩, heq2] at ho1
          linarith
  have hdn : ∀ k : ℕ, ∀ i j : ℕ, InTet n i j (-(k : ℤ)) → H1 i j (-(k : ℤ)) = H2 i j (-(k : ℤ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i j ht
      cases k with
      | zero =>
        rcases ht with ⟨ha, hp⟩
        have := abs_le.mp ha
        simpa using h0 i j (by omega) (by omega)
      | succ k' =>
        cases k' with
        | zero =>
          rcases ht with ⟨ha, hp⟩
          have := abs_le.mp ha
          simpa using hm1 i j (by omega) (by omega)
        | succ k'' =>
          have ht0 : InTet n i j (-(k'' : ℤ)) := by
            rcases ht with ⟨ha, hp⟩
            have ⟨ha1, ha2⟩ := abs_le.mp ha
            refine ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩
          have heq0 := ih k'' (by omega) i j ht0
          have hnb : ∀ i' j', InTet n i' j' (-(k'' : ℤ) - 1) →
              H1 i' j' (-(k'' : ℤ) - 1) = H2 i' j' (-(k'' : ℤ) - 1) := by
            intro i' j' ht'
            have : -(k'' : ℤ) - 1 = -((k'' + 1 : ℕ) : ℤ) := by omega
            rw [this]
            exact ih (k'' + 1) (by omega) i' j' (this ▸ ht')
          have hsub : -(k'' : ℤ) - 2 = -((k'' + 1 + 1 : ℕ) : ℤ) := by omega
          have ho1 := h1 i j (-(k'' : ℤ)) ht0 (hsub ▸ ht)
          have ho2 := h2 i j (-(k'' : ℤ)) ht0 (hsub ▸ ht)
          have ⟨ha1, ha2⟩ := abs_le.mp ht.1
          have hp := ht.2
          split_ifs at ho1 ho2 with hij hj hi
          · rcases hij with ⟨rfl, rfl⟩
            rw [hnb 1 0 ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩,
                hnb 0 1 ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩, heq0] at ho1
            rw [← hsub]; linarith
          · subst hj
            rw [hnb (i - 1) 0 ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩,
                hnb (i + 1) 0 ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩, heq0] at ho1
            rw [← hsub]; linarith
          · subst hi
            rw [hnb 0 (j - 1) ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩,
                hnb 0 (j + 1) ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩, heq0] at ho1
            rw [← hsub]; linarith
          · rw [hnb (i - 1) j ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩,
                hnb (i + 1) j ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩,
                hnb i (j - 1) ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩,
                hnb i (j + 1) ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩, heq0] at ho1
            rw [← hsub]; linarith
  intro i j t ht
  by_cases ht0 : 0 ≤ t
  · have : t = (t.toNat : ℤ) := by omega
    rw [this]; exact hup t.toNat i j (this ▸ ht)
  · have : t = -((-t).toNat : ℤ) := by omega
    rw [this]; exact hdn (-t).toNat i j (this ▸ ht)

/-! #### Wall boundary identities for `IsOct` -/

private def wallVal (H : ℕ → ℕ → ℤ → ℤ) (k t : ℤ) : ℤ :=
  if 0 ≤ k then H k.toNat 0 t else H 0 (-k).toNat t

private lemma wall_eq {n : ℕ} {H : ℕ → ℕ → ℤ → ℤ} (hH : IsOct n H)
    {k t : ℤ} (hkt : |k| + |t - 1| ≤ (n : ℤ) - 1) (hp : (k + t + (n : ℤ)) % 2 = 0) :
    wallVal H k t + wallVal H k (t - 2) =
      wallVal H (k - 1) (t - 1) + wallVal H (k + 1) (t - 1) := by
  have hk1 : |k| + |t| ≤ (n : ℤ) := by
    have := abs_le.mp (show |t - 1| ≤ (n : ℤ) - 1 - |k| by linarith)
    have : |t| ≤ (n : ℤ) - |k| := abs_le.mpr ⟨by omega, by omega⟩
    linarith
  have hk2 : |k| + |t - 2| ≤ (n : ℤ) := by
    have := abs_le.mp (show |t - 1| ≤ (n : ℤ) - 1 - |k| by linarith)
    have : |t - 2| ≤ (n : ℤ) - |k| := abs_le.mpr ⟨by omega, by omega⟩
    linarith
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · have hm : 1 ≤ (-k).toNat := by omega
    have h1 : InTet n 0 (-k).toNat t := ⟨by rw [abs_of_neg hneg] at hk1; omega, by omega⟩
    have h2 : InTet n 0 (-k).toNat (t - 2) := ⟨by rw [abs_of_neg hneg] at hk2; omega, by omega⟩
    have ho := hH 0 (-k).toNat t h1 h2
    simp only [show ¬ ((0 : ℕ) = 0 ∧ (-k).toNat = 0) by omega, if_false,
      show ¬ (-k).toNat = 0 by omega, and_false, if_true] at ho
    have hk_sub : ¬ (0 : ℤ) ≤ k - 1 := by omega
    have hto_sub : (-(k - 1)).toNat = (-k).toNat + 1 := by omega
    by_cases hkm1 : k = -1
    · subst hkm1
      simp only [wallVal, show ¬ (0 : ℤ) ≤ -1 by omega, show ¬ (0 : ℤ) ≤ -1 - 1 by omega,
        show (0 : ℤ) ≤ -1 + 1 by omega, if_false, if_true]
      simp only [show (-(-1 : ℤ)).toNat = 1 by decide, show (-((-1 : ℤ) - 1)).toNat = 2 by decide,
        show ((-1 : ℤ) + 1).toNat = 0 by decide, true_and, false_and, if_false] at ho ⊢
      linarith
    · have hk_add : ¬ (0 : ℤ) ≤ k + 1 := by omega
      have hto_add : (-(k + 1)).toNat = (-k).toNat - 1 := by omega
      simp only [wallVal, show ¬ (0 : ℤ) ≤ k by omega, hk_sub, hk_add, if_false, hto_sub, hto_add]
      linarith
  · have h1 : InTet n 0 0 t := ⟨by simpa using hk1, by omega⟩
    have h2 : InTet n 0 0 (t - 2) := ⟨by simpa using hk2, by omega⟩
    have ho := hH 0 0 t h1 h2
    simp only [and_self, if_true] at ho
    simp only [wallVal, le_refl, if_true, show ¬ (0 : ℤ) ≤ (0 : ℤ) - 1 by omega, if_false,
      show (0 : ℤ) ≤ (0 : ℤ) + 1 by omega]
    simpa only [show (0 : ℤ).toNat = 0 by decide, show (-((0 : ℤ) - 1)).toNat = 1 by decide,
      show ((0 : ℤ) + 1).toNat = 1 by decide, add_comm] using ho
  · have hm : 1 ≤ k.toNat := by omega
    have h1 : InTet n k.toNat 0 t := ⟨by rw [abs_of_pos hpos] at hk1; omega, by omega⟩
    have h2 : InTet n k.toNat 0 (t - 2) := ⟨by rw [abs_of_pos hpos] at hk2; omega, by omega⟩
    have ho := hH k.toNat 0 t h1 h2
    simp only [show ¬ (k.toNat = 0 ∧ (0 : ℕ) = 0) by omega, if_false, if_true] at ho
    have hk_sub : (0 : ℤ) ≤ k - 1 := by omega
    have hk_add : (0 : ℤ) ≤ k + 1 := by omega
    have hto_sub : (k - 1).toNat = k.toNat - 1 := by omega
    have hto_add : (k + 1).toNat = k.toNat + 1 := by omega
    simp only [wallVal, le_of_lt hpos, hk_sub, hk_add, if_true, hto_sub, hto_add]
    simp only [show k.toNat ≠ 0 by omega, false_and, if_false] at ho
    exact ho

private lemma wall_diff_plus_const {n : ℕ} {H : ℕ → ℕ → ℤ → ℤ} (hH : IsOct n H) :
    ∀ (m : ℕ) (k t : ℤ),
      |k| + |t| ≤ (n : ℤ) → |k - 1| + |t - 1| ≤ (n : ℤ) →
      |k + m| + |t - m| ≤ (n : ℤ) → |k + m - 1| + |t - m - 1| ≤ (n : ℤ) →
      (k + t + (n : ℤ)) % 2 = 0 →
      wallVal H (k - 1) (t - 1) - wallVal H k t =
        wallVal H (k + m - 1) (t - m - 1) - wallVal H (k + m) (t - m)
  | 0, k, t, _, _, _, _, _ => by simp
  | m + 1, k, t, h1, h2, h3, h4, hp => by
    have hstep : |k| + |t - 1| ≤ (n : ℤ) - 1 := by
      -- Check all 4 sign combinations of k and t - 1!
      have hb1 : k + t ≤ n ∧ k - t ≤ n ∧ -k + t ≤ n ∧ -k - t ≤ n := by
        have := le_abs_self k; have := neg_le_abs k; have := le_abs_self t; have := neg_le_abs t
        omega
      have hb2 : (k - 1) + (t - 1) ≤ n ∧ (k - 1) - (t - 1) ≤ n ∧ -(k - 1) + (t - 1) ≤ n ∧ -(k - 1) - (t - 1) ≤ n := by
        have := le_abs_self (k - 1); have := neg_le_abs (k - 1); have := le_abs_self (t - 1); have := neg_le_abs (t - 1)
        omega
      have hb3 : (k + (m + 1 : ℕ)) + (t - (m + 1 : ℕ)) ≤ n ∧ (k + (m + 1 : ℕ)) - (t - (m + 1 : ℕ)) ≤ n ∧
          -(k + (m + 1 : ℕ)) + (t - (m + 1 : ℕ)) ≤ n ∧ -(k + (m + 1 : ℕ)) - (t - (m + 1 : ℕ)) ≤ n := by
        have := le_abs_self (k + (m + 1 : ℕ)); have := neg_le_abs (k + (m + 1 : ℕ))
        have := le_abs_self (t - (m + 1 : ℕ)); have := neg_le_abs (t - (m + 1 : ℕ))
        omega
      have hb4 : (k + (m + 1 : ℕ) - 1) + (t - (m + 1 : ℕ) - 1) ≤ n ∧
          (k + (m + 1 : ℕ) - 1) - (t - (m + 1 : ℕ) - 1) ≤ n ∧
          -(k + (m + 1 : ℕ) - 1) + (t - (m + 1 : ℕ) - 1) ≤ n ∧
          -(k + (m + 1 : ℕ) - 1) - (t - (m + 1 : ℕ) - 1) ≤ n := by
        have := le_abs_self (k + (m + 1 : ℕ) - 1); have := neg_le_abs (k + (m + 1 : ℕ) - 1)
        have := le_abs_self (t - (m + 1 : ℕ) - 1); have := neg_le_abs (t - (m + 1 : ℕ) - 1)
        omega
      have hc : k + (t - 1) ≤ n - 1 ∧ k - (t - 1) ≤ n - 1 ∧ -k + (t - 1) ≤ n - 1 ∧ -k - (t - 1) ≤ n - 1 := by
        omega
      rcases le_or_gt 0 k with hk0 | hk0 <;> rcases le_or_gt 0 (t - 1) with ht0 | ht0
      · rw [abs_of_nonneg hk0, abs_of_nonneg ht0]; linarith
      · rw [abs_of_nonneg hk0, abs_of_neg ht0]; linarith
      · rw [abs_of_neg hk0, abs_of_nonneg ht0]; linarith
      · rw [abs_of_neg hk0, abs_of_neg ht0]; linarith
    have hw := wall_eq hH hstep hp
    have h1' : |k + 1| + |t - 1| ≤ (n : ℤ) := by
      have := le_abs_self (k + (m + 1 : ℕ)); have := neg_le_abs (k + (m + 1 : ℕ))
      have := le_abs_self (t - (m + 1 : ℕ)); have := neg_le_abs (t - (m + 1 : ℕ))
      have := le_abs_self k; have := neg_le_abs k; have := le_abs_self t; have := neg_le_abs t
      cases le_or_gt 0 (k + 1) <;> cases le_or_gt 0 (t - 1) <;>
        simp [abs_of_nonneg, abs_of_neg, *] <;> omega
    have h2' : |k| + |t - 2| ≤ (n : ℤ) := by
      have := le_abs_self (k + (m + 1 : ℕ) - 1); have := neg_le_abs (k + (m + 1 : ℕ) - 1)
      have := le_abs_self (t - (m + 1 : ℕ) - 1); have := neg_le_abs (t - (m + 1 : ℕ) - 1)
      have := le_abs_self (k - 1); have := neg_le_abs (k - 1)
      have := le_abs_self (t - 1); have := neg_le_abs (t - 1)
      rcases le_or_gt 0 k with hk0 | hk0 <;> rcases le_or_gt 0 (t - 2) with ht0 | ht0
      · rw [abs_of_nonneg hk0, abs_of_nonneg ht0]; omega
      · rw [abs_of_nonneg hk0, abs_of_neg ht0]; omega
      · rw [abs_of_neg hk0, abs_of_nonneg ht0]; omega
      · rw [abs_of_neg hk0, abs_of_neg ht0]; omega
    have hih := wall_diff_plus_const hH m (k + 1) (t - 1) h1'
      (by rw [show k + 1 - 1 = k by ring, show t - 1 - 1 = t - 2 by ring]; exact h2')
      (by convert h3 using 2 <;> push_cast <;> ring)
      (by convert h4 using 2 <;> push_cast <;> ring) (by omega)
    have hr1 : k + 1 + (m : ℤ) - 1 = k + ((m + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    have hr2 : t - 1 - (m : ℤ) - 1 = t - ((m + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    have hr3 : k + 1 + (m : ℤ) = k + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have hr4 : t - 1 - (m : ℤ) = t - ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hr1, hr2, hr3, hr4] at hih
    rw [show k + 1 - 1 = k by ring, show t - 1 - 1 = t - 2 by ring] at hih
    linarith

private lemma oct_bdry_relations {n : ℕ} {H : ℕ → ℕ → ℤ → ℤ} (hH : IsOct n H) :
    let hBot (i j : ℕ) := H i j ((i : ℤ) + j - n)
    let gBot (i j : ℕ) := H i j (if (i + j + n) % 2 = 0 then 0 else -1)
    let gTop (i j : ℕ) := H i j (if (i + j + n) % 2 = 0 then 0 else 1)
    (hBot n 0 = gBot n 0 ∧ gBot n 0 = gTop n 0) ∧
    (∀ r < n, hBot (n - 1 - r) (r + 1) - hBot (n - r) r =
        gBot (n - 1 - r) (r + 1) - gBot (n - r) r ∧
      gBot (n - 1 - r) (r + 1) - gBot (n - r) r =
        gTop (n - 1 - r) (r + 1) - gTop (n - r) r) ∧
    (∀ r < n, skepPart1 n gBot r = hBot (n - 1 - r) 0 - hBot (n - r) 0 ∧
      skepPart2 n gBot r = hBot 0 (r + 1) - hBot 0 r ∧
      skepPart1 n gTop r = hBot 0 (r + 1) - hBot 0 r ∧
      skepPart2 n gTop r = hBot (n - 1 - r) 0 - hBot (n - r) 0) := by
  intro hBot gBot gTop
  have hpar : ∀ r ≤ 2 * n, ((cornerPt n r).1 + (cornerPt n r).2 + n) % 2 = r % 2 := by
    intro r hr; unfold cornerPt; split_ifs <;> omega
  have hwall_corner : ∀ r ≤ 2 * n, ∀ t : ℤ,
      H (cornerPt n r).1 (cornerPt n r).2 t = wallVal H ((n : ℤ) - r) t := by
    intro r hr t
    unfold cornerPt wallVal
    split_ifs with h1 h2 h2
    · congr 1; omega
    · omega
    · omega
    · congr 1; omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only [hBot, gBot]; rw [show (n : ℤ) + ((0 : ℕ) : ℤ) - (n : ℤ) = 0 by push_cast; ring, if_pos (by omega)]
  · dsimp only [gBot, gTop]; rw [if_pos (by omega), if_pos (by omega)]
  · intro r hr
    dsimp only [hBot, gBot, gTop]
    have e1 : ((n - 1 - r : ℕ) : ℤ) + ((r : ℤ) + 1) - (n : ℤ) = 0 := by omega
    have e2 : ((n - r : ℕ) : ℤ) + (r : ℤ) - (n : ℤ) = 0 := by omega
    have p1 : (n - 1 - r + (r + 1) + n) % 2 = 0 := by omega
    have p2 : (n - r + r + n) % 2 = 0 := by omega
    simp [e1, e2, p1, p2]
  · intro r hr
    -- Use wall_diff_plus_const on H and on octFlip H!
    have hp1 : skepPart1 n gBot r = wallVal H ((n : ℤ) - (2 * r + 1)) (-1) - wallVal H ((n : ℤ) - 2 * r) 0 := by
      unfold skepPart1
      dsimp only [gBot]
      rw [hpar (2 * r + 1) (by omega), hpar (2 * r) (by omega)]
      simp only [show (2 * r + 1) % 2 = 1 by omega, show (2 * r) % 2 = 0 by omega,
        show (1 : ℕ) ≠ 0 by decide, if_false, if_true]
      rw [hwall_corner (2 * r + 1) (by omega), hwall_corner (2 * r) (by omega)]
      push_cast; rfl
    have hhb : hBot (n - 1 - r) 0 - hBot (n - r) 0 =
        wallVal H ((n : ℤ) - r - 1) (-(r : ℤ) - 1) - wallVal H ((n : ℤ) - r) (-(r : ℤ)) := by
      dsimp only [hBot, wallVal]
      have hge1 : (0 : ℤ) ≤ (n : ℤ) - r - 1 := by omega
      have hge2 : (0 : ℤ) ≤ (n : ℤ) - r := by omega
      rw [if_pos hge1, if_pos hge2]
      have e1 : ((n : ℤ) - r - 1).toNat = n - 1 - r := by omega
      have e2 : ((n : ℤ) - r).toNat = n - r := by omega
      have e3 : ((n - 1 - r : ℕ) : ℤ) + (0 : ℕ) - (n : ℤ) = -(r : ℤ) - 1 := by omega
      have e4 : ((n - r : ℕ) : ℤ) + (0 : ℕ) - (n : ℤ) = -(r : ℤ) := by omega
      rw [e1, e2, e3, e4]
    have hEq1 : skepPart1 n gBot r = hBot (n - 1 - r) 0 - hBot (n - r) 0 := by
      rw [hp1, hhb]
      have h := wall_diff_plus_const hH r ((n : ℤ) - 2 * r) 0
        (by rw [abs_zero, add_zero]; exact abs_le.mpr ⟨by omega, by omega⟩)
        (by rw [show (0 : ℤ) - 1 = -1 by ring, abs_neg, abs_one]
            have : |(n : ℤ) - 2 * r - 1| ≤ (n : ℤ) - 1 := abs_le.mpr ⟨by omega, by omega⟩; linarith)
        (by rw [show (n : ℤ) - 2 * r + r = (n : ℤ) - r by ring, show (0 : ℤ) - r = -(r : ℤ) by ring,
          abs_of_nonneg (by omega), abs_neg, abs_of_nonneg (by omega)]; omega)
        (by rw [show (n : ℤ) - 2 * r + r - 1 = (n : ℤ) - r - 1 by ring, show (0 : ℤ) - r - 1 = -((r : ℤ) + 1) by ring,
          abs_of_nonneg (by omega), abs_neg, abs_of_nonneg (by omega)]; omega)
        (by omega)
      convert h using 2 <;> ring
    have hp2top : skepPart2 n gTop r =
        wallVal H ((n : ℤ) - 2 * r - 2) 0 - wallVal H ((n : ℤ) - 2 * r - 1) 1 := by
      unfold skepPart2
      dsimp only [gTop]
      rw [hpar (2 * r + 2) (by omega), hpar (2 * r + 1) (by omega)]
      simp only [show (2 * r + 2) % 2 = 0 by omega, show (2 * r + 1) % 2 = 1 by omega,
        show (1 : ℕ) ≠ 0 by decide, if_false, if_true]
      rw [hwall_corner (2 * r + 2) (by omega), hwall_corner (2 * r + 1) (by omega)]
      push_cast; congr 2 <;> ring
    have hEq4 : skepPart2 n gTop r = hBot (n - 1 - r) 0 - hBot (n - r) 0 := by
      rw [hp2top, hhb]
      have h := wall_diff_plus_const hH (r + 1) ((n : ℤ) - 2 * r - 1) 1
        (by rw [abs_one]; have : |(n : ℤ) - 2 * r - 1| ≤ (n : ℤ) - 1 := abs_le.mpr ⟨by omega, by omega⟩; linarith)
        (by rw [show (1 : ℤ) - 1 = 0 by ring, abs_zero, add_zero]; exact abs_le.mpr ⟨by omega, by omega⟩)
        (by rw [show (n : ℤ) - 2 * r - 1 + ((r + 1 : ℕ) : ℤ) = (n : ℤ) - r by push_cast; ring,
          show (1 : ℤ) - ((r + 1 : ℕ) : ℤ) = -(r : ℤ) by push_cast; ring,
          abs_of_nonneg (by omega), abs_neg, abs_of_nonneg (by omega)]; omega)
        (by rw [show (n : ℤ) - 2 * r - 1 + ((r + 1 : ℕ) : ℤ) - 1 = (n : ℤ) - r - 1 by push_cast; ring,
          show (1 : ℤ) - ((r + 1 : ℕ) : ℤ) - 1 = -((r : ℤ) + 1) by push_cast; ring,
          abs_of_nonneg (by omega), abs_neg, abs_of_nonneg (by omega)]; omega)
        (by omega)
      convert h using 2 <;> push_cast <;> ring
    -- For VB: apply wall_diff_plus_const to octFlip H (negating t)!
    have hFlip := isOct_flip hH
    have hwf : ∀ k t, wallVal (octFlip H) k t = wallVal H k (-t) := fun k t => by
      unfold wallVal octFlip; split_ifs <;> rfl
    have hvb : hBot 0 (r + 1) - hBot 0 r =
        wallVal (octFlip H) (-(r : ℤ) - 1) ((n : ℤ) - r - 1) -
        wallVal (octFlip H) (-(r : ℤ)) ((n : ℤ) - r) := by
      dsimp only [hBot]; rw [hwf, hwf]
      unfold wallVal
      have hn1 : ¬ (0 : ℤ) ≤ -(r : ℤ) - 1 := by omega
      rw [if_neg hn1]
      by_cases hr0 : r = 0
      · subst hr0
        simp only [Nat.cast_zero, neg_zero, le_refl, if_true, zero_sub, Int.toNat_zero]
        congr 1
        · congr 1 <;> omega
        · congr 1; omega
      · have hn2 : ¬ (0 : ℤ) ≤ -(r : ℤ) := by omega
        rw [if_neg hn2]
        congr 1
        · congr 1 <;> omega
        · congr 1 <;> omega
    have hp2bot : skepPart2 n gBot r =
        wallVal (octFlip H) ((n : ℤ) - 2 * r - 2) 0 - wallVal (octFlip H) ((n : ℤ) - 2 * r - 1) 1 := by
      unfold skepPart2
      dsimp only [gBot]
      rw [hpar (2 * r + 2) (by omega), hpar (2 * r + 1) (by omega)]
      simp only [show (2 * r + 2) % 2 = 0 by omega, show (2 * r + 1) % 2 = 1 by omega,
        show (1 : ℕ) ≠ 0 by decide, if_false, if_true]
      rw [hwall_corner (2 * r + 2) (by omega), hwall_corner (2 * r + 1) (by omega), hwf, hwf]
      push_cast; congr 2 <;> ring
    have hEq2 : skepPart2 n gBot r = hBot 0 (r + 1) - hBot 0 r := by
      rw [hp2bot, hvb]
      have h := wall_diff_plus_const hFlip (n - 1 - r) (-(r : ℤ)) ((n : ℤ) - r)
        (by rw [abs_neg, abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
        (by rw [show -(r : ℤ) - 1 = -((r : ℤ) + 1) by ring, abs_neg, abs_of_nonneg (by omega),
          abs_of_nonneg (by omega)]; omega)
        (by rw [show -(r : ℤ) + ((n - 1 - r : ℕ) : ℤ) = (n : ℤ) - 2 * r - 1 by omega,
          show (n : ℤ) - r - ((n - 1 - r : ℕ) : ℤ) = 1 by omega, abs_one]
            have : |(n : ℤ) - 2 * r - 1| ≤ (n : ℤ) - 1 := abs_le.mpr ⟨by omega, by omega⟩; linarith)
        (by rw [show -(r : ℤ) + ((n - 1 - r : ℕ) : ℤ) - 1 = (n : ℤ) - 2 * r - 2 by omega,
          show (n : ℤ) - r - ((n - 1 - r : ℕ) : ℤ) - 1 = 0 by omega, abs_zero, add_zero]
            exact abs_le.mpr ⟨by omega, by omega⟩)
        (by omega)
      symm
      have hrw1 : -(r : ℤ) + ((n - 1 - r : ℕ) : ℤ) - 1 = (n : ℤ) - 2 * (r : ℤ) - 2 := by omega
      have hrw2 : (n : ℤ) - (r : ℤ) - ((n - 1 - r : ℕ) : ℤ) - 1 = 0 := by omega
      have hrw3 : -(r : ℤ) + ((n - 1 - r : ℕ) : ℤ) = (n : ℤ) - 2 * (r : ℤ) - 1 := by omega
      have hrw4 : (n : ℤ) - (r : ℤ) - ((n - 1 - r : ℕ) : ℤ) = 1 := by omega
      rw [hrw1, hrw2, hrw3, hrw4] at h
      exact h
    have hp1top : skepPart1 n gTop r =
        wallVal (octFlip H) ((n : ℤ) - 2 * r - 1) (-1) - wallVal (octFlip H) ((n : ℤ) - 2 * r) 0 := by
      unfold skepPart1
      dsimp only [gTop]
      rw [hpar (2 * r + 1) (by omega), hpar (2 * r) (by omega)]
      simp only [show (2 * r + 1) % 2 = 1 by omega, show (2 * r) % 2 = 0 by omega,
        show (1 : ℕ) ≠ 0 by decide, if_false, if_true]
      rw [hwall_corner (2 * r + 1) (by omega), hwall_corner (2 * r) (by omega), hwf, hwf]
      push_cast; congr 2 <;> ring
    have hEq3 : skepPart1 n gTop r = hBot 0 (r + 1) - hBot 0 r := by
      rw [hp1top, hvb]
      have h := wall_diff_plus_const hFlip (n - r) (-(r : ℤ)) ((n : ℤ) - r)
        (by rw [abs_neg, abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
        (by rw [show -(r : ℤ) - 1 = -((r : ℤ) + 1) by ring, abs_neg, abs_of_nonneg (by omega),
          abs_of_nonneg (by omega)]; omega)
        (by rw [show -(r : ℤ) + ((n - r : ℕ) : ℤ) = (n : ℤ) - 2 * r by omega,
          show (n : ℤ) - r - ((n - r : ℕ) : ℤ) = 0 by omega, abs_zero, add_zero]
            exact abs_le.mpr ⟨by omega, by omega⟩)
        (by rw [show -(r : ℤ) + ((n - r : ℕ) : ℤ) - 1 = (n : ℤ) - 2 * r - 1 by omega,
          show (n : ℤ) - r - ((n - r : ℕ) : ℤ) - 1 = -1 by omega, abs_neg, abs_one]
            have : |(n : ℤ) - 2 * r - 1| ≤ (n : ℤ) - 1 := abs_le.mpr ⟨by omega, by omega⟩; linarith)
        (by omega)
      symm
      rw [show (n : ℤ) - 2 * (r : ℤ) - 1 = -(r : ℤ) + ((n - r : ℕ) : ℤ) - 1 by omega,
          show (-1 : ℤ) = (n : ℤ) - (r : ℤ) - ((n - r : ℕ) : ℤ) - 1 by omega,
          show (n : ℤ) - 2 * (r : ℤ) = -(r : ℤ) + ((n - r : ℕ) : ℤ) by omega,
          show (0 : ℤ) = (n : ℤ) - (r : ℤ) - ((n - r : ℕ) : ℤ) by omega]
      exact h
    exact ⟨hEq1, hEq2, hEq3, hEq4⟩

/-! #### Wavefront propagation of rhombus inequalities (W1, W2, W3) -/

-- W1(c): t = c + i - j, rectangle [0, Imax] x [0, Jmax] where Imax = (n - c)/2, Jmax = (n + c)/2
private def W1_E1 (H : ℕ → ℕ → ℤ → ℤ) (c : ℤ) (i j : ℕ) : Prop :=
  let t := c + i - j
  H i j t + H (i + 1) j (t + 1) ≥ H i (j + 1) (t + 1) + H (i + 1) (j - 1) t

private def W1_E2 (H : ℕ → ℕ → ℤ → ℤ) (c : ℤ) (i j : ℕ) : Prop :=
  let t := c + i - j
  H i j t + H i (j + 1) (t - 1) ≥ H (i - 1) (j + 1) t + H (i + 1) j (t - 1)

private def W1_E3 (H : ℕ → ℕ → ℤ → ℤ) (c : ℤ) (i j : ℕ) : Prop :=
  let t := c + i - j
  H i j t + H (i + 1) (j + 1) t ≥ H i (j + 1) (t + 1) + H (i + 1) j (t - 1)

private def W1_All (n : ℕ) (H : ℕ → ℕ → ℤ → ℤ) (c : ℤ) : Prop :=
  let Imax := ((n : ℤ) - c).toNat / 2
  let Jmax := ((n : ℤ) + c).toNat / 2
  (∀ i < Imax, ∀ j, 1 ≤ j → j ≤ Jmax → W1_E1 H c i j) ∧
  (∀ i, 1 ≤ i → i ≤ Imax → ∀ j < Jmax, W1_E2 H c i j) ∧
  (∀ i < Imax, ∀ j < Jmax, W1_E3 H c i j)

private lemma w1_lower_right {n : ℕ} {H : ℕ → ℕ → ℤ → ℤ} (hH : IsOct n H)
    {c : ℤ} (hc : |c| < n) (hcp : (c + n) % 2 = 0)
    {i j : ℕ} (hi : i < ((n : ℤ) - c).toNat / 2) (hj : j < ((n : ℤ) + c).toNat / 2) :
    W1_E3 H c i j ↔ (1 ≤ j → W1_E1 H c i j) ∧ W1_E2 H c (i + 1) j := by
  have hca := abs_lt.mp hc
  set t := c + i - j
  have ht1 : InTet n (i + 1) j (t + 1) := ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩
  have ht2 : InTet n (i + 1) j (t - 1) := ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩
  have ho := hH (i + 1) j (t + 1) ht1 (by simpa [show t + 1 - 2 = t - 1 by ring] using ht2)
  have hts : t + 1 - 1 = t := by ring
  have hts2 : t + 1 - 2 = t - 1 := by ring
  rw [hts, hts2] at ho
  unfold W1_E3 W1_E1 W1_E2
  have ht_eq : c + ((i + 1 : ℕ) : ℤ) - j = t + 1 := by push_cast; ring
  have ht_eq' : c + (i : ℤ) - (j : ℤ) = t := rfl
  simp only [ht_eq, ht_eq', show t + 1 - 1 = t by ring, show i + 1 - 1 = i by omega,
    show i + 1 + 1 = i + 2 by omega]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [show ¬ (i + 1 = 0 ∧ (0 : ℕ) = 0) by omega, Nat.succ_ne_zero, false_and, and_false, if_false, if_true,
      Nat.add_sub_cancel, show i + 1 + 1 = i + 2 by omega] at ho
    constructor
    · intro h3; refine ⟨fun h => by omega, by linarith⟩
    · rintro ⟨_, h2⟩; linarith
  · have hj1 : 1 ≤ j := by omega
    simp only [show ¬ (i + 1 = 0 ∧ j = 0) by omega, show ¬ j = 0 by omega,
      show ¬ i + 1 = 0 by omega, Nat.succ_ne_zero, false_and, and_false, if_false,
      Nat.add_sub_cancel, show i + 1 + 1 = i + 2 by omega] at ho
    constructor
    · intro h3
      refine ⟨fun _ => ?_, ?_⟩
      · have := le_max_right (H i j t + H (i + 2) j t) (H (i + 1) (j - 1) t + H (i + 1) (j + 1) t)
        linarith
      · have := le_max_left (H i j t + H (i + 2) j t) (H (i + 1) (j - 1) t + H (i + 1) (j + 1) t)
        linarith
    · rintro ⟨h1, h2⟩
      have h1' := h1 hj1
      have hmax : max (H i j t + H (i + 2) j t) (H (i + 1) (j - 1) t + H (i + 1) (j + 1) t) ≤
          H i j t + H (i + 1) (j + 1) t + H (i + 1) j (t + 1) - H i (j + 1) (t + 1) := by
        apply max_le <;> linarith
      linarith

private lemma w1_upper_left {n : ℕ} {H : ℕ → ℕ → ℤ → ℤ} (hH : IsOct n H)
    {c : ℤ} (hc : |c| < n) (hcp : (c + n) % 2 = 0)
    {i j : ℕ} (hi : i < ((n : ℤ) - c).toNat / 2) (hj : j < ((n : ℤ) + c).toNat / 2) :
    W1_E3 H c i j ↔ (1 ≤ i → W1_E2 H c i j) ∧ W1_E1 H c i (j + 1) := by
  have hca := abs_lt.mp hc
  set t := c + i - j
  have ht1 : InTet n i (j + 1) (t + 1) := ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩
  have ht2 : InTet n i (j + 1) (t - 1) := ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩
  have ho := hH i (j + 1) (t + 1) ht1 (by simpa [show t + 1 - 2 = t - 1 by ring] using ht2)
  have hts : t + 1 - 1 = t := by ring
  have hts2 : t + 1 - 2 = t - 1 := by ring
  rw [hts, hts2] at ho
  unfold W1_E3 W1_E1 W1_E2
  have ht_eq : c + (i : ℤ) - ((j + 1 : ℕ) : ℤ) = t - 1 := by push_cast; ring
  have ht_eq' : c + (i : ℤ) - (j : ℤ) = t := rfl
  simp only [ht_eq, ht_eq', show t - 1 + 1 = t by ring, show j + 1 - 1 = j by omega,
    show j + 1 + 1 = j + 2 by omega]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [show ¬ ((0 : ℕ) = 0 ∧ j + 1 = 0) by omega, show ¬ j + 1 = 0 by omega,
      Nat.succ_ne_zero, false_and, and_false, if_false, if_true,
      Nat.add_sub_cancel, show j + 1 + 1 = j + 2 by omega] at ho
    constructor
    · intro h3; refine ⟨fun h => by omega, by linarith⟩
    · rintro ⟨_, h1⟩; linarith
  · have hi1 : 1 ≤ i := by omega
    simp only [show ¬ (i = 0 ∧ j + 1 = 0) by omega, show ¬ j + 1 = 0 by omega,
      show ¬ i = 0 by omega, Nat.succ_ne_zero, false_and, and_false, if_false,
      Nat.add_sub_cancel, show j + 1 + 1 = j + 2 by omega] at ho
    constructor
    · intro h3
      refine ⟨fun _ => ?_, ?_⟩
      · have := le_max_left (H (i - 1) (j + 1) t + H (i + 1) (j + 1) t) (H i j t + H i (j + 2) t)
        linarith
      · have := le_max_right (H (i - 1) (j + 1) t + H (i + 1) (j + 1) t) (H i j t + H i (j + 2) t)
        linarith
    · rintro ⟨h2, h1⟩
      have h2' := h2 hi1
      have hmax : max (H (i - 1) (j + 1) t + H (i + 1) (j + 1) t) (H i j t + H i (j + 2) t) ≤
          H i j t + H (i + 1) (j + 1) t + H i (j + 1) (t - 1) - H (i + 1) j (t - 1) := by
        apply max_le <;> linarith
      linarith

private lemma w1_of_hiveBottom {n : ℕ} {H : ℕ → ℕ → ℤ → ℤ} (hH : IsOct n H)
    {c : ℤ} (hc : |c| < n) (hcp : (c + n) % 2 = 0)
    (hbot : ∀ i < ((n : ℤ) - c).toNat / 2, W1_E1 H c i (((n : ℤ) + c).toNat / 2)) :
    W1_All n H c := by
  have hca := abs_lt.mp hc
  set Imax := ((n : ℤ) - c).toNat / 2
  set Jmax := ((n : ℤ) + c).toNat / 2
  -- Prove by induction on d = Jmax - j that row j has E1 (if j>=1), E2, E3!
  suffices hrow : ∀ d ≤ Jmax,
      (∀ i < Imax, 1 ≤ Jmax - d → W1_E1 H c i (Jmax - d)) ∧
      (d ≠ 0 → (∀ i, 1 ≤ i → i ≤ Imax → W1_E2 H c i (Jmax - d)) ∧
               (∀ i < Imax, W1_E3 H c i (Jmax - d))) by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi j hj1 hjJ
      have := (hrow (Jmax - j) (by omega)).1 i hi (by omega)
      rwa [show Jmax - (Jmax - j) = j by omega] at this
    · intro i hi1 hiI j hjJ
      have := ((hrow (Jmax - j) (by omega)).2 (by omega)).1 i hi1 hiI
      rwa [show Jmax - (Jmax - j) = j by omega] at this
    · intro i hi j hjJ
      have := ((hrow (Jmax - j) (by omega)).2 (by omega)).2 i hi
      rwa [show Jmax - (Jmax - j) = j by omega] at this
  intro d
  induction d with
  | zero =>
    intro _
    exact ⟨fun i hi _ => by simpa using hbot i hi, fun h0 => (h0 rfl).elim⟩
  | succ d' ih =>
    intro hd
    have hprev := (ih (by omega)).1
    set j := Jmax - (d' + 1)
    have hj_lt : j < Jmax := by omega
    have hj_succ : j + 1 = Jmax - d' := by omega
    -- Induct on i from 0 to Imax - 1 along row j!
    have hscan : ∀ k ≤ Imax,
        (∀ i < k, (1 ≤ j → W1_E1 H c i j) ∧ W1_E3 H c i j) ∧
        (1 ≤ k → W1_E2 H c k j) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨fun _ h => by omega, fun h => by omega⟩
      | succ k' ihk =>
        intro hk
        have hprev_k := ihk (by omega)
        have he1_up : W1_E1 H c k' (j + 1) := by
          rw [hj_succ]; exact hprev k' (by omega) (by omega)
        have he3 : W1_E3 H c k' j := (w1_upper_left hH hc hcp (by omega) hj_lt).mpr
          ⟨fun hk1 => hprev_k.2 hk1, he1_up⟩
        have ⟨he1_cur, he2_next⟩ := (w1_lower_right hH hc hcp (by omega) hj_lt).mp he3
        refine ⟨fun i hi => ?_, fun _ => he2_next⟩
        by_cases hik : i = k'
        · subst hik; exact ⟨he1_cur, he3⟩
        · exact hprev_k.1 i (by omega)
    have hfull := hscan Imax le_rfl
    refine ⟨fun i hi hj1 => (hfull.1 i hi).1 hj1, fun _ => ⟨?_, fun i hi => (hfull.1 i hi).2⟩⟩
    intro i hi1 hiI
    exact (hscan i hiI).2 hi1

private lemma w1_of_skepTop {n : ℕ} {H : ℕ → ℕ → ℤ → ℤ} (hH : IsOct n H)
    {c : ℤ} (hc : |c| < n) (hcp : (c + n) % 2 = 0)
    (h1 : ∀ i < ((n : ℤ) - c).toNat / 2, ∀ j, 1 ≤ j → j ≤ ((n : ℤ) + c).toNat / 2 →
      (j : ℤ) - i = c → W1_E1 H c i j)
    (h2 : ∀ i, 1 ≤ i → i ≤ ((n : ℤ) - c).toNat / 2 → ∀ j, j < ((n : ℤ) + c).toNat / 2 →
      (j : ℤ) - i = c - 1 → W1_E2 H c i j) :
    W1_All n H c := by
  have hca := abs_lt.mp hc
  set Imax := ((n : ℤ) - c).toNat / 2
  set Jmax := ((n : ℤ) + c).toNat / 2
  have hJI : (Jmax : ℤ) - Imax = c := by omega
  let Diag (d : ℤ) : Prop :=
    (∀ i < Imax, ∀ j, 1 ≤ j → j ≤ Jmax → (j : ℤ) - i = d → W1_E1 H c i j) ∧
    (∀ i, 1 ≤ i → i ≤ Imax → ∀ j < Jmax, (j : ℤ) - i = d - 1 → W1_E2 H c i j)
  have hbase : Diag c := ⟨h1, h2⟩
  have hup : ∀ k : ℕ, Diag (c + k) := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k' ih =>
      set d := c + k'
      have hd_ge : c ≤ d := by omega
      have hE3 : ∀ i < Imax, ∀ j < Jmax, (j : ℤ) - i = d → W1_E3 H c i j := by
        intro i hi j hj hji
        exact (w1_lower_right hH hc hcp hi hj).mpr
          ⟨fun hj1 => ih.1 i hi j hj1 (le_of_lt hj) hji,
           ih.2 (i + 1) (by omega) (by omega) j hj (by omega)⟩
      refine ⟨?_, ?_⟩
      · intro i hi j hj1 hjJ hji
        have h3 := hE3 i hi (j - 1) (by omega) (by omega)
        have := ((w1_upper_left hH hc hcp hi (by omega)).mp h3).2
        rwa [show j - 1 + 1 = j by omega] at this
      · intro i hi1 hiI j hjJ hji
        have hi_lt : i < Imax := by omega
        have h3 := hE3 i hi_lt j hjJ (by omega)
        exact ((w1_upper_left hH hc hcp hi_lt hjJ).mp h3).1 hi1
  have hdn : ∀ k : ℕ, Diag (c - k) := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k' ih =>
      set d := c - k'
      have hd_le : d ≤ c := by omega
      have hE3 : ∀ i < Imax, ∀ j < Jmax, (j : ℤ) - i = d - 1 → W1_E3 H c i j := by
        intro i hi j hj hji
        exact (w1_upper_left hH hc hcp hi hj).mpr
          ⟨fun hi1 => ih.2 i hi1 (le_of_lt hi) j hj hji,
           ih.1 i hi (j + 1) (by omega) (by omega) (by omega)⟩
      refine ⟨?_, ?_⟩
      · intro i hi j hj1 hjJ hji
        have hj_lt : j < Jmax := by omega
        have h3 := hE3 i hi j hj_lt (by omega)
        exact ((w1_lower_right hH hc hcp hi hj_lt).mp h3).1 hj1
      · intro i hi1 hiI j hjJ hji
        have h3 := hE3 (i - 1) (by omega) j hjJ (by omega)
        have := ((w1_lower_right hH hc hcp (by omega) hjJ).mp h3).2
        rwa [show i - 1 + 1 = i by omega] at this
  have hallD : ∀ d : ℤ, Diag d := by
    intro d
    by_cases hdc : c ≤ d
    · have := hup (d - c).toNat
      rwa [show c + ((d - c).toNat : ℤ) = d by omega] at this
    · have := hdn (c - d).toNat
      rwa [show c - ((c - d).toNat : ℤ) = d by omega] at this
  refine ⟨fun i hi j hj1 hjJ => (hallD ((j : ℤ) - i)).1 i hi j hj1 hjJ rfl,
          fun i hi1 hiI j hjJ => (hallD ((j : ℤ) - i + 1)).2 i hi1 hiI j hjJ (by ring),
          fun i hi j hj => (w1_lower_right hH hc hcp hi hj).mpr
            ⟨fun hj1 => (hallD ((j : ℤ) - i)).1 i hi j hj1 (le_of_lt hj) rfl,
             (hallD ((j : ℤ) - i)).2 (i + 1) (by omega) (by omega) j hj (by omega)⟩⟩

-- W3+(c): t = c + i + j, triangle i + j <= K = (n - c)/2
private def W3p_P1 (H : ℕ → ℕ → ℤ → ℤ) (c : ℤ) (i j : ℕ) : Prop :=
  let t := c + i + j
  H i j t + H (i + 1) j (t + 1) ≥ H i (j - 1) (t + 1) + H (i + 1) (j + 1) t

private def W3p_P2 (H : ℕ → ℕ → ℤ → ℤ) (c : ℤ) (i j : ℕ) : Prop :=
  let t := c + i + j
  H i j t + H i (j + 1) (t + 1) ≥ H (i - 1) j (t + 1) + H (i + 1) (j + 1) t

private def W3p_P3 (H : ℕ → ℕ → ℤ → ℤ) (c : ℤ) (i j : ℕ) : Prop :=
  let t := c + i + j
  H i (j + 1) (t + 1) + H (i + 1) j (t + 1) ≥ H i j (t + 2) + H (i + 1) (j + 1) t

private def W3p_Level (H : ℕ → ℕ → ℤ → ℤ) (c : ℤ) (s : ℕ) : Prop :=
  ∀ i j : ℕ, i + j = s → W3p_P3 H c i j

private lemma w3p_lower_tri {n : ℕ} {H : ℕ → ℕ → ℤ → ℤ} (hH : IsOct n H)
    {c : ℤ} (hc : |c| < n) (hcp : (c + n) % 2 = 0)
    {i j : ℕ} (hij : i + j < ((n : ℤ) - c).toNat / 2) :
    W3p_P3 H c i j ↔
      (if i = 0 ∧ j = 0 then H 0 0 c ≥ H 1 1 c
       else (1 ≤ j → W3p_P1 H c i j) ∧ (1 ≤ i → W3p_P2 H c i j)) := by
  have hca := abs_lt.mp hc
  set t := c + i + j
  have ht1 : InTet n i j (t + 2) := ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩
  have ht2 : InTet n i j t := ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩
  have ho := hH i j (t + 2) ht1 (by simpa [show t + 2 - 2 = t by ring] using ht2)
  rw [show t + 2 - 1 = t + 1 by ring, show t + 2 - 2 = t by ring] at ho
  unfold W3p_P3 W3p_P1 W3p_P2
  change H i (j + 1) (t + 1) + H (i + 1) j (t + 1) ≥ H i j (t + 2) + H (i + 1) (j + 1) t ↔ _
  by_cases h00 : i = 0 ∧ j = 0
  · rcases h00 with ⟨rfl, rfl⟩
    simp only [and_self, if_true] at ho ⊢
    have htc : t = c := by dsimp [t]; ring
    rw [htc] at ho ⊢
    constructor <;> intro h <;> linarith
  · simp only [h00, if_false] at ho ⊢
    by_cases hj0 : j = 0
    · subst hj0
      have hi1 : 1 ≤ i := by omega
      simp only [if_true] at ho
      constructor
      · intro h3; refine ⟨fun h => by omega, fun _ => by linarith⟩
      · rintro ⟨_, h2⟩; have := h2 hi1; linarith
    · by_cases hi0 : i = 0
      · subst hi0
        have hj1 : 1 ≤ j := by omega
        simp only [hj0, if_false, if_true] at ho
        constructor
        · intro h3; refine ⟨fun _ => by linarith, fun h => by omega⟩
        · rintro ⟨h1, _⟩; have := h1 hj1; linarith
      · have hi1 : 1 ≤ i := by omega
        have hj1 : 1 ≤ j := by omega
        simp only [hj0, hi0, if_false] at ho
        constructor
        · intro h3
          refine ⟨fun _ => ?_, fun _ => ?_⟩
          · have := le_max_right (H (i - 1) j (t + 1) + H (i + 1) j (t + 1))
              (H i (j - 1) (t + 1) + H i (j + 1) (t + 1))
            linarith
          · have := le_max_left (H (i - 1) j (t + 1) + H (i + 1) j (t + 1))
              (H i (j - 1) (t + 1) + H i (j + 1) (t + 1))
            linarith
        · rintro ⟨h1, h2⟩
          have h1' := h1 hj1
          have h2' := h2 hi1
          have hmax : max (H (i - 1) j (t + 1) + H (i + 1) j (t + 1))
              (H i (j - 1) (t + 1) + H i (j + 1) (t + 1)) ≤
              H i (j + 1) (t + 1) + H (i + 1) j (t + 1) + H i j t - H (i + 1) (j + 1) t := by
            apply max_le <;> linarith
          linarith

private lemma w3p_upper_tri {n : ℕ} {H : ℕ → ℕ → ℤ → ℤ} (hH : IsOct n H)
    {c : ℤ} (hc : |c| < n) (hcp : (c + n) % 2 = 0)
    {i j : ℕ} (hij : i + j + 1 < ((n : ℤ) - c).toNat / 2) :
    W3p_P3 H c i j ↔ W3p_P1 H c i (j + 1) ∧ W3p_P2 H c (i + 1) j := by
  have hca := abs_lt.mp hc
  have hca := abs_lt.mp hc
  set t := c + i + j
  have ht1 : InTet n (i + 1) (j + 1) (t + 2) := ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩
  have ht2 : InTet n (i + 1) (j + 1) t := ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩
  have ho := hH (i + 1) (j + 1) (t + 2) ht1 (by simpa [show t + 2 - 2 = t by ring] using ht2)
  rw [show t + 2 - 1 = t + 1 by ring, show t + 2 - 2 = t by ring] at ho
  simp only [show ¬ (i + 1 = 0 ∧ j + 1 = 0) by omega, show ¬ j + 1 = 0 by omega,
    show ¬ i + 1 = 0 by omega, and_false, if_false,
    show i + 1 - 1 = i by omega, show j + 1 - 1 = j by omega,
    show i + 1 + 1 = i + 2 by omega, show j + 1 + 1 = j + 2 by omega] at ho
  unfold W3p_P3 W3p_P1 W3p_P2
  have e1 : c + (i : ℤ) + ((j + 1 : ℕ) : ℤ) = t + 1 := by push_cast; ring
  have e2 : c + ((i + 1 : ℕ) : ℤ) + (j : ℤ) = t + 1 := by push_cast; ring
  have e0 : c + (i : ℤ) + (j : ℤ) = t := rfl
  simp only [e0, e1, e2, show t + 1 + 1 = t + 2 by ring, show i + 1 - 1 = i by omega,
    show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega, show i + 1 + 1 = i + 2 by omega]
  constructor
  · intro h3
    refine ⟨?_, ?_⟩
    · have := le_max_right (H i (j + 1) (t + 1) + H (i + 2) (j + 1) (t + 1))
        (H (i + 1) j (t + 1) + H (i + 1) (j + 2) (t + 1))
      linarith
    · have := le_max_left (H i (j + 1) (t + 1) + H (i + 2) (j + 1) (t + 1))
        (H (i + 1) j (t + 1) + H (i + 1) (j + 2) (t + 1))
      linarith
  · rintro ⟨h1, h2⟩
    have hmax : max (H i (j + 1) (t + 1) + H (i + 2) (j + 1) (t + 1))
        (H (i + 1) j (t + 1) + H (i + 1) (j + 2) (t + 1)) ≤
        H i (j + 1) (t + 1) + H (i + 1) j (t + 1) + H (i + 1) (j + 1) (t + 2) - H i j (t + 2) := by
      apply max_le <;> linarith
    linarith

private lemma w3p_level_equiv {n : ℕ} {H : ℕ → ℕ → ℤ → ℤ} (hH : IsOct n H)
    {c : ℤ} (hc : |c| < n) (hcp : (c + n) % 2 = 0) :
    ∀ s < ((n : ℤ) - c).toNat / 2, W3p_Level H c s ↔ H 0 0 c ≥ H 1 1 c := by
  intro s
  induction s with
  | zero =>
    intro hs
    constructor
    · intro hL
      have := (w3p_lower_tri hH hc hcp (i := 0) (j := 0) (by omega)).mp (hL 0 0 rfl)
      simpa using this
    · intro h00 i j hij
      have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi hj
      exact (w3p_lower_tri hH hc hcp (i := 0) (j := 0) (by omega)).mpr (by simpa using h00)
  | succ s' ih =>
    intro hs
    rw [← ih (by omega)]
    constructor
    · intro hL1 i j hij
      have h1 : W3p_P1 H c i (j + 1) := by
        have := (w3p_lower_tri hH hc hcp (i := i) (j := j + 1) (by omega)).mp (hL1 i (j + 1) (by omega))
        simp only [show ¬ (i = 0 ∧ j + 1 = 0) by omega, if_false] at this
        exact this.1 (by omega)
      have h2 : W3p_P2 H c (i + 1) j := by
        have := (w3p_lower_tri hH hc hcp (i := i + 1) (j := j) (by omega)).mp (hL1 (i + 1) j (by omega))
        simp only [show ¬ (i + 1 = 0 ∧ j = 0) by omega, if_false] at this
        exact this.2 (by omega)
      exact (w3p_upper_tri hH hc hcp (by omega)).mpr ⟨h1, h2⟩
    · intro hL0 i j hij
      refine (w3p_lower_tri hH hc hcp (by omega)).mpr ?_
      simp only [show ¬ (i = 0 ∧ j = 0) by omega, if_false]
      refine ⟨fun hj1 => ?_, fun hi1 => ?_⟩
      · have h := ((w3p_upper_tri hH hc hcp (i := i) (j := j - 1) (by omega)).mp
          (hL0 i (j - 1) (by omega))).1
        rwa [show j - 1 + 1 = j by omega] at h
      · have h := ((w3p_upper_tri hH hc hcp (i := i - 1) (j := j) (by omega)).mp
          (hL0 (i - 1) j (by omega))).2
        rwa [show i - 1 + 1 = i by omega] at h

/-- All wavefront rhombus inequalities on `T_n`. -/
private def AllRhombi (n : ℕ) (H : ℕ → ℕ → ℤ → ℤ) : Prop :=
  (∀ c : ℤ, |c| < n → (c + n) % 2 = 0 → W1_All n H c) ∧
  (∀ c : ℤ, |c| < n → (c + n) % 2 = 0 → W1_All n (octFlip H) c) ∧
  (∀ c : ℤ, |c| < n → (c + n) % 2 = 0 → H 0 0 c ≥ H 1 1 c)

private lemma allRhombi_flip {n : ℕ} {H : ℕ → ℕ → ℤ → ℤ} (hR : AllRhombi n H) :
    AllRhombi n (octFlip H) := by
  have hff : octFlip (octFlip H) = H := by funext i j t; simp [octFlip]
  refine ⟨hR.2.1, by rw [hff]; exact hR.1, fun c hc hcp => ?_⟩
  exact hR.2.2 (-c) (by rwa [abs_neg]) (by omega)

private lemma hiveBottom_imp_allRhombi {n : ℕ} {H : ℕ → ℕ → ℤ → ℤ} (hH : IsOct n H)
    (hh : IsHive n (fun i j => H i j ((i : ℤ) + j - n))) :
    AllRhombi n H := by
  refine ⟨?_, ?_, ?_⟩
  · -- W1_All H c from Hive H-III on S_hive^bottom
    intro c hc hcp
    apply w1_of_hiveBottom hH hc hcp
    intro i hi
    set Jmax := ((n : ℤ) + c).toNat / 2
    have hca := abs_lt.mp hc
    have h3 := hh.2.2 i Jmax (by omega) (by omega)
    dsimp only at h3
    unfold W1_E1
    have et : c + (i : ℤ) - (Jmax : ℤ) = (i : ℤ) + (Jmax : ℤ) - (n : ℤ) := by omega
    rw [et]
    have e1 : ((i + 1 : ℕ) : ℤ) + (Jmax : ℤ) - (n : ℤ) = (i : ℤ) + (Jmax : ℤ) - (n : ℤ) + 1 := by push_cast; ring
    have e2 : ((i + 1 : ℕ) : ℤ) + ((Jmax - 1 : ℕ) : ℤ) - (n : ℤ) = (i : ℤ) + (Jmax : ℤ) - (n : ℤ) := by omega
    have e3 : (i : ℤ) + ((Jmax + 1 : ℕ) : ℤ) - (n : ℤ) = (i : ℤ) + (Jmax : ℤ) - (n : ℤ) + 1 := by push_cast; ring
    rw [e1, e2, e3] at h3
    linarith
  · -- W1_All (octFlip H) c from Hive H-II on S_hive^bottom (via W2!)
    -- Notice on S_hive^bottom, H-II is at t = i + j - n, so in octFlip H it's at t' = n - i - j (S_hive^top)!
    -- Wait: W1_E2 (octFlip H) c Imax j is H-II on S_hive^bottom!
    -- Even simpler: by symmetry (i, j) <-> (j, i) of IsOct + Hive H-II <-> H-III!
    intro c hc hcp
    let Hsw (i j : ℕ) (t : ℤ) : ℤ := H j i t
    have hHsw : IsOct n Hsw := by
      intro i j t ht1 ht2
      have ho := hH j i t ⟨by rcases ht1 with ⟨ha, _⟩; convert ha using 1; ring, by rcases ht1 with ⟨_, hb⟩; omega⟩
        ⟨by rcases ht2 with ⟨ha, _⟩; convert ha using 1; ring, by rcases ht2 with ⟨_, hb⟩; omega⟩
      dsimp only [Hsw]
      by_cases h00 : i = 0 ∧ j = 0
      · rcases h00 with ⟨rfl, rfl⟩; simp at ho ⊢; linarith
      · by_cases hj0 : j = 0
        · subst hj0
          simp only [h00, if_false, if_true, show ¬ (0 = 0 ∧ i = 0) by omega,
            show ¬ i = 0 by omega] at ho ⊢
          exact ho
        · by_cases hi0 : i = 0
          · subst hi0
            simp only [h00, hj0, if_false, if_true, show ¬ (j = 0 ∧ 0 = 0) by omega] at ho ⊢
            exact ho
          · simp only [h00, hj0, hi0, if_false, show ¬ (j = 0 ∧ i = 0) by omega] at ho ⊢
            rw [max_comm] at ho; exact ho
    have hW1sw : W1_All n Hsw (-c) := by
      apply w1_of_hiveBottom hHsw (by rwa [abs_neg]) (by omega)
      intro j hj
      set Imax := ((n : ℤ) - c).toNat / 2
      have hca := abs_lt.mp hc
      have h2 := hh.2.1 Imax j (by omega) (by omega)
      dsimp only at h2
      unfold W1_E1; dsimp only [Hsw]
      have hsub_neg : (n : ℤ) + -c = (n : ℤ) - c := by ring
      rw [hsub_neg]
      have et : -c + (j : ℤ) - (Imax : ℤ) = (Imax : ℤ) + (j : ℤ) - (n : ℤ) := by omega
      rw [et]
      have e1 : (Imax : ℤ) + ((j + 1 : ℕ) : ℤ) - (n : ℤ) = (Imax : ℤ) + (j : ℤ) - (n : ℤ) + 1 := by push_cast; ring
      have e2 : ((Imax - 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) - (n : ℤ) = (Imax : ℤ) + (j : ℤ) - (n : ℤ) := by omega
      have e3 : ((Imax + 1 : ℕ) : ℤ) + (j : ℤ) - (n : ℤ) = (Imax : ℤ) + (j : ℤ) - (n : ℤ) + 1 := by push_cast; ring
      rw [e1, e2, e3] at h2
      linarith
    -- Translate W1_All n Hsw (-c) directly to W1_All n (octFlip H) c!
    refine ⟨?_, ?_, ?_⟩
    · intro i hi j hj1 hjJ
      have h := hW1sw.2.1 j hj1 (by omega) i (by omega)
      unfold W1_E2 at h; unfold W1_E1; dsimp only [Hsw, octFlip] at h ⊢
      have e1 : -(c + (i : ℤ) - (j : ℤ)) = -c + (j : ℤ) - (i : ℤ) := by ring
      have e2 : -(c + (i : ℤ) - (j : ℤ) + 1) = -c + (j : ℤ) - (i : ℤ) - 1 := by ring
      rw [e1, e2]; linarith
    · intro i hi1 hiI j hjJ
      have h := hW1sw.1 j (by omega) i hi1 (by omega)
      unfold W1_E1 at h; unfold W1_E2; dsimp only [Hsw, octFlip] at h ⊢
      have e1 : -(c + (i : ℤ) - (j : ℤ)) = -c + (j : ℤ) - (i : ℤ) := by ring
      have e2 : -(c + (i : ℤ) - (j : ℤ) - 1) = -c + (j : ℤ) - (i : ℤ) + 1 := by ring
      rw [e1, e2]; linarith
    · intro i hi j hj
      have h := hW1sw.2.2 j (by omega) i (by omega)
      unfold W1_E3 at h ⊢; dsimp only [Hsw, octFlip] at h ⊢
      have e1 : -(c + (i : ℤ) - (j : ℤ)) = -c + (j : ℤ) - (i : ℤ) := by ring
      have e2 : -(c + (i : ℤ) - (j : ℤ) + 1) = -c + (j : ℤ) - (i : ℤ) - 1 := by ring
      have e3 : -(c + (i : ℤ) - (j : ℤ) - 1) = -c + (j : ℤ) - (i : ℤ) + 1 := by ring
      rw [e1, e2, e3]; linarith
  · -- H 0 0 c >= H 1 1 c from Hive H-I on S_hive^bottom via w3p_level_equiv on octFlip H!
    intro c hc hcp
    have hFlip := isOct_flip hH
    set K := ((n : ℤ) + c).toNat / 2
    have hca := abs_lt.mp hc
    have hKpos : 1 ≤ K := by omega
    have hL : W3p_Level (octFlip H) (-c) (K - 1) := by
      intro i j hij
      have h1 := hh.1 i j (by omega)
      dsimp only at h1
      unfold W3p_P3; dsimp only [octFlip]
      have et1 : -(-c + (i : ℤ) + (j : ℤ) + 1) = (i : ℤ) + (j : ℤ) - (n : ℤ) + 1 := by omega
      have et2 : -(-c + (i : ℤ) + (j : ℤ) + 2) = (i : ℤ) + (j : ℤ) - (n : ℤ) := by omega
      have et0 : -(-c + (i : ℤ) + (j : ℤ)) = (i : ℤ) + (j : ℤ) - (n : ℤ) + 2 := by omega
      rw [et1, et2, et0]
      have e1 : ((i + 1 : ℕ) : ℤ) + (j : ℤ) - (n : ℤ) = (i : ℤ) + (j : ℤ) - (n : ℤ) + 1 := by push_cast; ring
      have e2 : (i : ℤ) + ((j + 1 : ℕ) : ℤ) - (n : ℤ) = (i : ℤ) + (j : ℤ) - (n : ℤ) + 1 := by push_cast; ring
      have e3 : ((i + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) - (n : ℤ) = (i : ℤ) + (j : ℤ) - (n : ℤ) + 2 := by push_cast; ring
      rw [e1, e2, e3] at h1
      linarith
    have h0 := (w3p_level_equiv hFlip (c := -c) (by rwa [abs_neg]) (by omega) (K - 1) (by omega)).mp hL
    simpa [octFlip] using h0

private lemma skepTop_imp_allRhombi {n : ℕ} {H : ℕ → ℕ → ℤ → ℤ} (hH : IsOct n H)
    (hg : IsSkep n (fun i j => H i j (if (i + j + n) % 2 = 0 then 0 else 1))) :
    AllRhombi n H := by
  let g (i j : ℕ) := H i j (if (i + j + n) % 2 = 0 then 0 else 1)
  have hval0 : ∀ i j, (i + j + n) % 2 = 0 → H i j 0 = g i j := fun i j hp => by simp [g, hp]
  have hval1 : ∀ i j, (i + j + n) % 2 = 1 → H i j 1 = g i j := fun i j hp => by simp [g, hp]
  refine ⟨?_, ?_, ?_⟩
  · -- W1_All H c from Skep ineqs #3 and #4!
    intro c hc hcp
    apply w1_of_skepTop hH hc hcp
    · intro i hi j hj1 hjJ hji
      unfold W1_E1; dsimp only
      have et : c + (i : ℤ) - (j : ℤ) = 0 := by omega
      rw [et, zero_add]
      rw [hval0 i j (by omega), hval1 (i + 1) j (by omega),
          hval1 i (j + 1) (by omega), hval0 (i + 1) (j - 1) (by omega)]
      have h3 := hg.2.2.1 i (j + 1) (by omega) (by omega)
      have e1 : j + 1 - 1 = j := by omega
      have e2 : j + 1 - 2 = j - 1 := by omega
      rw [e1, e2] at h3
      linarith
    · intro i hi1 hiI j hjJ hji
      unfold W1_E2; dsimp only
      have et : c + (i : ℤ) - (j : ℤ) = 1 := by omega
      rw [et, sub_self]
      rw [hval1 i j (by omega), hval0 i (j + 1) (by omega),
          hval1 (i - 1) (j + 1) (by omega), hval0 (i + 1) j (by omega)]
      have h4' := hg.2.2.2.1 (i - 1) (j + 1) (by omega) (by omega)
      have e1 : i - 1 + 1 = i := by omega
      have e2 : i - 1 + 2 = i + 1 := by omega
      have e3 : j + 1 - 1 = j := by omega
      rw [e1, e2, e3] at h4'
      linarith
  · -- W1_All (octFlip H) c via swapped Hsw i j t := H j i t on S_skep^top!
    intro c hc hcp
    let Hsw (i j : ℕ) (t : ℤ) : ℤ := H j i t
    have hHsw : IsOct n Hsw := by
      intro i j t ht1 ht2
      have ho := hH j i t ⟨by rcases ht1 with ⟨ha, _⟩; convert ha using 1; ring, by rcases ht1 with ⟨_, hb⟩; omega⟩
        ⟨by rcases ht2 with ⟨ha, _⟩; convert ha using 1; ring, by rcases ht2 with ⟨_, hb⟩; omega⟩
      dsimp only [Hsw]
      by_cases h00 : i = 0 ∧ j = 0
      · rcases h00 with ⟨rfl, rfl⟩; simp at ho ⊢; linarith
      · by_cases hj0 : j = 0
        · subst hj0
          simp only [h00, if_false, if_true, show ¬ (0 = 0 ∧ i = 0) by omega,
            show ¬ i = 0 by omega] at ho ⊢
          exact ho
        · by_cases hi0 : i = 0
          · subst hi0
            simp only [h00, hj0, if_false, if_true, show ¬ (j = 0 ∧ 0 = 0) by omega] at ho ⊢
            exact ho
          · simp only [h00, hj0, hi0, if_false, show ¬ (j = 0 ∧ i = 0) by omega] at ho ⊢
            rw [max_comm] at ho; exact ho
    have hW1sw : W1_All n Hsw (-c) := by
      apply w1_of_skepTop hHsw (by rwa [abs_neg]) (by omega)
      · intro i hi j hj1 hjJ hji
        unfold W1_E1; dsimp only [Hsw]
        have et : -c + (i : ℤ) - (j : ℤ) = 0 := by omega
        rw [et, zero_add]
        rw [hval0 j i (by omega), hval1 j (i + 1) (by omega),
            hval1 (j + 1) i (by omega), hval0 (j - 1) (i + 1) (by omega)]
        have h4 := hg.2.2.2.1 (j - 1) (i + 1) (by omega) (by omega)
        have e1 : j - 1 + 1 = j := by omega
        have e2 : j - 1 + 2 = j + 1 := by omega
        have e3 : i + 1 - 1 = i := by omega
        rw [e1, e2, e3] at h4
        linarith
      · intro i hi1 hiI j hjJ hji
        unfold W1_E2; dsimp only [Hsw]
        have et : -c + (i : ℤ) - (j : ℤ) = 1 := by omega
        rw [et, sub_self]
        rw [hval1 j i (by omega), hval0 (j + 1) i (by omega),
            hval1 (j + 1) (i - 1) (by omega), hval0 j (i + 1) (by omega)]
        have h3 := hg.2.2.1 j (i + 1) (by omega) (by omega)
        have e1 : i + 1 - 1 = i := by omega
        have e2 : i + 1 - 2 = i - 1 := by omega
        rw [e1, e2] at h3
        linarith
    refine ⟨?_, ?_, ?_⟩
    · intro i hi j hj1 hjJ
      have h := hW1sw.2.1 j hj1 (by omega) i (by omega)
      unfold W1_E2 at h; unfold W1_E1; dsimp only [Hsw, octFlip] at h ⊢
      have e1 : -(c + (i : ℤ) - (j : ℤ)) = -c + (j : ℤ) - (i : ℤ) := by ring
      have e2 : -(c + (i : ℤ) - (j : ℤ) + 1) = -c + (j : ℤ) - (i : ℤ) - 1 := by ring
      rw [e1, e2]; linarith
    · intro i hi1 hiI j hjJ
      have h := hW1sw.1 j (by omega) i hi1 (by omega)
      unfold W1_E1 at h; unfold W1_E2; dsimp only [Hsw, octFlip] at h ⊢
      have e1 : -(c + (i : ℤ) - (j : ℤ)) = -c + (j : ℤ) - (i : ℤ) := by ring
      have e2 : -(c + (i : ℤ) - (j : ℤ) - 1) = -c + (j : ℤ) - (i : ℤ) + 1 := by ring
      rw [e1, e2]; linarith
    · intro i hi j hj
      have h := hW1sw.2.2 j (by omega) i (by omega)
      unfold W1_E3 at h ⊢; dsimp only [Hsw, octFlip] at h ⊢
      have e1 : -(c + (i : ℤ) - (j : ℤ)) = -c + (j : ℤ) - (i : ℤ) := by ring
      have e2 : -(c + (i : ℤ) - (j : ℤ) + 1) = -c + (j : ℤ) - (i : ℤ) - 1 := by ring
      have e3 : -(c + (i : ℤ) - (j : ℤ) - 1) = -c + (j : ℤ) - (i : ℤ) + 1 := by ring
      rw [e1, e2, e3]; linarith
  · -- H 0 0 c >= H 1 1 c from Skep #1, #2, #5!
    intro c hc hcp
    have hca := abs_lt.mp hc
    by_cases hc0 : c = 0
    · subst hc0
      rw [hval0 0 0 (by omega), hval0 1 1 (by omega)]
      have := hg.2.2.2.2 (by omega)
      linarith
    · by_cases hc1 : c = 1
      · subst hc1
        rw [hval1 0 0 (by omega), hval1 1 1 (by omega)]
        have := hg.2.2.2.2 (by omega)
        linarith
      · by_cases hneg : c < 0
        · -- c <= -1: level s = (-c).toNat >= 1 on W3p H c has t = 0 and t + 1 = 1!
          set s := (-c).toNat
          have hL : W3p_Level H c s := by
            intro i j hij
            refine (w3p_lower_tri hH hc hcp (by omega)).mpr ?_
            simp only [show ¬ (i = 0 ∧ j = 0) by omega, if_false]
            refine ⟨fun hj1 => ?_, fun hi1 => ?_⟩
            · unfold W3p_P1; dsimp only
              have et : c + (i : ℤ) + (j : ℤ) = 0 := by omega
              rw [et, zero_add]
              rw [hval0 i j (by omega), hval1 (i + 1) j (by omega),
                  hval1 i (j - 1) (by omega), hval0 (i + 1) (j + 1) (by omega)]
              have := hg.2.1 i (j - 1) (by omega)
              have e1 : j - 1 + 1 = j := by omega
              have e2 : j - 1 + 2 = j + 1 := by omega
              rw [e1, e2] at this
              linarith
            · unfold W3p_P2; dsimp only
              have et : c + (i : ℤ) + (j : ℤ) = 0 := by omega
              rw [et, zero_add]
              rw [hval0 i j (by omega), hval1 i (j + 1) (by omega),
                  hval1 (i - 1) j (by omega), hval0 (i + 1) (j + 1) (by omega)]
              have := hg.1 (i - 1) j (by omega)
              have e1 : i - 1 + 1 = i := by omega
              have e2 : i - 1 + 2 = i + 1 := by omega
              rw [e1, e2] at this
              linarith
          exact (w3p_level_equiv hH hc hcp s (by omega)).mp hL
        · -- c >= 2: level s = (c - 1).toNat >= 1 on W3p (octFlip H) (-c) has t' = -1 (so t = 1) and t' + 1 = 0 (so t = 0)!
          have hFlip := isOct_flip hH
          set s := (c - 1).toNat
          have hL : W3p_Level (octFlip H) (-c) s := by
            intro i j hij
            refine (w3p_lower_tri hFlip (c := -c) (by rwa [abs_neg]) (by omega) (by omega)).mpr ?_
            simp only [show ¬ (i = 0 ∧ j = 0) by omega, if_false]
            refine ⟨fun hj1 => ?_, fun hi1 => ?_⟩
            · unfold W3p_P1; dsimp only [octFlip]
              have et : -c + (i : ℤ) + (j : ℤ) = -1 := by omega
              rw [et, show (-1 : ℤ) + 1 = 0 by ring, neg_neg, neg_zero]
              rw [hval1 i j (by omega), hval0 (i + 1) j (by omega),
                  hval0 i (j - 1) (by omega), hval1 (i + 1) (j + 1) (by omega)]
              have := hg.2.1 i (j - 1) (by omega)
              have e1 : j - 1 + 1 = j := by omega
              have e2 : j - 1 + 2 = j + 1 := by omega
              rw [e1, e2] at this
              linarith
            · unfold W3p_P2; dsimp only [octFlip]
              have et : -c + (i : ℤ) + (j : ℤ) = -1 := by omega
              rw [et, show (-1 : ℤ) + 1 = 0 by ring, neg_neg, neg_zero]
              rw [hval1 i j (by omega), hval0 i (j + 1) (by omega),
                  hval0 (i - 1) j (by omega), hval1 (i + 1) (j + 1) (by omega)]
              have := hg.1 (i - 1) j (by omega)
              have e1 : i - 1 + 1 = i := by omega
              have e2 : i - 1 + 2 = i + 1 := by omega
              rw [e1, e2] at this
              linarith
          have h0 := (w3p_level_equiv hFlip (c := -c) (by rwa [abs_neg]) (by omega) s (by omega)).mp hL
          simpa [octFlip] using h0

private lemma skepBottom_imp_allRhombi {n : ℕ} {H : ℕ → ℕ → ℤ → ℤ} (hH : IsOct n H)
    (hg : IsSkep n (fun i j => H i j (if (i + j + n) % 2 = 0 then 0 else -1))) :
    AllRhombi n H := by
  have hFlip := isOct_flip hH
  have hR := skepTop_imp_allRhombi hFlip (by
    convert hg using 1
    funext i j; unfold octFlip; split_ifs <;> simp)
  have hff : octFlip (octFlip H) = H := by funext i j t; simp [octFlip]
  rw [← hff]
  exact allRhombi_flip hR

private lemma allRhombi_imp_hiveBottom {n : ℕ} {H : ℕ → ℕ → ℤ → ℤ} (hH : IsOct n H)
    (hR : AllRhombi n H) :
    IsHive n (fun i j => H i j ((i : ℤ) + j - n)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- H-I from W3p (octFlip H) (-c) at level K - 1
    intro i j hij
    have hFlip := isOct_flip hH
    set c : ℤ := 2 * (i + j + 1 : ℤ) - n
    have hc : |c| < n := abs_lt.mpr ⟨by omega, by omega⟩
    have hcp : (-c + n) % 2 = 0 := by omega
    have h0 : octFlip H 0 0 (-c) ≥ octFlip H 1 1 (-c) := by
      simpa [octFlip] using hR.2.2 c hc (by omega)
    have hL := (w3p_level_equiv hFlip (c := -c) (by rwa [abs_neg]) hcp (i + j) (by omega)).mpr h0
    have hP3 := hL i j rfl
    unfold W3p_P3 at hP3; dsimp only [octFlip] at hP3
    have e1 : -(-c + (i : ℤ) + (j : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) + (j : ℤ) - (n : ℤ) := by push_cast; omega
    have e2 : -(-c + (i : ℤ) + (j : ℤ) + 1) = (i : ℤ) + ((j + 1 : ℕ) : ℤ) - (n : ℤ) := by push_cast; omega
    have e3 : -(-c + (i : ℤ) + (j : ℤ) + 2) = (i : ℤ) + (j : ℤ) - (n : ℤ) := by omega
    have e4 : -(-c + (i : ℤ) + (j : ℤ)) = ((i + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) - (n : ℤ) := by push_cast; omega
    rw [e3, e4] at hP3
    dsimp only
    have h1 := hP3
    rw [show -(-c + (i : ℤ) + (j : ℤ) + 1) = (i : ℤ) + (j : ℤ) - (n : ℤ) + 1 by omega] at h1
    rw [show ((i + 1 : ℕ) : ℤ) + (j : ℤ) - (n : ℤ) = (i : ℤ) + (j : ℤ) - (n : ℤ) + 1 by push_cast; ring,
        show (i : ℤ) + ((j + 1 : ℕ) : ℤ) - (n : ℤ) = (i : ℤ) + (j : ℤ) - (n : ℤ) + 1 by push_cast; ring]
    linarith
  · -- H-II from W1_All (octFlip H) c' at (i' = i, j' = j)!
    intro i j hi hij
    set c : ℤ := (n : ℤ) - 2 * (i : ℤ)
    have hc : |c| < n := abs_lt.mpr ⟨by omega, by omega⟩
    have hcp : (c + n) % 2 = 0 := by omega
    have hW := hR.2.1 c hc hcp
    have hE2 := hW.2.1 i hi (by omega) j (by omega)
    unfold W1_E2 at hE2; dsimp only [octFlip] at hE2
    have e0 : -(c + (i : ℤ) - (j : ℤ)) = (i : ℤ) + (j : ℤ) - (n : ℤ) := by omega
    have e1 : -(c + (i : ℤ) - (j : ℤ) - 1) = (i : ℤ) + (j : ℤ) - (n : ℤ) + 1 := by omega
    rw [e0, e1] at hE2
    dsimp only
    rw [show (i : ℤ) + ((j + 1 : ℕ) : ℤ) - (n : ℤ) = (i : ℤ) + (j : ℤ) - (n : ℤ) + 1 by push_cast; ring,
        show ((i - 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) - (n : ℤ) = (i : ℤ) + (j : ℤ) - (n : ℤ) by omega,
        show ((i + 1 : ℕ) : ℤ) + (j : ℤ) - (n : ℤ) = (i : ℤ) + (j : ℤ) - (n : ℤ) + 1 by push_cast; ring]
    linarith
  · -- H-III from W1_All H c at (i, j) with j = Jmax
    intro i j hj hij
    set c : ℤ := 2 * (j : ℤ) - (n : ℤ)
    have hc : |c| < n := abs_lt.mpr ⟨by omega, by omega⟩
    have hcp : (c + n) % 2 = 0 := by omega
    have hW := hR.1 c hc hcp
    have hE1 := hW.1 i (by omega) j hj (by omega)
    unfold W1_E1 at hE1
    have e0 : c + (i : ℤ) - (j : ℤ) = (i : ℤ) + (j : ℤ) - (n : ℤ) := by omega
    rw [e0] at hE1
    dsimp only
    rw [show ((i + 1 : ℕ) : ℤ) + (j : ℤ) - (n : ℤ) = (i : ℤ) + (j : ℤ) - (n : ℤ) + 1 by push_cast; ring,
        show ((i + 1 : ℕ) : ℤ) + ((j - 1 : ℕ) : ℤ) - (n : ℤ) = (i : ℤ) + (j : ℤ) - (n : ℤ) by omega,
        show (i : ℤ) + ((j + 1 : ℕ) : ℤ) - (n : ℤ) = (i : ℤ) + (j : ℤ) - (n : ℤ) + 1 by push_cast; ring]
    linarith

private lemma allRhombi_imp_skepTop {n : ℕ} {H : ℕ → ℕ → ℤ → ℤ} (hH : IsOct n H)
    (hR : AllRhombi n H) :
    IsSkep n (fun i j => H i j (if (i + j + n) % 2 = 0 then 0 else 1)) := by
  let g (i j : ℕ) := H i j (if (i + j + n) % 2 = 0 then 0 else 1)
  have hval0 : ∀ i j, (i + j + n) % 2 = 0 → g i j = H i j 0 := fun i j hp => by simp [g, hp]
  have hval1 : ∀ i j, (i + j + n) % 2 = 1 → g i j = H i j 1 := fun i j hp => by simp [g, hp]
  have hFlip := isOct_flip hH
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Skep #1: g(i, j) - g(i+1, j+1) <= g(i+1, j) - g(i+2, j+1)
    intro i j hij
    by_cases hp : (i + j + n) % 2 = 0
    · -- (i, j) in Delta+, (i+1, j) in Delta-: use W3p (octFlip H) (-c) with c = i + j + 2
      set c : ℤ := (i : ℤ) + j + 2
      have hL := (w3p_level_equiv hFlip (c := -c) (by rw [abs_neg]; exact abs_lt.mpr ⟨by omega, by omega⟩)
        (by omega) (i + j + 1) (by omega)).mpr (by simpa [octFlip] using hR.2.2 c (abs_lt.mpr ⟨by omega, by omega⟩) (by omega))
      have hP2 := ((w3p_lower_tri hFlip (c := -c) (by rw [abs_neg]; exact abs_lt.mpr ⟨by omega, by omega⟩)
        (by omega) (i := i + 1) (j := j) (by omega)).mp (hL (i + 1) j (by omega)))
      simp only [show ¬ (i + 1 = 0 ∧ j = 0) by omega, if_false] at hP2
      have h2 := hP2.2 (by omega)
      unfold W3p_P2 at h2; dsimp only [octFlip] at h2
      have e1 : -(-c + ((i + 1 : ℕ) : ℤ) + (j : ℤ)) = 1 := by push_cast; omega
      have e2 : -(-c + ((i + 1 : ℕ) : ℤ) + (j : ℤ) + 1) = 0 := by push_cast; omega
      rw [e1, e2, show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega] at h2
      change g i j - g (i + 1) (j + 1) ≤ g (i + 1) j - g (i + 2) (j + 1)
      rw [hval0 i j hp, hval0 (i + 1) (j + 1) (by omega), hval1 (i + 1) j (by omega), hval1 (i + 2) (j + 1) (by omega)]
      linarith
    · -- (i, j) in Delta-, (i+1, j) in Delta+: use W3p H c with c = -(i + j + 1)
      have hp1 : (i + j + n) % 2 = 1 := by omega
      set c : ℤ := -((i : ℤ) + j + 1)
      have hL := (w3p_level_equiv hH (c := c) (abs_lt.mpr ⟨by omega, by omega⟩)
        (by omega) (i + j + 1) (by omega)).mpr (hR.2.2 c (abs_lt.mpr ⟨by omega, by omega⟩) (by omega))
      have hP2 := ((w3p_lower_tri hH (c := c) (abs_lt.mpr ⟨by omega, by omega⟩)
        (by omega) (i := i + 1) (j := j) (by omega)).mp (hL (i + 1) j (by omega)))
      simp only [show ¬ (i + 1 = 0 ∧ j = 0) by omega, if_false] at hP2
      have h2 := hP2.2 (by omega)
      unfold W3p_P2 at h2; dsimp only at h2
      have e1 : c + ((i + 1 : ℕ) : ℤ) + (j : ℤ) = 0 := by push_cast; omega
      rw [e1, zero_add, show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega] at h2
      change g i j - g (i + 1) (j + 1) ≤ g (i + 1) j - g (i + 2) (j + 1)
      rw [hval1 i j hp1, hval1 (i + 1) (j + 1) (by omega), hval0 (i + 1) j (by omega), hval0 (i + 2) (j + 1) (by omega)]
      linarith
  · -- Skep #2: g(i, j) - g(i+1, j+1) <= g(i, j+1) - g(i+1, j+2)
    intro i j hij
    by_cases hp : (i + j + n) % 2 = 0
    · set c : ℤ := (i : ℤ) + j + 2
      have hL := (w3p_level_equiv hFlip (c := -c) (by rw [abs_neg]; exact abs_lt.mpr ⟨by omega, by omega⟩)
        (by omega) (i + j + 1) (by omega)).mpr (by simpa [octFlip] using hR.2.2 c (abs_lt.mpr ⟨by omega, by omega⟩) (by omega))
      have hP1 := ((w3p_lower_tri hFlip (c := -c) (by rw [abs_neg]; exact abs_lt.mpr ⟨by omega, by omega⟩)
        (by omega) (i := i) (j := j + 1) (by omega)).mp (hL i (j + 1) (by omega)))
      simp only [show ¬ (i = 0 ∧ j + 1 = 0) by omega, if_false] at hP1
      have h1 := hP1.1 (by omega)
      unfold W3p_P1 at h1; dsimp only [octFlip] at h1
      have e1 : -(-c + (i : ℤ) + ((j + 1 : ℕ) : ℤ)) = 1 := by push_cast; omega
      have e2 : -(-c + (i : ℤ) + ((j + 1 : ℕ) : ℤ) + 1) = 0 := by push_cast; omega
      rw [e1, e2, show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega] at h1
      change g i j - g (i + 1) (j + 1) ≤ g i (j + 1) - g (i + 1) (j + 2)
      rw [hval0 i j hp, hval0 (i + 1) (j + 1) (by omega), hval1 i (j + 1) (by omega), hval1 (i + 1) (j + 2) (by omega)]
      linarith
    · have hp1 : (i + j + n) % 2 = 1 := by omega
      set c : ℤ := -((i : ℤ) + j + 1)
      have hL := (w3p_level_equiv hH (c := c) (abs_lt.mpr ⟨by omega, by omega⟩)
        (by omega) (i + j + 1) (by omega)).mpr (hR.2.2 c (abs_lt.mpr ⟨by omega, by omega⟩) (by omega))
      have hP1 := ((w3p_lower_tri hH (c := c) (abs_lt.mpr ⟨by omega, by omega⟩)
        (by omega) (i := i) (j := j + 1) (by omega)).mp (hL i (j + 1) (by omega)))
      simp only [show ¬ (i = 0 ∧ j + 1 = 0) by omega, if_false] at hP1
      have h1 := hP1.1 (by omega)
      unfold W3p_P1 at h1; dsimp only at h1
      have e1 : c + (i : ℤ) + ((j + 1 : ℕ) : ℤ) = 0 := by push_cast; omega
      rw [e1, zero_add, show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega] at h1
      change g i j - g (i + 1) (j + 1) ≤ g i (j + 1) - g (i + 1) (j + 2)
      rw [hval1 i j hp1, hval1 (i + 1) (j + 1) (by omega), hval0 i (j + 1) (by omega), hval0 (i + 1) (j + 2) (by omega)]
      linarith
  · -- Skep #3: g(i, j) - g(i+1, j-1) <= g(i, j-1) - g(i+1, j-2)
    intro i j hj hij
    by_cases hp : (i + j + n) % 2 = 0
    · -- (i, j) in Delta+, (i, j-1) in Delta-: W1_E1 (octFlip H) at (i' = i+1, j' = j-1)? Check:
      -- Use W1_E2 (octFlip H) c at (i' = j - 1, j' = i)? Wait: W1_E1 H c at (i, j - 1) has t = c + i - (j - 1) = 0 =>
      -- H i (j-1) 0 + H (i+1) (j-1) 1 >= H i j 1 + H (i+1) (j-2) 0! That's for (i, j) in Delta-!
      -- For (i, j) in Delta+, (i, j-1) has t = 1: use W1_E1 (octFlip H) at (i, j - 1) with c = (j - 1) - i - 1!
      set c : ℤ := (j : ℤ) - 1 - (i : ℤ) - 1
      have hc : |c| < n := abs_lt.mpr ⟨by omega, by omega⟩
      have hW := hR.2.1 c hc (by omega)
      have hE1 := hW.1 i (by omega) (j - 1) (by omega) (by omega)
      unfold W1_E1 at hE1; dsimp only [octFlip] at hE1
      have e1 : -(c + (i : ℤ) - ((j - 1 : ℕ) : ℤ)) = 1 := by omega
      have e2 : -(c + (i : ℤ) - ((j - 1 : ℕ) : ℤ) + 1) = 0 := by omega
      rw [e1, e2, show j - 1 + 1 = j by omega, show j - 1 - 1 = j - 2 by omega] at hE1
      change g i j - g (i + 1) (j - 1) ≤ g i (j - 1) - g (i + 1) (j - 2)
      rw [hval0 i j hp, hval0 (i + 1) (j - 1) (by omega), hval1 i (j - 1) (by omega), hval1 (i + 1) (j - 2) (by omega)]
      linarith
    · have hp1 : (i + j + n) % 2 = 1 := by omega
      set c : ℤ := (j : ℤ) - 1 - (i : ℤ)
      have hc : |c| < n := abs_lt.mpr ⟨by omega, by omega⟩
      have hW := hR.1 c hc (by omega)
      have hE1 := hW.1 i (by omega) (j - 1) (by omega) (by omega)
      unfold W1_E1 at hE1; dsimp only at hE1
      have e1 : c + (i : ℤ) - ((j - 1 : ℕ) : ℤ) = 0 := by omega
      rw [e1, zero_add, show j - 1 + 1 = j by omega, show j - 1 - 1 = j - 2 by omega] at hE1
      change g i j - g (i + 1) (j - 1) ≤ g i (j - 1) - g (i + 1) (j - 2)
      rw [hval1 i j hp1, hval1 (i + 1) (j - 1) (by omega), hval0 i (j - 1) (by omega), hval0 (i + 1) (j - 2) (by omega)]
      linarith
  · -- Skep #4: g(i, j) - g(i+1, j-1) <= g(i+1, j) - g(i+2, j-1)
    intro i j hj hij
    by_cases hp : (i + j + n) % 2 = 0
    · -- (i, j) in Delta+, (i+1, j) in Delta-: use W1_E2 (octFlip H) at (i+1, j-1) with c = j - 1 - (i + 1)!
      set c : ℤ := (j : ℤ) - 1 - ((i : ℤ) + 1)
      have hc : |c| < n := abs_lt.mpr ⟨by omega, by omega⟩
      have hW := hR.2.1 c hc (by omega)
      have hE2 := hW.2.1 (i + 1) (by omega) (by omega) (j - 1) (by omega)
      unfold W1_E2 at hE2; dsimp only [octFlip] at hE2
      have e1 : -(c + ((i + 1 : ℕ) : ℤ) - ((j - 1 : ℕ) : ℤ)) = 0 := by omega
      have e2 : -(c + ((i + 1 : ℕ) : ℤ) - ((j - 1 : ℕ) : ℤ) - 1) = 1 := by omega
      rw [e1, e2, show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega, show j - 1 + 1 = j by omega] at hE2
      change g i j - g (i + 1) (j - 1) ≤ g (i + 1) j - g (i + 2) (j - 1)
      rw [hval0 i j hp, hval0 (i + 1) (j - 1) (by omega), hval1 (i + 1) j (by omega), hval1 (i + 2) (j - 1) (by omega)]
      linarith
    · have hp1 : (i + j + n) % 2 = 1 := by omega
      set c : ℤ := (j : ℤ) - (i : ℤ) - 1
      have hc : |c| < n := abs_lt.mpr ⟨by omega, by omega⟩
      have hW := hR.1 c hc (by omega)
      have hE2 := hW.2.1 (i + 1) (by omega) (by omega) (j - 1) (by omega)
      unfold W1_E2 at hE2; dsimp only at hE2
      have e1 : c + ((i + 1 : ℕ) : ℤ) - ((j - 1 : ℕ) : ℤ) = 1 := by omega
      rw [e1, sub_self, show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega, show j - 1 + 1 = j by omega] at hE2
      change g i j - g (i + 1) (j - 1) ≤ g (i + 1) j - g (i + 2) (j - 1)
      rw [hval1 i j hp1, hval1 (i + 1) (j - 1) (by omega), hval0 (i + 1) j (by omega), hval0 (i + 2) (j - 1) (by omega)]
      linarith
  · -- Skep #5: 0 <= g 0 0 - g 1 1
    intro hn2
    by_cases hp : n % 2 = 0
    · change 0 ≤ g 0 0 - g 1 1; rw [hval0 0 0 (by omega), hval0 1 1 (by omega)]
      have := hR.2.2 0 (by simp; omega) (by omega)
      linarith
    · change 0 ≤ g 0 0 - g 1 1; rw [hval1 0 0 (by omega), hval1 1 1 (by omega)]
      have := hR.2.2 1 (by simp; omega) (by omega)
      linarith

private lemma allRhombi_imp_skepBottom {n : ℕ} {H : ℕ → ℕ → ℤ → ℤ} (hH : IsOct n H)
    (hR : AllRhombi n H) :
    IsSkep n (fun i j => H i j (if (i + j + n) % 2 = 0 then 0 else -1)) := by
  have h := allRhombi_imp_skepTop (isOct_flip hH) (allRhombi_flip hR)
  convert h using 1
  funext i j; unfold octFlip; split_ifs <;> simp

/-! ### Section 4: Skep Halves, Bounds, `SkepExt`, and Proofs of `H1` and `H2` -/

private abbrev DeltaPlus (n : ℕ) :=
  {p : Fin (n + 1) × Fin (n + 1) // p.1.val + p.2.val ≤ n ∧ (p.1.val + p.2.val + n) % 2 = 0}

private abbrev DeltaMinus (n : ℕ) :=
  {p : Fin (n + 1) × Fin (n + 1) // p.1.val + p.2.val ≤ n ∧ (p.1.val + p.2.val + n) % 2 = 1}

private def mergeSkep (n : ℕ) (gP : DeltaPlus n → ℤ) (gM : DeltaMinus n → ℤ) (i j : ℕ) : ℤ :=
  if h : i + j ≤ n then
    if hp : (i + j + n) % 2 = 0 then gP ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h, hp⟩
    else gM ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h, by dsimp; omega⟩
  else 0

private lemma skep_diag_nonneg {n : ℕ} {g : ℕ → ℕ → ℤ} (hg : IsSkep n g) :
    ∀ i j : ℕ, i + j + 2 ≤ n → 0 ≤ g i j - g (i + 1) (j + 1) := by
  intro i j hij
  suffices h : ∀ s : ℕ, ∀ i j : ℕ, i + j = s → i + j + 2 ≤ n → 0 ≤ g i j - g (i + 1) (j + 1) from
    h (i + j) i j rfl hij
  intro s
  induction s with
  | zero =>
    intro i j hs hle
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi hj
    exact hg.2.2.2.2 (by omega)
  | succ s' ih =>
    intro i j hs hle
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hprev := ih 0 j' (by omega) (by omega)
        have hstep := hg.2.1 0 j' (by omega)
        linarith
    | succ i' =>
      have hprev := ih i' j (by omega) (by omega)
      have hstep := hg.1 i' j (by omega)
      linarith

private lemma skep_bounds_plus {n : ℕ} {a b c : YoungDiagram} {g : ℕ → ℕ → ℤ}
    (hg : IsSkep n g) (hb : HasSkepBdry n a b c g) (hn : c.card ≤ n)
    (hcard : a.card + b.card = c.card) :
    ∀ i j : ℕ, i + j ≤ n → (i + j + n) % 2 = 0 → 0 ≤ g i j ∧ g i j ≤ (c.card : ℤ) := by
  -- Every (i, j) in DeltaPlus sits on a NE diagonal between its SW corner point and NE diagonal point!
  have hdiag_bound : ∀ k ≤ n, 0 ≤ g (n - k) k ∧ g (n - k) k ≤ (c.card : ℤ) := by
    suffices hsum : ∀ k ≤ n, g (n - k) k = ∑ r ∈ Finset.range k, (c.rowLen r : ℤ) by
      intro k hk
      rw [hsum k hk]
      refine ⟨Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _, ?_⟩
      have hle : ∑ r ∈ Finset.range k, (c.rowLen r : ℤ) ≤ ∑ r ∈ Finset.range n, (c.rowLen r : ℤ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun _ _ _ => Nat.cast_nonneg _)
      have htot : (∑ r ∈ Finset.range n, (c.rowLen r : ℤ)) = (c.card : ℤ) := by
        exact_mod_cast (card_eq_sum_rowLen hn).symm
      linarith
    intro k
    induction k with
    | zero => intro _; simp [hb.1]
    | succ k' ih =>
      intro hk
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have hc := hb.2.2.2 k' (by omega)
      rw [show n - 1 - k' = n - (k' + 1) by omega] at hc
      linarith
  have hcorner_bound : ∀ k ≤ n, g (cornerPt n (2 * k)).1 (cornerPt n (2 * k)).2 ≤ (c.card : ℤ) := by
    suffices hsum : ∀ k ≤ n, g (cornerPt n (2 * k)).1 (cornerPt n (2 * k)).2 =
        ∑ r ∈ Finset.range k, ((a.rowLen r : ℤ) + (b.rowLen r : ℤ)) by
      intro k hk
      rw [hsum k hk]
      have hle : ∑ r ∈ Finset.range k, ((a.rowLen r : ℤ) + (b.rowLen r : ℤ)) ≤
          ∑ r ∈ Finset.range n, ((a.rowLen r : ℤ) + (b.rowLen r : ℤ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun _ _ _ => by positivity)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hle
      have ha : (∑ r ∈ Finset.range n, (a.rowLen r : ℤ)) = (a.card : ℤ) := by
        exact_mod_cast (card_eq_sum_rowLen (by omega : a.card ≤ n)).symm
      have hb' : (∑ r ∈ Finset.range n, (b.rowLen r : ℤ)) = (b.card : ℤ) := by
        exact_mod_cast (card_eq_sum_rowLen (by omega : b.card ≤ n)).symm
      rw [ha, hb'] at hle
      rw [Finset.sum_add_distrib]
      have hc' : (a.card : ℤ) + (b.card : ℤ) = (c.card : ℤ) := by exact_mod_cast hcard
      linarith
    intro k
    induction k with
    | zero => intro _; simp [cornerPt, hb.1]
    | succ k' ih =>
      intro hk
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have h1 := hb.2.1 k' (by omega)
      have h2 := hb.2.2.1 k' (by omega)
      unfold skepPart1 at h1; unfold skepPart2 at h2; dsimp only at h1 h2
      have : 2 * (k' + 1) = 2 * k' + 2 := by ring
      rw [this]
      linarith
  -- Step along (i, j) -> (i+1, j+1): g decreases!
  have hmono : ∀ t : ℕ, ∀ i j : ℕ, i + j + 2 * t ≤ n → g (i + t) (j + t) ≤ g i j := by
    intro t
    induction t with
    | zero => intro i j _; simp
    | succ t' ih =>
      intro i j hij
      have h1 := skep_diag_nonneg hg (i + t') (j + t') (by omega)
      have h2 := ih i j (by omega)
      have e1 : i + (t' + 1) = i + t' + 1 := by omega
      have e2 : j + (t' + 1) = j + t' + 1 := by omega
      rw [e1, e2]
      linarith
  intro i j hij hp
  set tNE := (n - (i + j)) / 2
  set tSW := min i j
  have hNE : g (i + tNE) (j + tNE) ≤ g i j := hmono tNE i j (by omega)
  have hSW : g i j ≤ g (i - tSW) (j - tSW) := by
    have := hmono tSW (i - tSW) (j - tSW) (by omega)
    rwa [show i - tSW + tSW = i by omega, show j - tSW + tSW = j by omega] at this
  have hlow : 0 ≤ g (i + tNE) (j + tNE) := by
    have := (hdiag_bound (j + tNE) (by omega)).1
    rwa [show n - (j + tNE) = i + tNE by omega] at this
  have hhigh : g (i - tSW) (j - tSW) ≤ (c.card : ℤ) := by
    by_cases hij_le : j ≤ i
    · have ht : tSW = j := min_eq_right hij_le
      rw [ht, Nat.sub_self]
      have hk := hcorner_bound ((n - (i - j)) / 2) (by omega)
      unfold cornerPt at hk
      rw [if_pos (by omega)] at hk
      rwa [show n - 2 * ((n - (i - j)) / 2) = i - j by omega] at hk
    · have ht : tSW = i := min_eq_left (by omega)
      rw [ht, Nat.sub_self]
      have hk := hcorner_bound ((n + (j - i)) / 2) (by omega)
      unfold cornerPt at hk
      by_cases h0 : j - i = 0
      · omega
      · rw [if_neg (by omega)] at hk
        rwa [show 2 * ((n + (j - i)) / 2) - n = j - i by omega] at hk
  exact ⟨hlow.trans hNE, hSW.trans hhigh⟩

private lemma skep_bounds_minus {n : ℕ} {gP : DeltaPlus n → ℤ} {gM : DeltaMinus n → ℤ}
    {M B_lo B_hi : ℤ} (hM : 0 ≤ M)
    (hgP : ∀ p q : DeltaPlus n, gP p - gP q ≤ M)
    (hskep : IsSkep n (mergeSkep n gP gM))
    (hbdry : ∀ r < n,
      B_lo ≤ mergeSkep n gP gM (cornerPt n (2 * r + 1)).1 (cornerPt n (2 * r + 1)).2 ∧
      mergeSkep n gP gM (cornerPt n (2 * r + 1)).1 (cornerPt n (2 * r + 1)).2 ≤ B_hi) :
    ∀ p : DeltaMinus n, B_lo - (n : ℤ) * M ≤ gM p ∧ gM p ≤ B_hi := by
  let g := mergeSkep n gP gM
  have hstep : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j ≤ n → (i + j + n) % 2 = 1 →
      0 ≤ g (i - 1) (j - 1) - g i j ∧ g (i - 1) (j - 1) - g i j ≤ M := by
    intro i j hi hj hij hp
    have hij_lt : i + j + 1 ≤ n := by omega
    have h1 := skep_diag_nonneg hskep (i - 1) (j - 1) (by omega)
    have h2 := hskep.1 (i - 1) (j - 1) (by omega)
    rw [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega] at h1
    rw [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega, show i - 1 + 2 = i + 1 by omega] at h2
    have hP1 : g i (j - 1) = gP ⟨(⟨i, by omega⟩, ⟨j - 1, by omega⟩), by dsimp; omega, by dsimp; omega⟩ := by
      simp [g, mergeSkep, show i + (j - 1) ≤ n by omega, show (i + (j - 1) + n) % 2 = 0 by omega]
    have hP2 : g (i + 1) j = gP ⟨(⟨i + 1, by omega⟩, ⟨j, by omega⟩), by dsimp; omega, by dsimp; omega⟩ := by
      simp [g, mergeSkep, show i + 1 + j ≤ n by omega, show (i + 1 + j + n) % 2 = 0 by omega]
    dsimp only [g] at hP1 hP2
    rw [hP1, hP2] at h2
    have hleM := hgP ⟨(⟨i, by omega⟩, ⟨j - 1, by omega⟩), by dsimp; omega, by dsimp; omega⟩
      ⟨(⟨i + 1, by omega⟩, ⟨j, by omega⟩), by dsimp; omega, by dsimp; omega⟩
    exact ⟨h1, h2.trans hleM⟩
  have hwalk : ∀ k : ℕ, ∀ i j : ℕ, k ≤ i → k ≤ j → i + j ≤ n → (i + j + n) % 2 = 1 →
      g (i - k) (j - k) - (k : ℤ) * M ≤ g i j ∧ g i j ≤ g (i - k) (j - k) := by
    intro k
    induction k with
    | zero => intro i j _ _ _ _; simp
    | succ k' ih =>
      intro i j hi hj hij hp
      have hprev := ih (i - 1) (j - 1) (by omega) (by omega) (by omega) (by omega)
      have hs := hstep i j (by omega) (by omega) hij hp
      rw [show i - 1 - k' = i - (k' + 1) by omega, show j - 1 - k' = j - (k' + 1) by omega] at hprev
      push_cast
      constructor <;> linarith
  intro p
  set i := p.val.1.val
  set j := p.val.2.val
  have hij : i + j ≤ n := p.property.1
  have hp : (i + j + n) % 2 = 1 := p.property.2
  have hgp : g i j = gM p := by
    simp only [g, mergeSkep, dif_pos hij, show ¬ (i + j + n) % 2 = 0 by omega, dif_neg]
    rfl
  set k := min i j
  have hw := hwalk k i j (min_le_left _ _) (min_le_right _ _) hij hp
  have hkn : (k : ℤ) * M ≤ (n : ℤ) * M := mul_le_mul_of_nonneg_right (by omega) hM
  have hcb : B_lo ≤ g (i - k) (j - k) ∧ g (i - k) (j - k) ≤ B_hi := by
    by_cases hij_le : j ≤ i
    · have hk : k = j := min_eq_right hij_le
      rw [hk, Nat.sub_self]
      have hr := hbdry ((n - (i - j) - 1) / 2) (by omega)
      unfold cornerPt at hr
      rw [if_pos (by omega)] at hr
      rwa [show n - (2 * ((n - (i - j) - 1) / 2) + 1) = i - j by omega] at hr
    · have hk : k = i := min_eq_left (by omega)
      rw [hk, Nat.sub_self]
      have hr := hbdry ((n + (j - i) - 1) / 2) (by omega)
      unfold cornerPt at hr
      rw [if_neg (by omega)] at hr
      rwa [show 2 * ((n + (j - i) - 1) / 2) + 1 - n = j - i by omega] at hr
  rw [← hgp]
  constructor <;> linarith

/-- Explicit finite box count `skepExtBox` for `gM` given fixed `gP` and `ρ = ∂₁(g)`. -/
private noncomputable def skepExtBox (n : ℕ) (L : ℤ) (M : ℕ)
    (gP : DeltaPlus n → ℤ) (ρ : Fin n → ℤ) : ℕ :=
  ((Finset.univ : Finset (DeltaMinus n → Fin (M + 1))).filter fun f =>
    let gM : DeltaMinus n → ℤ := fun p => L + (f p).val
    IsSkep n (mergeSkep n gP gM) ∧ ∀ r : Fin n, skepPart1 n (mergeSkep n gP gM) r.val = ρ r).card

/-- `skepExtBox` is independent of the bounding box `(L, M)` whenever the box contains all valid `gM`. -/
private lemma skepExtBox_eq {n : ℕ} {L1 L2 : ℤ} {M1 M2 : ℕ}
    {gP : DeltaPlus n → ℤ} {ρ : Fin n → ℤ}
    (hb1 : ∀ gM : DeltaMinus n → ℤ,
      IsSkep n (mergeSkep n gP gM) → (∀ r : Fin n, skepPart1 n (mergeSkep n gP gM) r.val = ρ r) →
      ∀ p, L1 ≤ gM p ∧ gM p ≤ L1 + M1)
    (hb2 : ∀ gM : DeltaMinus n → ℤ,
      IsSkep n (mergeSkep n gP gM) → (∀ r : Fin n, skepPart1 n (mergeSkep n gP gM) r.val = ρ r) →
      ∀ p, L2 ≤ gM p ∧ gM p ≤ L2 + M2) :
    skepExtBox n L1 M1 gP ρ = skepExtBox n L2 M2 gP ρ := by
  unfold skepExtBox
  refine Finset.card_bij (fun f hf =>
      fun p => ⟨(L1 + (f p).val - L2).toNat, by
        have hspec := (Finset.mem_filter.mp hf).2
        have h2 := hb2 (fun q => L1 + (f q).val) hspec.1 hspec.2 p
        omega⟩) ?_ ?_ ?_
  · intro f hf
    have hspec := (Finset.mem_filter.mp hf).2
    have h2 := hb2 (fun q => L1 + (f q).val) hspec.1 hspec.2
    have heq : (fun p : DeltaMinus n => L2 + ((L1 + ((f p).val : ℤ) - L2).toNat : ℤ)) =
        fun p => L1 + (f p).val := by
      funext p; have := (h2 p).1; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [heq]; exact hspec
  · intro f1 hf1 f2 hf2 heq
    have hspec1 := (Finset.mem_filter.mp hf1).2
    have hspec2 := (Finset.mem_filter.mp hf2).2
    have h21 := hb2 (fun q => L1 + (f1 q).val) hspec1.1 hspec1.2
    have h22 := hb2 (fun q => L1 + (f2 q).val) hspec2.1 hspec2.2
    funext p
    apply Fin.ext
    have h := congrArg Fin.val (congrFun heq p)
    dsimp only at h
    have := (h21 p).1
    have := (h22 p).1
    omega
  · intro f2 hf2
    have hspec := (Finset.mem_filter.mp hf2).2
    have h1 := hb1 (fun q => L2 + (f2 q).val) hspec.1 hspec.2
    have h2 := hb2 (fun q => L2 + (f2 q).val) hspec.1 hspec.2
    let f1 : DeltaMinus n → Fin (M1 + 1) := fun p =>
      ⟨(L2 + (f2 p).val - L1).toNat, by have := h1 p; omega⟩
    have heq1 : (fun p : DeltaMinus n => L1 + ((f1 p).val : ℤ)) = fun p => L2 + (f2 p).val := by
      funext p; dsimp only [f1]; have := (h1 p).1; omega
    refine ⟨f1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [heq1] using hspec⟩, ?_⟩
    funext p
    apply Fin.ext
    dsimp only [f1]
    have := (h1 p).1
    have := (h2 p).1
    omega

/-- Canonical `skepExt n gP ρ` using a guaranteed-sufficient box derived from `gP` and `ρ`. -/
private def absSumP {n : ℕ} (gP : DeltaPlus n → ℤ) : ℤ :=
  ∑ p : DeltaPlus n, |gP p|

private def absSumR {n : ℕ} (ρ : Fin n → ℤ) : ℤ :=
  ∑ r : Fin n, |ρ r|

private lemma absSumP_nonneg {n : ℕ} (gP : DeltaPlus n → ℤ) : 0 ≤ absSumP gP :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma absSumR_nonneg {n : ℕ} (ρ : Fin n → ℤ) : 0 ≤ absSumR ρ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma abs_le_absSumP {n : ℕ} (gP : DeltaPlus n → ℤ) (p : DeltaPlus n) :
    |gP p| ≤ absSumP gP :=
  Finset.single_le_sum (f := fun q => |gP q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)

private lemma abs_le_absSumR {n : ℕ} (ρ : Fin n → ℤ) (r : Fin n) :
    |ρ r| ≤ absSumR ρ :=
  Finset.single_le_sum (f := fun q => |ρ q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)

private lemma isHive_congr {n : ℕ} {h1 h2 : ℕ → ℕ → ℤ}
    (heq : ∀ i j, i + j ≤ n → h1 i j = h2 i j) (h : IsHive n h1) : IsHive n h2 := by
  refine ⟨fun i j hij => ?_, fun i j hi hij => ?_, fun i j hj hij => ?_⟩
  · rw [← heq _ _ (by omega), ← heq _ _ (by omega), ← heq _ _ (by omega), ← heq _ _ (by omega)]
    exact h.1 i j hij
  · rw [← heq _ _ (by omega), ← heq _ _ (by omega), ← heq _ _ (by omega), ← heq _ _ (by omega)]
    exact h.2.1 i j hi hij
  · rw [← heq _ _ (by omega), ← heq _ _ (by omega), ← heq _ _ (by omega), ← heq _ _ (by omega)]
    exact h.2.2 i j hj hij

private lemma isSkep_congr {n : ℕ} {g1 g2 : ℕ → ℕ → ℤ}
    (heq : ∀ i j, i + j ≤ n → g1 i j = g2 i j) (h : IsSkep n g1) : IsSkep n g2 := by
  refine ⟨fun i j hij => ?_, fun i j hij => ?_, fun i j hj hij => ?_, fun i j hj hij => ?_, fun hn2 => ?_⟩
  · rw [← heq _ _ (by omega), ← heq _ _ (by omega), ← heq _ _ (by omega), ← heq _ _ (by omega)]
    exact h.1 i j hij
  · rw [← heq _ _ (by omega), ← heq _ _ (by omega), ← heq _ _ (by omega), ← heq _ _ (by omega)]
    exact h.2.1 i j hij
  · rw [← heq _ _ (by omega), ← heq _ _ (by omega), ← heq _ _ (by omega), ← heq _ _ (by omega)]
    exact h.2.2.1 i j hj hij
  · rw [← heq _ _ (by omega), ← heq _ _ (by omega), ← heq _ _ (by omega), ← heq _ _ (by omega)]
    exact h.2.2.2.1 i j hj hij
  · rw [← heq 0 0 (by omega), ← heq 1 1 (by omega)]
    exact h.2.2.2.2 hn2

private lemma skepExt_box_of_bounds {n : ℕ} (gP : DeltaPlus n → ℤ) (ρ : Fin n → ℤ)
    {BP BR : ℤ} (hBP_nn : 0 ≤ BP) (hBR_nn : 0 ≤ BR)
    (hP : ∀ p : DeltaPlus n, |gP p| ≤ BP) (hR : ∀ r : Fin n, |ρ r| ≤ BR)
    {L : ℤ} {M : ℕ}
    (hL : L ≤ -(BP + BR + 2 * (n : ℤ) * BP))
    (hU : BP + BR ≤ L + M) :
    ∀ gM : DeltaMinus n → ℤ,
      IsSkep n (mergeSkep n gP gM) → (∀ r : Fin n, skepPart1 n (mergeSkep n gP gM) r.val = ρ r) →
      ∀ p, L ≤ gM p ∧ gM p ≤ L + M := by
  intro gM hsk hpa p
  have hgP_diff : ∀ q1 q2 : DeltaPlus n, gP q1 - gP q2 ≤ 2 * BP := fun q1 q2 => by
    have := abs_le.mp (hP q1); have := abs_le.mp (hP q2); omega
  have hbdry : ∀ r < n, -(BP + BR) ≤
      mergeSkep n gP gM (cornerPt n (2 * r + 1)).1 (cornerPt n (2 * r + 1)).2 ∧
      mergeSkep n gP gM (cornerPt n (2 * r + 1)).1 (cornerPt n (2 * r + 1)).2 ≤ BP + BR := by
    intro r hr
    have hp1 := hpa ⟨r, hr⟩; unfold skepPart1 at hp1
    have hcp : (cornerPt n (2 * r)).1 + (cornerPt n (2 * r)).2 ≤ n ∧
        ((cornerPt n (2 * r)).1 + (cornerPt n (2 * r)).2 + n) % 2 = 0 := by
      unfold cornerPt; split_ifs <;> omega
    have hg0 : mergeSkep n gP gM (cornerPt n (2 * r)).1 (cornerPt n (2 * r)).2 =
        gP ⟨(⟨(cornerPt n (2 * r)).1, by omega⟩, ⟨(cornerPt n (2 * r)).2, by omega⟩), hcp.1, hcp.2⟩ := by
      simp [mergeSkep, hcp.1, hcp.2]
    have h0b := abs_le.mp (hP ⟨(⟨(cornerPt n (2 * r)).1, by omega⟩, ⟨(cornerPt n (2 * r)).2, by omega⟩), hcp.1, hcp.2⟩)
    have hrb := abs_le.mp (hR ⟨r, hr⟩)
    dsimp only [skepPart1] at hp1
    rw [hg0] at hp1
    constructor <;> linarith
  have hbm := skep_bounds_minus (M := 2 * BP) (B_lo := -(BP + BR)) (B_hi := BP + BR)
    (by linarith) hgP_diff hsk hbdry p
  constructor <;> linarith

private noncomputable def skepExt (n : ℕ) (gP : DeltaPlus n → ℤ) (ρ : Fin n → ℤ) : ℕ :=
  let maxP : ℤ := absSumP gP
  let maxR : ℤ := absSumR ρ
  let L : ℤ := -(maxP + maxR + 2 * (n : ℤ) * maxP + 1)
  let M : ℕ := (2 * (maxP + maxR + 2 * (n : ℤ) * maxP + 1)).toNat
  skepExtBox n L M gP ρ

private lemma skepExt_eq_box {n : ℕ} (gP : DeltaPlus n → ℤ) (ρ : Fin n → ℤ)
    {L : ℤ} {M : ℕ}
    (hb : ∀ gM : DeltaMinus n → ℤ,
      IsSkep n (mergeSkep n gP gM) → (∀ r : Fin n, skepPart1 n (mergeSkep n gP gM) r.val = ρ r) →
      ∀ p, L ≤ gM p ∧ gM p ≤ L + M) :
    skepExt n gP ρ = skepExtBox n L M gP ρ := by
  unfold skepExt
  set maxP : ℤ := absSumP gP
  set maxR : ℤ := absSumR ρ
  have hmaxP_nn : 0 ≤ maxP := absSumP_nonneg gP
  have hmaxR_nn : 0 ≤ maxR := absSumR_nonneg ρ
  have hnn : 0 ≤ maxP + maxR + 2 * (n : ℤ) * maxP + 1 := by
    have : 0 ≤ (n : ℤ) * maxP := mul_nonneg (Nat.cast_nonneg n) hmaxP_nn
    linarith
  refine skepExtBox_eq ?_ hb
  exact skepExt_box_of_bounds gP ρ hmaxP_nn hmaxR_nn (abs_le_absSumP gP) (abs_le_absSumR ρ)
    (by linarith)
    (by
      have hM : ((2 * (maxP + maxR + 2 * (n : ℤ) * maxP + 1)).toNat : ℤ) =
          2 * (maxP + maxR + 2 * (n : ℤ) * maxP + 1) := Int.toNat_of_nonneg (by linarith)
      have hnm : 0 ≤ (n : ℤ) * maxP := mul_nonneg (Nat.cast_nonneg n) hmaxP_nn
      linarith)

/-- Translation invariance `skepExt n gP (ρ + 1) = skepExt n gP ρ`. -/
private lemma skepExt_trans {n : ℕ} (gP : DeltaPlus n → ℤ) (ρ : Fin n → ℤ) :
    skepExt n gP (fun r => ρ r + 1) = skepExt n gP ρ := by
  -- Shift every gM coordinate by +1!
  have hshift_skep (gM : DeltaMinus n → ℤ) :
      IsSkep n (mergeSkep n gP (fun p => gM p + 1)) ↔ IsSkep n (mergeSkep n gP gM) := by
    have hval (i j : ℕ) (hij : i + j ≤ n) :
        mergeSkep n gP (fun p => gM p + 1) i j =
          mergeSkep n gP gM i j + if (i + j + n) % 2 = 0 then 0 else 1 := by
      simp only [mergeSkep, dif_pos hij]; split_ifs <;> ring
    unfold IsSkep
    constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij; have := h1 i j hij
      rw [hval _ _ (by omega), hval _ _ (by omega), hval _ _ (by omega), hval _ _ (by omega)] at this
      by_cases hp : (i + j + n) % 2 = 0 <;>
        simp [hp, show (i + 1 + (j + 1) + n) % 2 = (i + j + n) % 2 by omega,
          show (i + 1 + j + n) % 2 = 1 - (i + j + n) % 2 by omega,
          show (i + 2 + (j + 1) + n) % 2 = 1 - (i + j + n) % 2 by omega] at this <;> linarith
    · intro i j hij; have := h2 i j hij
      rw [hval _ _ (by omega), hval _ _ (by omega), hval _ _ (by omega), hval _ _ (by omega)] at this
      by_cases hp : (i + j + n) % 2 = 0 <;>
        simp [hp, show (i + 1 + (j + 1) + n) % 2 = (i + j + n) % 2 by omega,
          show (i + (j + 1) + n) % 2 = 1 - (i + j + n) % 2 by omega,
          show (i + 1 + (j + 2) + n) % 2 = 1 - (i + j + n) % 2 by omega] at this <;> linarith
    · intro i j hj hij; have := h3 i j hj hij
      rw [hval _ _ (by omega), hval _ _ (by omega), hval _ _ (by omega), hval _ _ (by omega)] at this
      by_cases hp : (i + j + n) % 2 = 0 <;>
        simp [hp, show (i + 1 + (j - 1) + n) % 2 = (i + j + n) % 2 by omega,
          show (i + (j - 1) + n) % 2 = 1 - (i + j + n) % 2 by omega,
          show (i + 1 + (j - 2) + n) % 2 = 1 - (i + j + n) % 2 by omega] at this <;> linarith
    · intro i j hj hij; have := h4 i j hj hij
      rw [hval _ _ (by omega), hval _ _ (by omega), hval _ _ (by omega), hval _ _ (by omega)] at this
      by_cases hp : (i + j + n) % 2 = 0 <;>
        simp [hp, show (i + 1 + (j - 1) + n) % 2 = (i + j + n) % 2 by omega,
          show (i + 1 + j + n) % 2 = 1 - (i + j + n) % 2 by omega,
          show (i + 2 + (j - 1) + n) % 2 = 1 - (i + j + n) % 2 by omega] at this <;> linarith
    · intro hn2; have := h5 hn2
      rw [hval 0 0 (by omega), hval 1 1 (by omega)] at this
      by_cases hp : n % 2 = 0 <;> simp [hp, show (1 + 1 + n) % 2 = n % 2 by omega] at this <;> linarith
    · intro i j hij; have := h1 i j hij
      rw [hval _ _ (by omega), hval _ _ (by omega), hval _ _ (by omega), hval _ _ (by omega)]
      by_cases hp : (i + j + n) % 2 = 0 <;>
        simp [hp, show (i + 1 + (j + 1) + n) % 2 = (i + j + n) % 2 by omega,
          show (i + 1 + j + n) % 2 = 1 - (i + j + n) % 2 by omega,
          show (i + 2 + (j + 1) + n) % 2 = 1 - (i + j + n) % 2 by omega] <;> linarith
    · intro i j hij; have := h2 i j hij
      rw [hval _ _ (by omega), hval _ _ (by omega), hval _ _ (by omega), hval _ _ (by omega)]
      by_cases hp : (i + j + n) % 2 = 0 <;>
        simp [hp, show (i + 1 + (j + 1) + n) % 2 = (i + j + n) % 2 by omega,
          show (i + (j + 1) + n) % 2 = 1 - (i + j + n) % 2 by omega,
          show (i + 1 + (j + 2) + n) % 2 = 1 - (i + j + n) % 2 by omega] <;> linarith
    · intro i j hj hij; have := h3 i j hj hij
      rw [hval _ _ (by omega), hval _ _ (by omega), hval _ _ (by omega), hval _ _ (by omega)]
      by_cases hp : (i + j + n) % 2 = 0 <;>
        simp [hp, show (i + 1 + (j - 1) + n) % 2 = (i + j + n) % 2 by omega,
          show (i + (j - 1) + n) % 2 = 1 - (i + j + n) % 2 by omega,
          show (i + 1 + (j - 2) + n) % 2 = 1 - (i + j + n) % 2 by omega] <;> linarith
    · intro i j hj hij; have := h4 i j hj hij
      rw [hval _ _ (by omega), hval _ _ (by omega), hval _ _ (by omega), hval _ _ (by omega)]
      by_cases hp : (i + j + n) % 2 = 0 <;>
        simp [hp, show (i + 1 + (j - 1) + n) % 2 = (i + j + n) % 2 by omega,
          show (i + 1 + j + n) % 2 = 1 - (i + j + n) % 2 by omega,
          show (i + 2 + (j - 1) + n) % 2 = 1 - (i + j + n) % 2 by omega] <;> linarith
    · intro hn2; have := h5 hn2
      rw [hval 0 0 (by omega), hval 1 1 (by omega)]
      by_cases hp : n % 2 = 0 <;> simp [hp, show (1 + 1 + n) % 2 = n % 2 by omega] <;> linarith
  have hshift_part (gM : DeltaMinus n → ℤ) (r : Fin n) :
      skepPart1 n (mergeSkep n gP (fun p => gM p + 1)) r.val =
        skepPart1 n (mergeSkep n gP gM) r.val + 1 := by
    unfold skepPart1; dsimp only
    have h1 : (cornerPt n (2 * r.val + 1)).1 + (cornerPt n (2 * r.val + 1)).2 ≤ n ∧
        ((cornerPt n (2 * r.val + 1)).1 + (cornerPt n (2 * r.val + 1)).2 + n) % 2 = 1 := by
      unfold cornerPt; split_ifs <;> omega
    have h0 : (cornerPt n (2 * r.val)).1 + (cornerPt n (2 * r.val)).2 ≤ n ∧
        ((cornerPt n (2 * r.val)).1 + (cornerPt n (2 * r.val)).2 + n) % 2 = 0 := by
      unfold cornerPt; split_ifs <;> omega
    simp only [mergeSkep, dif_pos h1.1, show ¬ ((cornerPt n (2 * r.val + 1)).1 +
      (cornerPt n (2 * r.val + 1)).2 + n) % 2 = 0 by omega, dif_neg, dif_pos h0.1, dif_pos h0.2,
      dite_false]
    ring
  -- Pick a common large box [L, L + M] for ρ and [L + 1, L + 1 + M] for ρ + 1!
  set maxP : ℤ := absSumP gP
  set maxR : ℤ := absSumR ρ
  set L : ℤ := -(maxP + maxR + 2 * (n : ℤ) * maxP + 2)
  set M : ℕ := (2 * (maxP + maxR + 2 * (n : ℤ) * maxP + 2)).toNat
  have hmaxP_nn : 0 ≤ maxP := absSumP_nonneg gP
  have hmaxR_nn : 0 ≤ maxR := absSumR_nonneg ρ
  have hnn : 0 ≤ maxP + maxR + 2 * (n : ℤ) * maxP + 2 := by
    have : 0 ≤ (n : ℤ) * maxP := mul_nonneg (Nat.cast_nonneg n) hmaxP_nn
    linarith
  have hbound_ρ : ∀ gM : DeltaMinus n → ℤ,
      IsSkep n (mergeSkep n gP gM) → (∀ r : Fin n, skepPart1 n (mergeSkep n gP gM) r.val = ρ r) →
      ∀ p, L ≤ gM p ∧ gM p ≤ L + M :=
    skepExt_box_of_bounds gP ρ hmaxP_nn hmaxR_nn (abs_le_absSumP gP) (abs_le_absSumR ρ)
      (by linarith)
      (by
        have hM : (M : ℤ) = 2 * (maxP + maxR + 2 * (n : ℤ) * maxP + 2) := by
          have : M = (2 * (maxP + maxR + 2 * (n : ℤ) * maxP + 2)).toNat := rfl
          rw [this]; exact Int.toNat_of_nonneg (by linarith)
        have hL : L = -(maxP + maxR + 2 * (n : ℤ) * maxP + 2) := rfl
        rw [hL, hM]; linarith [hmaxP_nn, hmaxR_nn, mul_nonneg (Nat.cast_nonneg n) hmaxP_nn])
  have hbound_ρ1 : ∀ gM : DeltaMinus n → ℤ,
      IsSkep n (mergeSkep n gP gM) → (∀ r : Fin n, skepPart1 n (mergeSkep n gP gM) r.val = ρ r + 1) →
      ∀ p, L + 1 ≤ gM p ∧ gM p ≤ (L + 1) + M := by
    intro gM hsk hpa p
    let gM' : DeltaMinus n → ℤ := fun q => gM q - 1
    have hge : (fun q => gM' q + 1) = gM := funext fun q => by dsimp [gM']; ring
    have hsk' : IsSkep n (mergeSkep n gP gM') := (hshift_skep gM').mp (hge.symm ▸ hsk)
    have hpa' : ∀ r : Fin n, skepPart1 n (mergeSkep n gP gM') r.val = ρ r := fun r => by
      have h := hshift_part gM' r
      rw [hge] at h
      linarith [hpa r]
    have hb := hbound_ρ gM' hsk' hpa' p
    dsimp only [gM'] at hb
    constructor <;> linarith
  rw [skepExt_eq_box gP (fun r => ρ r + 1) hbound_ρ1, skepExt_eq_box gP ρ hbound_ρ]
  unfold skepExtBox
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have heq : (fun p : DeltaMinus n => L + 1 + ((f p).val : ℤ)) =
      fun p => (L + ((f p).val : ℤ)) + 1 := funext fun p => by ring
  rw [heq, hshift_skep]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun r => ?_⟩
  · have := hshift_part (fun p => L + (f p).val) r; linarith [h2 r]
  · rw [hshift_part]; linarith [h2 r]

/-- Log-supermodularity of `skepExt n gP` from Ahlswede-Daykin (`ad_intBox`). -/
private lemma skepExt_supermod {n : ℕ} (gP : DeltaPlus n → ℤ) (ρ1 ρ2 : Fin n → ℤ) :
    skepExt n gP ρ1 * skepExt n gP ρ2 ≤
      skepExt n gP (fun r => min (ρ1 r) (ρ2 r)) * skepExt n gP (fun r => max (ρ1 r) (ρ2 r)) := by
  let K (ρ : Fin n → ℤ) (gM : DeltaMinus n → ℤ) : Prop :=
    IsSkep n (mergeSkep n gP gM) ∧ ∀ r : Fin n, skepPart1 n (mergeSkep n gP gM) r.val = ρ r
  have hK_closed : ∀ x1 x2 y1 y2, K x1 y1 → K x2 y2 →
      K (fun r => min (x1 r) (x2 r)) (fun p => min (y1 p) (y2 p)) ∧
      K (fun r => max (x1 r) (x2 r)) (fun p => max (y1 p) (y2 p)) := by
    intro x1 x2 y1 y2 ⟨hs1, hp1⟩ ⟨hs2, hp2⟩
    have hmerge_min (i j : ℕ) (hij : i + j ≤ n) :
        mergeSkep n gP (fun p => min (y1 p) (y2 p)) i j =
          min (mergeSkep n gP y1 i j) (mergeSkep n gP y2 i j) := by
      simp only [mergeSkep, dif_pos hij]; split_ifs <;> simp
    have hmerge_max (i j : ℕ) (hij : i + j ≤ n) :
        mergeSkep n gP (fun p => max (y1 p) (y2 p)) i j =
          max (mergeSkep n gP y1 i j) (mergeSkep n gP y2 i j) := by
      simp only [mergeSkep, dif_pos hij]; split_ifs <;> simp
    have hdiff_mm (a1 a2 b1 b2 c1 c2 d1 d2 : ℤ)
        (h1 : a1 - b1 ≤ c1 - d1) (h2 : a2 - b2 ≤ c2 - d2)
        (hsame : (a1 = a2 ∧ b1 = b2) ∨ (c1 = c2 ∧ d1 = d2)) :
        min a1 a2 - min b1 b2 ≤ min c1 c2 - min d1 d2 ∧
        max a1 a2 - max b1 b2 ≤ max c1 c2 - max d1 d2 := by
      rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> omega
    have hsk_mm : IsSkep n (mergeSkep n gP (fun p => min (y1 p) (y2 p))) ∧
        IsSkep n (mergeSkep n gP (fun p => max (y1 p) (y2 p))) := by
      have hsame_par : ∀ i1 j1 i2 j2 : ℕ, i1 + j1 ≤ n → i2 + j2 ≤ n →
          (i1 + j1 + n) % 2 = 0 → (i2 + j2 + n) % 2 = 0 →
          mergeSkep n gP y1 i1 j1 = mergeSkep n gP y2 i1 j1 ∧
          mergeSkep n gP y1 i2 j2 = mergeSkep n gP y2 i2 j2 := by
        intro i1 j1 i2 j2 h1 h2 p1 p2
        simp [mergeSkep, h1, h2, p1, p2]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
      · intro i j hij
        rw [hmerge_min _ _ (by omega), hmerge_min _ _ (by omega), hmerge_min _ _ (by omega), hmerge_min _ _ (by omega)]
        refine (hdiff_mm _ _ _ _ _ _ _ _ (hs1.1 i j hij) (hs2.1 i j hij) ?_).1
        by_cases hp : (i + j + n) % 2 = 0
        · exact Or.inl (hsame_par i j (i + 1) (j + 1) (by omega) (by omega) hp (by omega))
        · exact Or.inr (hsame_par (i + 1) j (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega))
      · intro i j hij
        rw [hmerge_min _ _ (by omega), hmerge_min _ _ (by omega), hmerge_min _ _ (by omega), hmerge_min _ _ (by omega)]
        refine (hdiff_mm _ _ _ _ _ _ _ _ (hs1.2.1 i j hij) (hs2.2.1 i j hij) ?_).1
        by_cases hp : (i + j + n) % 2 = 0
        · exact Or.inl (hsame_par i j (i + 1) (j + 1) (by omega) (by omega) hp (by omega))
        · exact Or.inr (hsame_par i (j + 1) (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega))
      · intro i j hj hij
        rw [hmerge_min _ _ (by omega), hmerge_min _ _ (by omega), hmerge_min _ _ (by omega), hmerge_min _ _ (by omega)]
        refine (hdiff_mm _ _ _ _ _ _ _ _ (hs1.2.2.1 i j hj hij) (hs2.2.2.1 i j hj hij) ?_).1
        by_cases hp : (i + j + n) % 2 = 0
        · exact Or.inl (hsame_par i j (i + 1) (j - 1) (by omega) (by omega) hp (by omega))
        · exact Or.inr (hsame_par i (j - 1) (i + 1) (j - 2) (by omega) (by omega) (by omega) (by omega))
      · intro i j hj hij
        rw [hmerge_min _ _ (by omega), hmerge_min _ _ (by omega), hmerge_min _ _ (by omega), hmerge_min _ _ (by omega)]
        refine (hdiff_mm _ _ _ _ _ _ _ _ (hs1.2.2.2.1 i j hj hij) (hs2.2.2.2.1 i j hj hij) ?_).1
        by_cases hp : (i + j + n) % 2 = 0
        · exact Or.inl (hsame_par i j (i + 1) (j - 1) (by omega) (by omega) hp (by omega))
        · exact Or.inr (hsame_par (i + 1) j (i + 2) (j - 1) (by omega) (by omega) (by omega) (by omega))
      · intro hn2
        rw [hmerge_min 0 0 (by omega), hmerge_min 1 1 (by omega)]
        have := hs1.2.2.2.2 hn2; have := hs2.2.2.2.2 hn2; omega
      · intro i j hij
        rw [hmerge_max _ _ (by omega), hmerge_max _ _ (by omega), hmerge_max _ _ (by omega), hmerge_max _ _ (by omega)]
        refine (hdiff_mm _ _ _ _ _ _ _ _ (hs1.1 i j hij) (hs2.1 i j hij) ?_).2
        by_cases hp : (i + j + n) % 2 = 0
        · exact Or.inl (hsame_par i j (i + 1) (j + 1) (by omega) (by omega) hp (by omega))
        · exact Or.inr (hsame_par (i + 1) j (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega))
      · intro i j hij
        rw [hmerge_max _ _ (by omega), hmerge_max _ _ (by omega), hmerge_max _ _ (by omega), hmerge_max _ _ (by omega)]
        refine (hdiff_mm _ _ _ _ _ _ _ _ (hs1.2.1 i j hij) (hs2.2.1 i j hij) ?_).2
        by_cases hp : (i + j + n) % 2 = 0
        · exact Or.inl (hsame_par i j (i + 1) (j + 1) (by omega) (by omega) hp (by omega))
        · exact Or.inr (hsame_par i (j + 1) (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega))
      · intro i j hj hij
        rw [hmerge_max _ _ (by omega), hmerge_max _ _ (by omega), hmerge_max _ _ (by omega), hmerge_max _ _ (by omega)]
        refine (hdiff_mm _ _ _ _ _ _ _ _ (hs1.2.2.1 i j hj hij) (hs2.2.2.1 i j hj hij) ?_).2
        by_cases hp : (i + j + n) % 2 = 0
        · exact Or.inl (hsame_par i j (i + 1) (j - 1) (by omega) (by omega) hp (by omega))
        · exact Or.inr (hsame_par i (j - 1) (i + 1) (j - 2) (by omega) (by omega) (by omega) (by omega))
      · intro i j hj hij
        rw [hmerge_max _ _ (by omega), hmerge_max _ _ (by omega), hmerge_max _ _ (by omega), hmerge_max _ _ (by omega)]
        refine (hdiff_mm _ _ _ _ _ _ _ _ (hs1.2.2.2.1 i j hj hij) (hs2.2.2.2.1 i j hj hij) ?_).2
        by_cases hp : (i + j + n) % 2 = 0
        · exact Or.inl (hsame_par i j (i + 1) (j - 1) (by omega) (by omega) hp (by omega))
        · exact Or.inr (hsame_par (i + 1) j (i + 2) (j - 1) (by omega) (by omega) (by omega) (by omega))
      · intro hn2
        rw [hmerge_max 0 0 (by omega), hmerge_max 1 1 (by omega)]
        have := hs1.2.2.2.2 hn2; have := hs2.2.2.2.2 hn2; omega
    refine ⟨⟨hsk_mm.1, fun r => ?_⟩, ⟨hsk_mm.2, fun r => ?_⟩⟩
    · unfold skepPart1; dsimp only
      have h1 : (cornerPt n (2 * r.val + 1)).1 + (cornerPt n (2 * r.val + 1)).2 ≤ n := by
        unfold cornerPt; split_ifs <;> omega
      have h0 : (cornerPt n (2 * r.val)).1 + (cornerPt n (2 * r.val)).2 ≤ n ∧
          ((cornerPt n (2 * r.val)).1 + (cornerPt n (2 * r.val)).2 + n) % 2 = 0 := by
        unfold cornerPt; split_ifs <;> omega
      rw [hmerge_min _ _ h1, hmerge_min _ _ h0.1]
      have heq0 : mergeSkep n gP y1 (cornerPt n (2 * r.val)).1 (cornerPt n (2 * r.val)).2 =
          mergeSkep n gP y2 (cornerPt n (2 * r.val)).1 (cornerPt n (2 * r.val)).2 := by
        simp [mergeSkep, h0.1, h0.2]
      have p1 := hp1 r; have p2 := hp2 r; unfold skepPart1 at p1 p2; dsimp only at p1 p2
      omega
    · unfold skepPart1; dsimp only
      have h1 : (cornerPt n (2 * r.val + 1)).1 + (cornerPt n (2 * r.val + 1)).2 ≤ n := by
        unfold cornerPt; split_ifs <;> omega
      have h0 : (cornerPt n (2 * r.val)).1 + (cornerPt n (2 * r.val)).2 ≤ n ∧
          ((cornerPt n (2 * r.val)).1 + (cornerPt n (2 * r.val)).2 + n) % 2 = 0 := by
        unfold cornerPt; split_ifs <;> omega
      rw [hmerge_max _ _ h1, hmerge_max _ _ h0.1]
      have heq0 : mergeSkep n gP y1 (cornerPt n (2 * r.val)).1 (cornerPt n (2 * r.val)).2 =
          mergeSkep n gP y2 (cornerPt n (2 * r.val)).1 (cornerPt n (2 * r.val)).2 := by
        simp [mergeSkep, h0.1, h0.2]
      have p1 := hp1 r; have p2 := hp2 r; unfold skepPart1 at p1 p2; dsimp only at p1 p2
      omega
  -- Choose one common large box [L, L + M] covering ρ1, ρ2, min ρ1 ρ2, max ρ1 ρ2!
  set maxP : ℤ := absSumP gP
  set maxR1 : ℤ := absSumR ρ1
  set maxR2 : ℤ := absSumR ρ2
  set maxR : ℤ := max maxR1 maxR2
  set L : ℤ := -(maxP + maxR + 2 * (n : ℤ) * maxP + 1)
  set M : ℕ := (2 * (maxP + maxR + 2 * (n : ℤ) * maxP + 1)).toNat
  have hmaxP_nn : 0 ≤ maxP := absSumP_nonneg gP
  have hmaxR1_nn : 0 ≤ maxR1 := absSumR_nonneg ρ1
  have hmaxR_nn : 0 ≤ maxR := le_trans hmaxR1_nn (le_max_left _ _)
  have hnn : 0 ≤ maxP + maxR + 2 * (n : ℤ) * maxP + 1 := by
    have : 0 ≤ (n : ℤ) * maxP := mul_nonneg (Nat.cast_nonneg n) hmaxP_nn
    linarith
  have hbox (ρ : Fin n → ℤ) (hρ : ∀ r, |ρ r| ≤ maxR) :
      ∀ gM : DeltaMinus n → ℤ,
        IsSkep n (mergeSkep n gP gM) → (∀ r : Fin n, skepPart1 n (mergeSkep n gP gM) r.val = ρ r) →
        ∀ p, L ≤ gM p ∧ gM p ≤ L + M :=
    skepExt_box_of_bounds gP ρ hmaxP_nn hmaxR_nn (abs_le_absSumP gP) hρ (by linarith)
      (by
        have hM : (M : ℤ) = 2 * (maxP + maxR + 2 * (n : ℤ) * maxP + 1) := by
          have : M = (2 * (maxP + maxR + 2 * (n : ℤ) * maxP + 1)).toNat := rfl
          rw [this]; exact Int.toNat_of_nonneg (by linarith)
        have hL : L = -(maxP + maxR + 2 * (n : ℤ) * maxP + 1) := rfl
        rw [hL, hM]; linarith [hmaxP_nn, hmaxR_nn, mul_nonneg (Nat.cast_nonneg n) hmaxP_nn])
  have h1_le : ∀ r, |ρ1 r| ≤ maxR := fun r =>
    le_trans (abs_le_absSumR ρ1 r) (le_max_left _ _)
  have h2_le : ∀ r, |ρ2 r| ≤ maxR := fun r =>
    le_trans (abs_le_absSumR ρ2 r) (le_max_right _ _)
  have hmin_le : ∀ r, |min (ρ1 r) (ρ2 r)| ≤ maxR := fun r => by
    have := abs_le.mp (h1_le r); have := abs_le.mp (h2_le r)
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hmax_le : ∀ r, |max (ρ1 r) (ρ2 r)| ≤ maxR := fun r => by
    have := abs_le.mp (h1_le r); have := abs_le.mp (h2_le r)
    exact abs_le.mpr ⟨by omega, by omega⟩
  rw [skepExt_eq_box gP ρ1 (hbox ρ1 h1_le),
      skepExt_eq_box gP ρ2 (hbox ρ2 h2_le),
      skepExt_eq_box gP (fun r => min (ρ1 r) (ρ2 r)) (hbox _ hmin_le),
      skepExt_eq_box gP (fun r => max (ρ1 r) (ρ2 r)) (hbox _ hmax_le)]
  convert ad_intBox K hK_closed L M ρ1 ρ2 <;>
    (unfold skepExtBox; dsimp only; congr 1; ext y; simp [K])

/-- Commutativity `skepExt n gP ρ = skepExt n gP (outer - ρ)` via one-step octahedron flip! -/
private lemma skepExt_comm {n : ℕ} (gP : DeltaPlus n → ℤ) (ρ1 ρ2 : Fin n → ℤ)
    (hsum : ∀ r : Fin n,
      let p2 := cornerPt n (2 * r.val + 2)
      let p0 := cornerPt n (2 * r.val)
      (∀ (h2 : p2.1 + p2.2 ≤ n) (hp2 : (p2.1 + p2.2 + n) % 2 = 0)
         (h0 : p0.1 + p0.2 ≤ n) (hp0 : (p0.1 + p0.2 + n) % 2 = 0),
        gP ⟨(⟨p2.1, by omega⟩, ⟨p2.2, by omega⟩), h2, hp2⟩ -
        gP ⟨(⟨p0.1, by omega⟩, ⟨p0.2, by omega⟩), h0, hp0⟩ = ρ1 r + ρ2 r)) :
    skepExt n gP ρ1 = skepExt n gP ρ2 := by
  -- Use one common box [L, L + M] for ρ1 and ρ2 and biject via octFromSkepBottom (t = -1 <-> t = +1)!
  set maxP : ℤ := absSumP gP
  set maxR : ℤ := max (absSumR ρ1) (absSumR ρ2)
  set L : ℤ := -(maxP + maxR + 2 * (n : ℤ) * maxP + 1)
  set M : ℕ := (2 * (maxP + maxR + 2 * (n : ℤ) * maxP + 1)).toNat
  have hmaxP_nn : 0 ≤ maxP := absSumP_nonneg gP
  have hmaxR_nn : 0 ≤ maxR := le_trans (absSumR_nonneg ρ1) (le_max_left _ _)
  have hnn : 0 ≤ maxP + maxR + 2 * (n : ℤ) * maxP + 1 := by
    have : 0 ≤ (n : ℤ) * maxP := mul_nonneg (Nat.cast_nonneg n) hmaxP_nn
    linarith
  have hbox (ρ : Fin n → ℤ) (hρ : ∀ r, |ρ r| ≤ maxR) :
      ∀ gM : DeltaMinus n → ℤ,
        IsSkep n (mergeSkep n gP gM) → (∀ r : Fin n, skepPart1 n (mergeSkep n gP gM) r.val = ρ r) →
        ∀ p, L ≤ gM p ∧ gM p ≤ L + M :=
    skepExt_box_of_bounds gP ρ hmaxP_nn hmaxR_nn (abs_le_absSumP gP) hρ (by linarith)
      (by
        have hM : (M : ℤ) = 2 * (maxP + maxR + 2 * (n : ℤ) * maxP + 1) := by
          have : M = (2 * (maxP + maxR + 2 * (n : ℤ) * maxP + 1)).toNat := rfl
          rw [this]; exact Int.toNat_of_nonneg (by linarith)
        have hL : L = -(maxP + maxR + 2 * (n : ℤ) * maxP + 1) := rfl
        rw [hL, hM]; linarith [hmaxP_nn, hmaxR_nn, mul_nonneg (Nat.cast_nonneg n) hmaxP_nn])
  have h1_le : ∀ r, |ρ1 r| ≤ maxR := fun r =>
    le_trans (abs_le_absSumR ρ1 r) (le_max_left _ _)
  have h2_le : ∀ r, |ρ2 r| ≤ maxR := fun r =>
    le_trans (abs_le_absSumR ρ2 r) (le_max_right _ _)
  rw [skepExt_eq_box gP ρ1 (hbox ρ1 h1_le), skepExt_eq_box gP ρ2 (hbox ρ2 h2_le)]
  -- Define the explicit involution on gM: flipM gM p := octStep (mergeSkep gP gM) (mergeSkep gP gM) p.1 p.2!
  let flipM (gM : DeltaMinus n → ℤ) : DeltaMinus n → ℤ := fun p =>
    octFromSkepBottom (mergeSkep n gP gM) p.val.1.val p.val.2.val 1
  have hflip_spec (gM : DeltaMinus n → ℤ) (a b : Fin n → ℤ)
      (hab : ∀ r, a r + b r = ρ1 r + ρ2 r)
      (hsk : IsSkep n (mergeSkep n gP gM))
      (hpa : ∀ r : Fin n, skepPart1 n (mergeSkep n gP gM) r.val = a r) :
      IsSkep n (mergeSkep n gP (flipM gM)) ∧
      (∀ r : Fin n, skepPart1 n (mergeSkep n gP (flipM gM)) r.val = b r) ∧
      flipM (flipM gM) = gM := by
    let H := octFromSkepBottom (mergeSkep n gP gM)
    have hH : IsOct n H := octFromSkepBottom_isOct _
    have hgBot_eq : ∀ i j, H i j (if (i + j + n) % 2 = 0 then 0 else -1) = mergeSkep n gP gM i j := by
      intro i j; dsimp only [H]; split_ifs with hp
      · exact octFromSkepBottom_zero _ _ _
      · exact octFromSkepBottom_neg_one _ _ _
    have hR : AllRhombi n H := skepBottom_imp_allRhombi hH (by simpa [hgBot_eq] using hsk)
    have hgTop_eq : ∀ i j, i + j ≤ n →
        H i j (if (i + j + n) % 2 = 0 then 0 else 1) = mergeSkep n gP (flipM gM) i j := by
      intro i j hij
      unfold mergeSkep
      rw [dif_pos hij]
      split_ifs with hp
      · dsimp only [H]; rw [octFromSkepBottom_zero]; simp only [mergeSkep, dif_pos hij, dif_pos hp]
      · rfl
    have hskTop : IsSkep n (mergeSkep n gP (flipM gM)) := by
      have hT := allRhombi_imp_skepTop hH hR
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i j hij; rw [← hgTop_eq _ _ (by omega), ← hgTop_eq _ _ (by omega),
          ← hgTop_eq _ _ (by omega), ← hgTop_eq _ _ (by omega)]; exact hT.1 i j hij
      · intro i j hij; rw [← hgTop_eq _ _ (by omega), ← hgTop_eq _ _ (by omega),
          ← hgTop_eq _ _ (by omega), ← hgTop_eq _ _ (by omega)]; exact hT.2.1 i j hij
      · intro i j hj hij; rw [← hgTop_eq _ _ (by omega), ← hgTop_eq _ _ (by omega),
          ← hgTop_eq _ _ (by omega), ← hgTop_eq _ _ (by omega)]; exact hT.2.2.1 i j hj hij
      · intro i j hj hij; rw [← hgTop_eq _ _ (by omega), ← hgTop_eq _ _ (by omega),
          ← hgTop_eq _ _ (by omega), ← hgTop_eq _ _ (by omega)]; exact hT.2.2.2.1 i j hj hij
      · intro hn2; rw [← hgTop_eq 0 0 (by omega), ← hgTop_eq 1 1 (by omega)]; exact hT.2.2.2.2 hn2
    have hbdry := (oct_bdry_relations hH).2.2
    have hpaTop : ∀ r : Fin n, skepPart1 n (mergeSkep n gP (flipM gM)) r.val = b r := by
      intro r
      have hr := hbdry r.val r.isLt
      have hc1 : skepPart1 n (fun i j => H i j (if (i + j + n) % 2 = 0 then 0 else 1)) r.val =
          skepPart1 n (mergeSkep n gP (flipM gM)) r.val := by
        unfold skepPart1; dsimp only
        rw [hgTop_eq _ _ (by unfold cornerPt; split_ifs <;> omega),
            hgTop_eq _ _ (by unfold cornerPt; split_ifs <;> omega)]
      have hc2 : skepPart2 n (fun i j => H i j (if (i + j + n) % 2 = 0 then 0 else -1)) r.val =
          skepPart2 n (mergeSkep n gP gM) r.val := by
        unfold skepPart2; dsimp only; rw [hgBot_eq, hgBot_eq]
      have hsum_r : skepPart1 n (mergeSkep n gP gM) r.val + skepPart2 n (mergeSkep n gP gM) r.val =
          ρ1 r + ρ2 r := by
        unfold skepPart1 skepPart2
        have h2c : (cornerPt n (2 * r.val + 2)).1 + (cornerPt n (2 * r.val + 2)).2 ≤ n ∧
            ((cornerPt n (2 * r.val + 2)).1 + (cornerPt n (2 * r.val + 2)).2 + n) % 2 = 0 := by
          unfold cornerPt; split_ifs <;> omega
        have h0c : (cornerPt n (2 * r.val)).1 + (cornerPt n (2 * r.val)).2 ≤ n ∧
            ((cornerPt n (2 * r.val)).1 + (cornerPt n (2 * r.val)).2 + n) % 2 = 0 := by
          unfold cornerPt; split_ifs <;> omega
        have hg2 : mergeSkep n gP gM (cornerPt n (2 * r.val + 2)).1 (cornerPt n (2 * r.val + 2)).2 =
            gP ⟨(⟨(cornerPt n (2 * r.val + 2)).1, by omega⟩, ⟨(cornerPt n (2 * r.val + 2)).2, by omega⟩), h2c.1, h2c.2⟩ := by
          simp [mergeSkep, h2c.1, h2c.2]
        have hg0 : mergeSkep n gP gM (cornerPt n (2 * r.val)).1 (cornerPt n (2 * r.val)).2 =
            gP ⟨(⟨(cornerPt n (2 * r.val)).1, by omega⟩, ⟨(cornerPt n (2 * r.val)).2, by omega⟩), h0c.1, h0c.2⟩ := by
          simp [mergeSkep, h0c.1, h0c.2]
        have hs := hsum r h2c.1 h2c.2 h0c.1 h0c.2
        linarith
      linarith [hpa r, hab r]
    have hinvol : flipM (flipM gM) = gM := by
      let H' := octFromSkepBottom (mergeSkep n gP (flipM gM))
      have hH' : IsOct n H' := octFromSkepBottom_isOct _
      have huniq := isOct_unique_skepBottom hH' (isOct_flip hH)
        (fun i j hij hp => by
          dsimp only [H', octFlip]; rw [octFromSkepBottom_zero, neg_zero]
          have := hgTop_eq i j hij; simp [hp] at this; exact this.symm)
        (fun i j hij hp => by
          dsimp only [H', octFlip]; rw [octFromSkepBottom_neg_one, neg_neg]
          have := hgTop_eq i j (by omega); simp [show ¬ (i + j + n) % 2 = 0 by omega] at this
          exact this.symm)
      funext p
      dsimp only [flipM]
      have ht1 : InTet n p.val.1.val p.val.2.val 1 := by
        have h1 := p.property.1; have h2 := p.property.2
        refine ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩
      have heq := huniq p.val.1.val p.val.2.val 1 ht1
      dsimp only [H', octFlip] at heq
      rw [heq]
      have := hgBot_eq p.val.1.val p.val.2.val
      simp only [show ¬ (p.val.1.val + p.val.2.val + n) % 2 = 0 by have := p.property.2; omega,
        if_false] at this
      rw [this]
      simp only [mergeSkep, dif_pos p.property.1,
        show ¬ (p.val.1.val + p.val.2.val + n) % 2 = 0 by have := p.property.2; omega, dif_neg]
      rfl
    exact ⟨hskTop, hpaTop, hinvol⟩
  unfold skepExtBox
  refine Finset.card_bij (fun f hf =>
      fun p => ⟨(flipM (fun q => L + (f q).val) p - L).toNat, by
        have hspec := (Finset.mem_filter.mp hf).2
        have ⟨hsk', hpa', _⟩ := hflip_spec (fun q => L + (f q).val) ρ1 ρ2 (fun _ => rfl) hspec.1 hspec.2
        have hb := hbox ρ2 h2_le (flipM (fun q => L + (f q).val)) hsk' hpa' p
        omega⟩) ?_ ?_ ?_
  · intro f hf
    have hspec := (Finset.mem_filter.mp hf).2
    have ⟨hsk', hpa', _⟩ := hflip_spec (fun q => L + (f q).val) ρ1 ρ2 (fun _ => rfl) hspec.1 hspec.2
    have hb := hbox ρ2 h2_le (flipM (fun q => L + (f q).val)) hsk' hpa'
    have heq : (fun p : DeltaMinus n => L + ((flipM (fun q => L + (f q).val) p - L).toNat : ℤ)) =
        flipM (fun q => L + (f q).val) := by
      funext p; have := (hb p).1; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [heq]; exact ⟨hsk', hpa'⟩
  · intro f1 hf1 f2 hf2 heq
    have hs1 := (Finset.mem_filter.mp hf1).2
    have hs2 := (Finset.mem_filter.mp hf2).2
    have ⟨hsk1, hpa1, hinv1⟩ := hflip_spec (fun q => L + (f1 q).val) ρ1 ρ2 (fun _ => rfl) hs1.1 hs1.2
    have ⟨hsk2, hpa2, hinv2⟩ := hflip_spec (fun q => L + (f2 q).val) ρ1 ρ2 (fun _ => rfl) hs2.1 hs2.2
    have hb1 := hbox ρ2 h2_le _ hsk1 hpa1
    have hb2 := hbox ρ2 h2_le _ hsk2 hpa2
    have hfm : flipM (fun q => L + (f1 q).val) = flipM (fun q => L + (f2 q).val) := by
      funext p
      have h := congrArg Fin.val (congrFun heq p)
      dsimp only at h
      have := (hb1 p).1; have := (hb2 p).1; omega
    have hback := congrArg flipM hfm
    rw [hinv1, hinv2] at hback
    funext p; apply Fin.ext
    have := congrFun hback p
    have hZ : ((f1 p).val : ℤ) = ((f2 p).val : ℤ) := by linarith
    exact_mod_cast hZ
  · intro f2 hf2
    have hs2 := (Finset.mem_filter.mp hf2).2
    have ⟨hsk1, hpa1, hinv2⟩ := hflip_spec (fun q => L + (f2 q).val) ρ2 ρ1 (fun r => add_comm _ _) hs2.1 hs2.2
    have hb1 := hbox ρ1 h1_le _ hsk1 hpa1
    let f1 : DeltaMinus n → Fin (M + 1) := fun p =>
      ⟨(flipM (fun q => L + (f2 q).val) p - L).toNat, by have := hb1 p; omega⟩
    have heq1 : (fun p : DeltaMinus n => L + ((f1 p).val : ℤ)) = flipM (fun q => L + (f2 q).val) := by
      funext p; dsimp only [f1]; rw [Int.toNat_of_nonneg (by have := (hb1 p).1; linarith)]; ring
    refine ⟨f1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq1]; exact ⟨hsk1, hpa1⟩⟩, ?_⟩
    funext p; apply Fin.ext
    dsimp only
    rw [heq1, hinv2, show L + ((f2 p).val : ℤ) - L = (f2 p).val by ring]
    exact Int.toNat_natCast (f2 p).val

/-- Express `lr a b c` as a finite sum of `skepExt n gP a` over valid `gP : DeltaPlus n → Fin (c.card + 1)`. -/
private noncomputable def plusSet (n : ℕ) (a b c : YoungDiagram) :
    Finset (DeltaPlus n → Fin (c.card + 1)) :=
  Finset.univ.filter fun fP =>
    let gP : DeltaPlus n → ℤ := fun p => ((fP p).val : ℤ)
    let g0 : ℕ → ℕ → ℤ := mergeSkep n gP (fun _ => 0)
    g0 n 0 = 0 ∧
    (∀ r < n, skepOuter n g0 r = (a.rowLen r : ℤ) + (b.rowLen r : ℤ)) ∧
    (∀ r < n, g0 (n - 1 - r) (r + 1) - g0 (n - r) r = (c.rowLen r : ℤ))

set_option maxHeartbeats 800000 in
private lemma lr_eq_sum_skepExt {n : ℕ} {a b c : YoungDiagram}
    (hac : a ≤ c) (hcard : a.card + b.card = c.card) (hn : c.card ≤ n) :
    lr a b c = ∑ fP ∈ plusSet n a b c,
      skepExt n (fun p => ((fP p).val : ℤ)) (fun r : Fin n => (a.rowLen r.val : ℤ)) := by
  rw [lr_eq_card_hiveSet hac hcard hn]
  -- Pick a uniform box [L, L + M] for all gM (for all fP in plusSet)
  set C : ℤ := (c.card : ℤ)
  set L : ℤ := -(C + C + 2 * (n : ℤ) * C + 1)
  set M : ℕ := (2 * (C + C + 2 * (n : ℤ) * C + 1)).toNat
  have hbox_all (fP : DeltaPlus n → Fin (c.card + 1)) :
      let gP : DeltaPlus n → ℤ := fun p => ((fP p).val : ℤ)
      ∀ gM : DeltaMinus n → ℤ,
        IsSkep n (mergeSkep n gP gM) →
        (∀ r : Fin n, skepPart1 n (mergeSkep n gP gM) r.val = (a.rowLen r.val : ℤ)) →
        ∀ p, L ≤ gM p ∧ gM p ≤ L + M := by
    intro gP gM hsk hpa p
    have hgP_le : ∀ q : DeltaPlus n, 0 ≤ gP q ∧ gP q ≤ C := fun q =>
      ⟨Nat.cast_nonneg _, by have := (fP q).isLt; dsimp only [gP, C]; omega⟩
    have hgP_diff : ∀ q1 q2 : DeltaPlus n, gP q1 - gP q2 ≤ 2 * C := fun q1 q2 => by
      have := hgP_le q1; have := hgP_le q2; omega
    have hbdry : ∀ r < n, -(C + C) ≤
        mergeSkep n gP gM (cornerPt n (2 * r + 1)).1 (cornerPt n (2 * r + 1)).2 ∧
        mergeSkep n gP gM (cornerPt n (2 * r + 1)).1 (cornerPt n (2 * r + 1)).2 ≤ C + C := by
      intro r hr
      have hp1 := hpa ⟨r, hr⟩; unfold skepPart1 at hp1; dsimp only at hp1
      have hcp : (cornerPt n (2 * r)).1 + (cornerPt n (2 * r)).2 ≤ n ∧
          ((cornerPt n (2 * r)).1 + (cornerPt n (2 * r)).2 + n) % 2 = 0 := by
        unfold cornerPt; split_ifs <;> omega
      have hg0 : mergeSkep n gP gM (cornerPt n (2 * r)).1 (cornerPt n (2 * r)).2 =
          gP ⟨(⟨(cornerPt n (2 * r)).1, by omega⟩, ⟨(cornerPt n (2 * r)).2, by omega⟩), hcp.1, hcp.2⟩ := by
        simp [mergeSkep, hcp.1, hcp.2]
      have h0b := hgP_le ⟨(⟨(cornerPt n (2 * r)).1, by omega⟩, ⟨(cornerPt n (2 * r)).2, by omega⟩), hcp.1, hcp.2⟩
      have ha_le : (a.rowLen r : ℤ) ≤ C := by
        have h1 : a.rowLen r ≤ a.card := by
          rw [YoungDiagram.rowLen_eq_card]; exact Finset.card_le_card (fun x hx => (mem_cells _).mpr (mem_row_iff.mp hx).1)
        omega
      rw [hg0] at hp1
      constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (a.rowLen r)]
    have hbm := skep_bounds_minus (M := 2 * C) (B_lo := -(C + C)) (B_hi := C + C)
      (by positivity) hgP_diff hsk hbdry p
    have hnn : 0 ≤ C + C + 2 * (n : ℤ) * C + 1 := by positivity
    have hM : (M : ℤ) = 2 * (C + C + 2 * (n : ℤ) * C + 1) := by
      have : M = (2 * (C + C + 2 * (n : ℤ) * C + 1)).toNat := rfl
      rw [this]; exact Int.toNat_of_nonneg (by linarith)
    have hL : L = -(C + C + 2 * (n : ℤ) * C + 1) := rfl
    have hmul : (n : ℤ) * (2 * C) = 2 * (n : ℤ) * C := by ring
    have hnn_nm : 0 ≤ (n : ℤ) * C := mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg c.card)
    constructor <;> linarith [hbm.1, hbm.2, hM, hL, hmul, hnn_nm]
  -- Rewrite RHS as card of sigma finset (fP, fM)
  let skepPairSet : Finset ((DeltaPlus n → Fin (c.card + 1)) × (DeltaMinus n → Fin (M + 1))) :=
    (plusSet n a b c).sigma (fun fP =>
      (Finset.univ : Finset (DeltaMinus n → Fin (M + 1))).filter fun fM =>
        let gP : DeltaPlus n → ℤ := fun p => ((fP p).val : ℤ)
        let gM : DeltaMinus n → ℤ := fun p => L + ((fM p).val : ℤ)
        IsSkep n (mergeSkep n gP gM) ∧
        ∀ r : Fin n, skepPart1 n (mergeSkep n gP gM) r.val = (a.rowLen r.val : ℤ))
    |>.map ⟨fun x => (x.1, x.2), fun x y h => by cases x; cases y; cases h; rfl⟩
  have hRHS : (∑ fP ∈ plusSet n a b c,
      skepExt n (fun p => ((fP p).val : ℤ)) (fun r : Fin n => (a.rowLen r.val : ℤ))) =
      skepPairSet.card := by
    rw [Finset.card_map, Finset.card_sigma]
    refine Finset.sum_congr rfl fun fP _ => ?_
    rw [skepExt_eq_box _ _ (hbox_all fP)]
    rfl
  rw [hRHS]
  -- Biject hiveSet n a b c <-> skepPairSet via octFromHiveBottom / octFromSkepBottom!
  refine Finset.card_bij (fun fh hfh =>
      let hfun := extDelta n (fun p => ((fh p).val : ℤ))
      let H := octFromHiveBottom n hfun
      let gBot (i j : ℕ) := H i j (if (i + j + n) % 2 = 0 then 0 else -1)
      have hh := (Finset.mem_filter.mp hfh).2
      have hH : IsOct n H := octFromHiveBottom_isOct _
      have hbot_eq : ∀ i j, i + j ≤ n → H i j ((i : ℤ) + j - n) = hfun i j :=
        fun i j hij => octFromHiveBottom_bottom hfun hij
      have hR : AllRhombi n H := hiveBottom_imp_allRhombi hH (by
        refine ⟨fun i j hij => ?_, fun i j hi hij => ?_, fun i j hj hij => ?_⟩ <;> dsimp only
        · rw [hbot_eq _ _ (by omega), hbot_eq _ _ (by omega), hbot_eq _ _ (by omega), hbot_eq _ _ (by omega)]; exact hh.1.1 i j hij
        · rw [hbot_eq _ _ (by omega), hbot_eq _ _ (by omega), hbot_eq _ _ (by omega), hbot_eq _ _ (by omega)]; exact hh.1.2.1 i j hi hij
        · rw [hbot_eq _ _ (by omega), hbot_eq _ _ (by omega), hbot_eq _ _ (by omega), hbot_eq _ _ (by omega)]; exact hh.1.2.2 i j hj hij)
      have hsk : IsSkep n gBot := allRhombi_imp_skepBottom hH hR
      have hbdry_rel := oct_bdry_relations hH
      have hsb : HasSkepBdry n a b c gBot := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h00 := hbdry_rel.1.1; dsimp only at h00; dsimp only [gBot]; rw [← h00, hbot_eq n 0 (by omega)]; exact hh.2.1
        · intro r hr; have := (hbdry_rel.2.2 r hr).1; dsimp only at this; rw [this, hbot_eq _ _ (by omega), hbot_eq _ _ (by omega)]; exact hh.2.2.1 r hr
        · intro r hr; have := (hbdry_rel.2.2 r hr).2.1; dsimp only at this; rw [this, hbot_eq _ _ (by omega), hbot_eq _ _ (by omega)]; exact hh.2.2.2.1 r hr
        · intro r hr; have := (hbdry_rel.2.1 r hr).1; dsimp only at this; rw [← this, hbot_eq _ _ (by omega), hbot_eq _ _ (by omega)]; exact hh.2.2.2.2 r hr
      have hbp := skep_bounds_plus hsk hsb hn hcard
      let fP : DeltaPlus n → Fin (c.card + 1) := fun p =>
        ⟨(gBot p.val.1.val p.val.2.val).toNat, by
          have := hbp p.val.1.val p.val.2.val p.property.1 p.property.2; omega⟩
      have hmerge_eq : ∀ i j, i + j ≤ n →
          mergeSkep n (fun p => ((fP p).val : ℤ)) (fun p => gBot p.val.1.val p.val.2.val) i j = gBot i j := by
        intro i j hij
        simp only [mergeSkep, dif_pos hij]
        split_ifs with hp
        · dsimp only [fP]; have := (hbp i j hij hp).1; omega
        · rfl
      have hbm := hbox_all fP (fun p => gBot p.val.1.val p.val.2.val)
        (by
          refine ⟨fun i j hij => ?_, fun i j hij => ?_, fun i j hj hij => ?_, fun i j hj hij => ?_, fun hn2 => ?_⟩
          · rw [hmerge_eq _ _ (by omega), hmerge_eq _ _ (by omega), hmerge_eq _ _ (by omega), hmerge_eq _ _ (by omega)]; exact hsk.1 i j hij
          · rw [hmerge_eq _ _ (by omega), hmerge_eq _ _ (by omega), hmerge_eq _ _ (by omega), hmerge_eq _ _ (by omega)]; exact hsk.2.1 i j hij
          · rw [hmerge_eq _ _ (by omega), hmerge_eq _ _ (by omega), hmerge_eq _ _ (by omega), hmerge_eq _ _ (by omega)]; exact hsk.2.2.1 i j hj hij
          · rw [hmerge_eq _ _ (by omega), hmerge_eq _ _ (by omega), hmerge_eq _ _ (by omega), hmerge_eq _ _ (by omega)]; exact hsk.2.2.2.1 i j hj hij
          · rw [hmerge_eq 0 0 (by omega), hmerge_eq 1 1 (by omega)]; exact hsk.2.2.2.2 hn2)
        (fun r => by
          unfold skepPart1; dsimp only
          rw [hmerge_eq _ _ (by unfold cornerPt; split_ifs <;> omega),
              hmerge_eq _ _ (by unfold cornerPt; split_ifs <;> omega)]
          exact hsb.2.1 r.val r.isLt)
      let fM : DeltaMinus n → Fin (M + 1) := fun p =>
        ⟨(gBot p.val.1.val p.val.2.val - L).toNat, by have := hbm p; omega⟩
      (fP, fM)) ?_ ?_ ?_
  · -- Maps into skepPairSet
    intro fh hfh
    dsimp only
    let hfun := extDelta n (fun p => ((fh p).val : ℤ))
    let H := octFromHiveBottom n hfun
    let gBot := fun i j : ℕ => H i j (if (i + j + n) % 2 = 0 then 0 else -1)
    have hh := (Finset.mem_filter.mp hfh).2
    have hH : IsOct n H := octFromHiveBottom_isOct _
    have hbot_eq : ∀ i j, i + j ≤ n → H i j ((i : ℤ) + j - n) = hfun i j :=
      fun i j hij => octFromHiveBottom_bottom hfun hij
    have hR : AllRhombi n H := hiveBottom_imp_allRhombi hH (by
      refine ⟨fun i j hij => ?_, fun i j hi hij => ?_, fun i j hj hij => ?_⟩ <;> dsimp only
      · rw [hbot_eq _ _ (by omega), hbot_eq _ _ (by omega), hbot_eq _ _ (by omega), hbot_eq _ _ (by omega)]; exact hh.1.1 i j hij
      · rw [hbot_eq _ _ (by omega), hbot_eq _ _ (by omega), hbot_eq _ _ (by omega), hbot_eq _ _ (by omega)]; exact hh.1.2.1 i j hi hij
      · rw [hbot_eq _ _ (by omega), hbot_eq _ _ (by omega), hbot_eq _ _ (by omega), hbot_eq _ _ (by omega)]; exact hh.1.2.2 i j hj hij)
    have hsk : IsSkep n gBot := allRhombi_imp_skepBottom hH hR
    have hbdry_rel := oct_bdry_relations hH
    have hsb : HasSkepBdry n a b c gBot := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h00 := hbdry_rel.1.1; dsimp only at h00; dsimp only [gBot]; rw [← h00, hbot_eq n 0 (by omega)]; exact hh.2.1
      · intro r hr; have := (hbdry_rel.2.2 r hr).1; dsimp only at this; rw [this, hbot_eq _ _ (by omega), hbot_eq _ _ (by omega)]; exact hh.2.2.1 r hr
      · intro r hr; have := (hbdry_rel.2.2 r hr).2.1; dsimp only at this; rw [this, hbot_eq _ _ (by omega), hbot_eq _ _ (by omega)]; exact hh.2.2.2.1 r hr
      · intro r hr; have := (hbdry_rel.2.1 r hr).1; dsimp only at this; rw [← this, hbot_eq _ _ (by omega), hbot_eq _ _ (by omega)]; exact hh.2.2.2.2 r hr
    have hbp := skep_bounds_plus hsk hsb hn hcard
    simp only [skepPairSet, Finset.mem_map, Finset.mem_sigma, Function.Embedding.coeFn_mk]
    refine ⟨⟨_, _⟩, ⟨?_, ?_⟩, rfl⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · simp only [mergeSkep, dif_pos (le_refl n), show (n + 0 + n) % 2 = 0 by omega, dif_pos, if_true]
        have hs0 := hsb.1; dsimp only [gBot] at hs0; simp only [show (n + 0 + n) % 2 = 0 by omega, if_true] at hs0
        rw [dif_pos (by omega)]; exact_mod_cast congrArg Int.toNat hs0
      · intro r hr
        unfold skepOuter
        have h2c : (cornerPt n (2 * r + 2)).1 + (cornerPt n (2 * r + 2)).2 ≤ n ∧
            ((cornerPt n (2 * r + 2)).1 + (cornerPt n (2 * r + 2)).2 + n) % 2 = 0 := by
          unfold cornerPt; split_ifs <;> omega
        have h0c : (cornerPt n (2 * r)).1 + (cornerPt n (2 * r)).2 ≤ n ∧
            ((cornerPt n (2 * r)).1 + (cornerPt n (2 * r)).2 + n) % 2 = 0 := by
          unfold cornerPt; split_ifs <;> omega
        simp only [mergeSkep, dif_pos h2c.1, dif_pos h2c.2, dif_pos h0c.1, dif_pos h0c.2]
        have b2 := (hbp _ _ h2c.1 h2c.2).1; have b0 := (hbp _ _ h0c.1 h0c.2).1
        dsimp only [gBot, H] at b2 b0; simp only [h2c.2, h0c.2, if_true] at b2 b0
        have s1 := hsb.2.1 r hr; have s2 := hsb.2.2.1 r hr
        unfold skepPart1 at s1; unfold skepPart2 at s2; dsimp only [gBot] at s1 s2
        simp only [h2c.2, h0c.2, if_true] at s1 s2 ⊢
        rw [Int.toNat_of_nonneg b2, Int.toNat_of_nonneg b0]
        linarith
      · intro r hr
        have h1 : n - 1 - r + (r + 1) ≤ n ∧ (n - 1 - r + (r + 1) + n) % 2 = 0 := by omega
        have h2 : n - r + r ≤ n ∧ (n - r + r + n) % 2 = 0 := by omega
        simp only [mergeSkep, dif_pos h1.1, dif_pos h1.2, dif_pos h2.1, dif_pos h2.2]
        have b1 := (hbp _ _ h1.1 h1.2).1; have b2 := (hbp _ _ h2.1 h2.2).1
        dsimp only [gBot, H] at b1 b2; simp only [h1.2, h2.2, if_true] at b1 b2
        have sc := hsb.2.2.2 r hr; dsimp only [gBot] at sc
        simp only [h1.2, h2.2, if_true] at sc ⊢
        rw [Int.toNat_of_nonneg b1, Int.toNat_of_nonneg b2]
        linarith
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · set fP : DeltaPlus n → Fin (c.card + 1) := fun p =>
          ⟨(gBot p.val.1.val p.val.2.val).toNat, by
            have := hbp p.val.1.val p.val.2.val p.property.1 p.property.2; omega⟩
        have hmerge0 : ∀ i j, i + j ≤ n →
            mergeSkep n (fun p => ((fP p).val : ℤ)) (fun p => gBot p.val.1.val p.val.2.val) i j = gBot i j := by
          intro i j hij
          simp only [mergeSkep, dif_pos hij]
          split_ifs with hp
          · dsimp only [fP]; have := (hbp i j hij hp).1; omega
          · rfl
        have hbm_all := hbox_all fP (fun p => gBot p.val.1.val p.val.2.val)
          (isSkep_congr (fun i j hij => (hmerge0 i j hij).symm) hsk)
          (fun r => by
            unfold skepPart1; dsimp only
            rw [hmerge0 _ _ (by unfold cornerPt; split_ifs <;> omega),
                hmerge0 _ _ (by unfold cornerPt; split_ifs <;> omega)]
            exact hsb.2.1 r.val r.isLt)
        have hmerge_full : ∀ i j, i + j ≤ n → mergeSkep n (fun p => ((fP p).val : ℤ))
            (fun p => L + ((gBot p.val.1.val p.val.2.val - L).toNat : ℤ)) i j = gBot i j := by
          intro i j hij
          simp only [mergeSkep, dif_pos hij]
          split_ifs with hp
          · dsimp only [fP]; have := (hbp i j hij hp).1; omega
          · have := (hbm_all ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hij, by dsimp; omega⟩).1
            rw [Int.toNat_of_nonneg (by linarith)]; ring
        exact isSkep_congr (fun i j hij => (hmerge_full i j hij).symm) hsk
      · intro r
        unfold skepPart1
        have h1c : (cornerPt n (2 * r.val + 1)).1 + (cornerPt n (2 * r.val + 1)).2 ≤ n ∧
            ((cornerPt n (2 * r.val + 1)).1 + (cornerPt n (2 * r.val + 1)).2 + n) % 2 = 1 := by
          unfold cornerPt; split_ifs <;> omega
        have h0c : (cornerPt n (2 * r.val)).1 + (cornerPt n (2 * r.val)).2 ≤ n ∧
            ((cornerPt n (2 * r.val)).1 + (cornerPt n (2 * r.val)).2 + n) % 2 = 0 := by
          unfold cornerPt; split_ifs <;> omega
        simp only [mergeSkep, dif_pos h1c.1, show ¬ ((cornerPt n (2 * r.val + 1)).1 +
          (cornerPt n (2 * r.val + 1)).2 + n) % 2 = 0 by omega, dif_neg, dif_pos h0c.1, dif_pos h0c.2]
        have b0 := (hbp _ _ h0c.1 h0c.2).1; dsimp only [gBot, H] at b0; simp only [h0c.2, if_true] at b0
        have hs := hsb.2.1 r.val r.isLt; unfold skepPart1 at hs; dsimp only at hs
        have hbm : L ≤ gBot (cornerPt n (2 * r.val + 1)).1 (cornerPt n (2 * r.val + 1)).2 := by
          have ha_le : (a.rowLen r.val : ℤ) ≤ C := by
            have h1 : a.rowLen r.val ≤ a.card := by
              rw [YoungDiagram.rowLen_eq_card]; exact Finset.card_le_card (fun x hx => (mem_cells _).mpr (mem_row_iff.mp hx).1)
            omega
          have b0u := (hbp _ _ h0c.1 h0c.2).2; dsimp only [gBot, H] at b0u; simp only [h0c.2, if_true] at b0u
          have hL_eq : L = -(C + C + 2 * (n : ℤ) * C + 1) := rfl
          have hnn_nm : 0 ≤ (n : ℤ) * C := mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg c.card)
          have hC_eq : C = (c.card : ℤ) := rfl
          dsimp only [gBot, H]; simp only [h0c.2, if_true,
            show ¬ ((cornerPt n (2 * r.val + 1)).1 + (cornerPt n (2 * r.val + 1)).2 + n) % 2 = 0 by omega, if_false]
          dsimp only [gBot, H] at hs; simp only [h0c.2, if_true,
            show ¬ ((cornerPt n (2 * r.val + 1)).1 + (cornerPt n (2 * r.val + 1)).2 + n) % 2 = 0 by omega, if_false] at hs
          linarith [Nat.cast_nonneg (α := ℤ) (a.rowLen r.val), Nat.cast_nonneg (α := ℤ) c.card]
        dsimp only [gBot, H] at hbm; simp only [show ¬ ((cornerPt n (2 * r.val + 1)).1 +
          (cornerPt n (2 * r.val + 1)).2 + n) % 2 = 0 by omega, if_false] at hbm
        simp only [dite_false, if_false, h0c.2, if_true]
        rw [Int.toNat_of_nonneg (by linarith [hbm]), Int.toNat_of_nonneg b0]
        have hs' : gBot (cornerPt n (2 * r.val + 1)).1 (cornerPt n (2 * r.val + 1)).2 -
            gBot (cornerPt n (2 * r.val)).1 (cornerPt n (2 * r.val)).2 = (a.rowLen r.val : ℤ) := hs
        dsimp only [gBot, H] at hs'; simp only [h0c.2, if_true,
          show ¬ ((cornerPt n (2 * r.val + 1)).1 + (cornerPt n (2 * r.val + 1)).2 + n) % 2 = 0 by omega, if_false] at hs'
        linarith
  · -- Injective (from isOct_unique_skepBottom!)
    intro fh1 hfh1 fh2 hfh2 heq
    have hPeq : (Prod.mk.inj heq).1 = (Prod.mk.inj heq).1 := rfl
    let H1 := octFromHiveBottom n (extDelta n (fun p => ((fh1 p).val : ℤ)))
    let H2 := octFromHiveBottom n (extDelta n (fun p => ((fh2 p).val : ℤ)))
    have hH1 : IsOct n H1 := octFromHiveBottom_isOct _
    have hH2 : IsOct n H2 := octFromHiveBottom_isOct _
    have huniq := isOct_unique_skepBottom hH1 hH2
      (fun i j hij hp => by
        have h := congrArg Fin.val (congrFun (Prod.mk.inj heq).1 ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hij, hp⟩)
        dsimp only at h
        have hb1 := (Finset.mem_filter.mp hfh1).2
        have hb2 := (Finset.mem_filter.mp hfh2).2
        have hbot1 : ∀ i' j', i' + j' ≤ n → H1 i' j' ((i' : ℤ) + j' - n) = extDelta n (fun p => ((fh1 p).val : ℤ)) i' j' :=
          fun i' j' h' => octFromHiveBottom_bottom _ h'
        have hbot2 : ∀ i' j', i' + j' ≤ n → H2 i' j' ((i' : ℤ) + j' - n) = extDelta n (fun p => ((fh2 p).val : ℤ)) i' j' :=
          fun i' j' h' => octFromHiveBottom_bottom _ h'
        have hR1 := hiveBottom_imp_allRhombi hH1 (by
          refine ⟨fun i' j' h' => ?_, fun i' j' hi' h' => ?_, fun i' j' hj' h' => ?_⟩ <;> dsimp only
          · rw [hbot1 _ _ (by omega), hbot1 _ _ (by omega), hbot1 _ _ (by omega), hbot1 _ _ (by omega)]; exact hb1.1.1 i' j' h'
          · rw [hbot1 _ _ (by omega), hbot1 _ _ (by omega), hbot1 _ _ (by omega), hbot1 _ _ (by omega)]; exact hb1.1.2.1 i' j' hi' h'
          · rw [hbot1 _ _ (by omega), hbot1 _ _ (by omega), hbot1 _ _ (by omega), hbot1 _ _ (by omega)]; exact hb1.1.2.2 i' j' hj' h')
        have hR2 := hiveBottom_imp_allRhombi hH2 (by
          refine ⟨fun i' j' h' => ?_, fun i' j' hi' h' => ?_, fun i' j' hj' h' => ?_⟩ <;> dsimp only
          · rw [hbot2 _ _ (by omega), hbot2 _ _ (by omega), hbot2 _ _ (by omega), hbot2 _ _ (by omega)]; exact hb2.1.1 i' j' h'
          · rw [hbot2 _ _ (by omega), hbot2 _ _ (by omega), hbot2 _ _ (by omega), hbot2 _ _ (by omega)]; exact hb2.1.2.1 i' j' hi' h'
          · rw [hbot2 _ _ (by omega), hbot2 _ _ (by omega), hbot2 _ _ (by omega), hbot2 _ _ (by omega)]; exact hb2.1.2.2 i' j' hj' h')
        have hr1 := oct_bdry_relations hH1
        have hr2 := oct_bdry_relations hH2
        have hbp1 := skep_bounds_plus (allRhombi_imp_skepBottom hH1 hR1)
          ⟨by dsimp only; have h00 := hr1.1.1; dsimp only at h00; rw [← h00, hbot1 n 0 (by omega)]; exact hb1.2.1,
           fun r hr => by have := (hr1.2.2 r hr).1; dsimp only at this; rw [this, hbot1 _ _ (by omega), hbot1 _ _ (by omega)]; exact hb1.2.2.1 r hr,
           fun r hr => by have := (hr1.2.2 r hr).2.1; dsimp only at this; rw [this, hbot1 _ _ (by omega), hbot1 _ _ (by omega)]; exact hb1.2.2.2.1 r hr,
           fun r hr => by dsimp only; have := (hr1.2.1 r hr).1; dsimp only at this; rw [← this, hbot1 _ _ (by omega), hbot1 _ _ (by omega)]; exact hb1.2.2.2.2 r hr⟩
          hn hcard i j hij hp
        have hbp2 := skep_bounds_plus (allRhombi_imp_skepBottom hH2 hR2)
          ⟨by dsimp only; have h00 := hr2.1.1; dsimp only at h00; rw [← h00, hbot2 n 0 (by omega)]; exact hb2.2.1,
           fun r hr => by have := (hr2.2.2 r hr).1; dsimp only at this; rw [this, hbot2 _ _ (by omega), hbot2 _ _ (by omega)]; exact hb2.2.2.1 r hr,
           fun r hr => by have := (hr2.2.2 r hr).2.1; dsimp only at this; rw [this, hbot2 _ _ (by omega), hbot2 _ _ (by omega)]; exact hb2.2.2.2.1 r hr,
           fun r hr => by dsimp only; have := (hr2.2.1 r hr).1; dsimp only at this; rw [← this, hbot2 _ _ (by omega), hbot2 _ _ (by omega)]; exact hb2.2.2.2.2 r hr⟩
          hn hcard i j hij hp
        simp only [hp, if_true] at h hbp1 hbp2
        have h1z : (H1 i j 0).toNat = (H2 i j 0).toNat := by convert h using 2 <;> simp [H1, H2, hp]
        omega)
      (fun i j hij hp => by
        have h := congrArg Fin.val (congrFun (Prod.mk.inj heq).2 ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), by dsimp; omega, hp⟩)
        dsimp only at h
        have hnp : ¬ (i + j + n) % 2 = 0 := by omega
        simp only [hnp, if_false] at h
        -- Both H1 i j (-1) and H2 i j (-1) are >= L!
        have hb1 := (Finset.mem_filter.mp hfh1).2
        have hb2 := (Finset.mem_filter.mp hfh2).2
        have hgeL (fh : Delta n → Fin (c.card + 1))
            (hfh : IsHive n (extDelta n (fun p => ((fh p).val : ℤ))) ∧
                   HasHiveBdry n a b c (extDelta n (fun p => ((fh p).val : ℤ)))) :
            L ≤ octFromHiveBottom n (extDelta n (fun p => ((fh p).val : ℤ))) i j (-1) := by
          let H := octFromHiveBottom n (extDelta n (fun p => ((fh p).val : ℤ)))
          have hH : IsOct n H := octFromHiveBottom_isOct _
          have hbot : ∀ i' j', i' + j' ≤ n → H i' j' ((i' : ℤ) + j' - n) = extDelta n (fun p => ((fh p).val : ℤ)) i' j' :=
            fun i' j' h' => octFromHiveBottom_bottom _ h'
          have hR := hiveBottom_imp_allRhombi hH (by
            refine ⟨fun i' j' h' => ?_, fun i' j' hi' h' => ?_, fun i' j' hj' h' => ?_⟩ <;> dsimp only
            · rw [hbot _ _ (by omega), hbot _ _ (by omega), hbot _ _ (by omega), hbot _ _ (by omega)]; exact hfh.1.1 i' j' h'
            · rw [hbot _ _ (by omega), hbot _ _ (by omega), hbot _ _ (by omega), hbot _ _ (by omega)]; exact hfh.1.2.1 i' j' hi' h'
            · rw [hbot _ _ (by omega), hbot _ _ (by omega), hbot _ _ (by omega), hbot _ _ (by omega)]; exact hfh.1.2.2 i' j' hj' h')
          have hr := oct_bdry_relations hH
          have hsk := allRhombi_imp_skepBottom hH hR
          have hsb : HasSkepBdry n a b c (fun i' j' => H i' j' (if (i' + j' + n) % 2 = 0 then 0 else -1)) :=
            ⟨by dsimp only; have h00 := hr.1.1; dsimp only at h00; rw [← h00, hbot n 0 (by omega)]; exact hfh.2.1,
             fun r hrr => by have := (hr.2.2 r hrr).1; dsimp only at this; rw [this, hbot _ _ (by omega), hbot _ _ (by omega)]; exact hfh.2.2.1 r hrr,
             fun r hrr => by have := (hr.2.2 r hrr).2.1; dsimp only at this; rw [this, hbot _ _ (by omega), hbot _ _ (by omega)]; exact hfh.2.2.2.1 r hrr,
             fun r hrr => by dsimp only; have := (hr.2.1 r hrr).1; dsimp only at this; rw [← this, hbot _ _ (by omega), hbot _ _ (by omega)]; exact hfh.2.2.2.2 r hrr⟩
          have hbp := skep_bounds_plus hsk hsb hn hcard
          let fP : DeltaPlus n → Fin (c.card + 1) := fun p =>
            ⟨(H p.val.1.val p.val.2.val 0).toNat, by have := hbp p.val.1.val p.val.2.val p.property.1 p.property.2; simp [p.property.2] at this; omega⟩
          have hbm := hbox_all fP (fun p => H p.val.1.val p.val.2.val (-1))
            (by
              have heq_m : ∀ i' j', i' + j' ≤ n →
                  mergeSkep n (fun p => ((fP p).val : ℤ)) (fun p => H p.val.1.val p.val.2.val (-1)) i' j' =
                  H i' j' (if (i' + j' + n) % 2 = 0 then 0 else -1) := by
                intro i' j' hij'
                simp only [mergeSkep, dif_pos hij']
                split_ifs with hp'
                · dsimp only [fP]; have := (hbp i' j' hij' hp').1; simp [hp'] at this; omega
                · rfl
              refine ⟨fun i' j' h' => ?_, fun i' j' h' => ?_, fun i' j' hj' h' => ?_, fun i' j' hj' h' => ?_, fun hn2 => ?_⟩ <;>
                rw [heq_m _ _ (by omega), heq_m _ _ (by omega)]
              · rw [heq_m _ _ (by omega), heq_m _ _ (by omega)]; exact hsk.1 i' j' h'
              · rw [heq_m _ _ (by omega), heq_m _ _ (by omega)]; exact hsk.2.1 i' j' h'
              · rw [heq_m _ _ (by omega), heq_m _ _ (by omega)]; exact hsk.2.2.1 i' j' hj' h'
              · rw [heq_m _ _ (by omega), heq_m _ _ (by omega)]; exact hsk.2.2.2.1 i' j' hj' h'
              · exact hsk.2.2.2.2 hn2)
            (fun r => by
              unfold skepPart1
              have h1c : (cornerPt n (2 * r.val + 1)).1 + (cornerPt n (2 * r.val + 1)).2 ≤ n ∧
                  ((cornerPt n (2 * r.val + 1)).1 + (cornerPt n (2 * r.val + 1)).2 + n) % 2 = 1 := by
                unfold cornerPt; split_ifs <;> omega
              have h0c : (cornerPt n (2 * r.val)).1 + (cornerPt n (2 * r.val)).2 ≤ n ∧
                  ((cornerPt n (2 * r.val)).1 + (cornerPt n (2 * r.val)).2 + n) % 2 = 0 := by
                unfold cornerPt; split_ifs <;> omega
              simp only [mergeSkep, dif_pos h1c.1, show ¬ ((cornerPt n (2 * r.val + 1)).1 +
                (cornerPt n (2 * r.val + 1)).2 + n) % 2 = 0 by omega, dif_neg, dif_pos h0c.1, dif_pos h0c.2, fP]
              have := (hbp _ _ h0c.1 h0c.2).1; simp [h0c.2] at this
              have hs := hsb.2.1 r.val r.isLt; unfold skepPart1 at hs; dsimp only at hs
              simp [h0c.2, show ¬ ((cornerPt n (2 * r.val + 1)).1 +
                (cornerPt n (2 * r.val + 1)).2 + n) % 2 = 0 by omega] at hs
              simp only [dite_false]
              rw [Int.toNat_of_nonneg (by linarith)]; exact hs)
            ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), by dsimp; omega, hp⟩
          exact hbm.1
        have hL1 := hgeL fh1 hb1
        have hL2 := hgeL fh2 hb2
        have h1z : (H1 i j (-1) - L).toNat = (H2 i j (-1) - L).toNat := by convert h using 2 <;> simp [H1, H2, hnp]
        have h1e : ((H1 i j (-1) - L).toNat : ℤ) = ((H2 i j (-1) - L).toNat : ℤ) := by exact_mod_cast h1z
        rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith)] at h1e
        linarith)
    funext p
    apply Fin.ext
    have hbot := huniq p.val.1.val p.val.2.val ((p.val.1.val : ℤ) + p.val.2.val - n)
      ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩
    dsimp only [H1, H2] at hbot
    rw [octFromHiveBottom_bottom _ p.property, octFromHiveBottom_bottom _ p.property,
        extDelta_apply _ p.property, extDelta_apply _ p.property] at hbot
    exact_mod_cast hbot
  · -- Surjective (from octFromSkepBottom + isOct_unique_hiveBottom!)
    intro pair hpair
    simp only [skepPairSet, Finset.mem_map, Finset.mem_sigma, Function.Embedding.coeFn_mk] at hpair
    obtain ⟨⟨fP, fM⟩, ⟨hfP, hfM⟩, rfl⟩ := hpair
    obtain ⟨hg0, houter, hdiag⟩ := (Finset.mem_filter.mp hfP).2
    obtain ⟨hsk, hpart1⟩ := (Finset.mem_filter.mp hfM).2
    let gP : DeltaPlus n → ℤ := fun p => ((fP p).val : ℤ)
    let gM : DeltaMinus n → ℤ := fun p => L + ((fM p).val : ℤ)
    let g := mergeSkep n gP gM
    let H := octFromSkepBottom g
    have hH : IsOct n H := octFromSkepBottom_isOct g
    have hgBot_eq : ∀ i j, H i j (if (i + j + n) % 2 = 0 then 0 else -1) = g i j := by
      intro i j; dsimp only [H]; split_ifs
      · exact octFromSkepBottom_zero _ _ _
      · exact octFromSkepBottom_neg_one _ _ _
    have hR : AllRhombi n H := skepBottom_imp_allRhombi hH (by simpa [hgBot_eq] using hsk)
    let hBot (i j : ℕ) := H i j ((i : ℤ) + j - n)
    have hhBot : IsHive n hBot := allRhombi_imp_hiveBottom hH hR
    have hrel := oct_bdry_relations hH
    have hbBot : HasHiveBdry n a b c hBot := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [hBot]; have h00 := hrel.1.1; dsimp only at h00; rw [h00, hgBot_eq]
        simp only [g, mergeSkep, dif_pos (le_refl n), dif_pos (show (n + 0 + n) % 2 = 0 by omega)] at hg0 ⊢
        exact hg0
      · intro r hr
        rw [← (hrel.2.2 r hr).1]
        have : skepPart1 n (fun i j => H i j (if (i + j + n) % 2 = 0 then 0 else -1)) r =
            skepPart1 n g r := by unfold skepPart1; dsimp only; rw [hgBot_eq, hgBot_eq]
        rw [this]; exact hpart1 ⟨r, hr⟩
      · intro r hr
        rw [← (hrel.2.2 r hr).2.1]
        have h2 : skepPart2 n (fun i j => H i j (if (i + j + n) % 2 = 0 then 0 else -1)) r =
            skepPart2 n g r := by unfold skepPart2; dsimp only; rw [hgBot_eq, hgBot_eq]
        rw [h2]
        have h1 := hpart1 ⟨r, hr⟩
        have ho := houter r hr
        unfold skepPart1 at h1; unfold skepPart2; dsimp only at h1 ⊢
        unfold skepOuter at ho; dsimp only at ho
        have hcp2 : (cornerPt n (2 * r + 2)).1 + (cornerPt n (2 * r + 2)).2 ≤ n ∧
            ((cornerPt n (2 * r + 2)).1 + (cornerPt n (2 * r + 2)).2 + n) % 2 = 0 := by
          unfold cornerPt; split_ifs <;> omega
        have hcp0 : (cornerPt n (2 * r)).1 + (cornerPt n (2 * r)).2 ≤ n ∧
            ((cornerPt n (2 * r)).1 + (cornerPt n (2 * r)).2 + n) % 2 = 0 := by
          unfold cornerPt; split_ifs <;> omega
        have heq2 : g (cornerPt n (2 * r + 2)).1 (cornerPt n (2 * r + 2)).2 =
            mergeSkep n gP (fun _ => 0) (cornerPt n (2 * r + 2)).1 (cornerPt n (2 * r + 2)).2 := by
          simp [g, mergeSkep, hcp2.1, hcp2.2]
        have heq0 : g (cornerPt n (2 * r)).1 (cornerPt n (2 * r)).2 =
            mergeSkep n gP (fun _ => 0) (cornerPt n (2 * r)).1 (cornerPt n (2 * r)).2 := by
          simp [g, mergeSkep, hcp0.1, hcp0.2]
        linarith
      · intro r hr
        have hd0 := (hrel.2.1 r hr).1; dsimp only at hd0; rw [hd0, hgBot_eq, hgBot_eq]
        have hd := hdiag r hr
        have h1 : n - 1 - r + (r + 1) ≤ n ∧ (n - 1 - r + (r + 1) + n) % 2 = 0 := by omega
        have h2 : n - r + r ≤ n ∧ (n - r + r + n) % 2 = 0 := by omega
        have e1 : g (n - 1 - r) (r + 1) = mergeSkep n gP (fun _ => 0) (n - 1 - r) (r + 1) := by
          simp [g, mergeSkep, h1.1, h1.2]
        have e2 : g (n - r) r = mergeSkep n gP (fun _ => 0) (n - r) r := by
          simp [g, mergeSkep, h2.1, h2.2]
        linarith
    have hbd := hive_bounds hhBot hbBot hn hac
    let fh : Delta n → Fin (c.card + 1) := fun p =>
      ⟨(hBot p.val.1.val p.val.2.val).toNat, by have := hbd p.val.1.val p.val.2.val p.property; omega⟩
    have hfh_eq : ∀ i j, i + j ≤ n → extDelta n (fun p => ((fh p).val : ℤ)) i j = hBot i j := by
      intro i j hij
      rw [extDelta_apply _ hij]
      dsimp only [fh]
      have := (hbd i j hij).1; omega
    have hfh_mem : fh ∈ hiveSet n a b c := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro i j hij; rw [hfh_eq _ _ (by omega), hfh_eq _ _ (by omega), hfh_eq _ _ (by omega), hfh_eq _ _ (by omega)]; exact hhBot.1 i j hij
      · intro i j hi hij; rw [hfh_eq _ _ (by omega), hfh_eq _ _ (by omega), hfh_eq _ _ (by omega), hfh_eq _ _ (by omega)]; exact hhBot.2.1 i j hi hij
      · intro i j hj hij; rw [hfh_eq _ _ (by omega), hfh_eq _ _ (by omega), hfh_eq _ _ (by omega), hfh_eq _ _ (by omega)]; exact hhBot.2.2 i j hj hij
      · rw [hfh_eq n 0 (by omega)]; exact hbBot.1
      · intro r hr; rw [hfh_eq _ _ (by omega), hfh_eq _ _ (by omega)]; exact hbBot.2.1 r hr
      · intro k hk; rw [hfh_eq _ _ (by omega), hfh_eq _ _ (by omega)]; exact hbBot.2.2.1 k hk
      · intro r hr; rw [hfh_eq _ _ (by omega), hfh_eq _ _ (by omega)]; exact hbBot.2.2.2 r hr
    refine ⟨fh, hfh_mem, ?_⟩
    have huniq := isOct_unique_hiveBottom (octFromHiveBottom_isOct (extDelta n (fun p => ((fh p).val : ℤ)))) hH
      (fun i j hij => by rw [octFromHiveBottom_bottom _ hij, hfh_eq i j hij])
    apply Prod.ext
    · funext p; apply Fin.ext; dsimp only
      have h0 := huniq p.val.1.val p.val.2.val 0 ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩
      simp only [p.property.2, if_true]
      rw [h0]; dsimp only [H]; rw [octFromSkepBottom_zero]
      simp [g, mergeSkep, p.property.1, p.property.2, gP]
      exact Int.toNat_natCast _
    · funext p; apply Fin.ext; dsimp only
      have hm1 := huniq p.val.1.val p.val.2.val (-1)
        ⟨abs_le.mpr ⟨by have := p.property.1; have := p.property.2; omega,
                     by have := p.property.1; have := p.property.2; omega⟩, by omega⟩
      simp only [show ¬ (p.val.1.val + p.val.2.val + n) % 2 = 0 by have := p.property.2; omega, if_false]
      rw [hm1]; dsimp only [H]; rw [octFromSkepBottom_neg_one]
      simp [g, mergeSkep, p.property.1,
        show ¬ (p.val.1.val + p.val.2.val + n) % 2 = 0 by have := p.property.2; omega, gM]
      exact Int.toNat_natCast _

/-- Helper: `plusSet n a b c = plusSet n a' b' c` whenever `a_r + b_r = a'_r + b'_r` for all `r`. -/
private lemma plusSet_congr {n : ℕ} {a b a' b' c : YoungDiagram}
    (hsum : ∀ r, a.rowLen r + b.rowLen r = a'.rowLen r + b'.rowLen r) :
    plusSet n a b c = plusSet n a' b' c := by
  unfold plusSet
  refine Finset.filter_congr fun fP _ => ?_
  have heq : ∀ r, (a.rowLen r : ℤ) + (b.rowLen r : ℤ) = (a'.rowLen r : ℤ) + (b'.rowLen r : ℤ) :=
    fun r => by exact_mod_cast hsum r
  simp only [heq]

/-- Main Theorem H1: Lam-Postnikov-Pylyavskyy lattice inequality `lr a b c ≤ lr (a ⊓ b) (a ⊔ b) c`. -/
theorem proof_H1 : OMA.R_arxiv_2608_03281_R1_H1_R2.H1 := by
  intro a b c
  by_cases h0 : lr a b c = 0
  · rw [h0]; exact Nat.zero_le _
  have hbc : b ≤ c := content_le_of_lr_ne_zero h0
  have hcond : a ≤ c ∧ a.card + b.card = c.card := by
    by_contra hc; simp [lr, hc] at h0
  rcases hcond with ⟨hac, hcard⟩
  have hinf_le : a ⊓ b ≤ c := inf_le_left.trans hac
  have hsum_row : ∀ r, a.rowLen r + b.rowLen r = (a ⊓ b).rowLen r + (a ⊔ b).rowLen r :=
    sum_lattice a b
  have hcard_inf : (a ⊓ b).card + (a ⊔ b).card = c.card := by
    set n := c.card + 2
    have hsup_le : a ⊔ b ≤ c := sup_le hac hbc
    have hca : a.card ≤ c.card + 2 := by omega
    have hcb : b.card ≤ c.card + 2 := by omega
    have hci : (a ⊓ b).card ≤ c.card + 2 := (Finset.card_le_card (cells_subset_iff.mpr hinf_le)).trans (Nat.le_add_right _ _)
    have hcs : (a ⊔ b).card ≤ c.card + 2 := (Finset.card_le_card (cells_subset_iff.mpr hsup_le)).trans (Nat.le_add_right _ _)
    rw [card_eq_sum_rowLen hci, card_eq_sum_rowLen hcs, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun r _ => (hsum_row r).symm]
    rw [Finset.sum_add_distrib, ← card_eq_sum_rowLen hca, ← card_eq_sum_rowLen hcb, hcard]
  set n := c.card + 2
  rw [lr_eq_sum_skepExt hac hcard (by omega : c.card ≤ n),
      lr_eq_sum_skepExt hinf_le hcard_inf (by omega : c.card ≤ n),
      plusSet_congr hsum_row]
  refine Finset.sum_le_sum fun fP hfP => ?_
  let gP : DeltaPlus n → ℤ := fun p => ((fP p).val : ℤ)
  have houter := (Finset.mem_filter.mp hfP).2.2.1
  have hsum_gP : ∀ r : Fin n,
      let p2 := cornerPt n (2 * r.val + 2)
      let p0 := cornerPt n (2 * r.val)
      ∀ (h2 : p2.1 + p2.2 ≤ n) (hp2 : (p2.1 + p2.2 + n) % 2 = 0)
        (h0 : p0.1 + p0.2 ≤ n) (hp0 : (p0.1 + p0.2 + n) % 2 = 0),
        gP ⟨(⟨p2.1, by omega⟩, ⟨p2.2, by omega⟩), h2, hp2⟩ -
        gP ⟨(⟨p0.1, by omega⟩, ⟨p0.2, by omega⟩), h0, hp0⟩ =
        (a.rowLen r.val : ℤ) + (b.rowLen r.val : ℤ) := by
    intro r p2 p0 h2 hp2 h0 hp0
    have ho := houter r.val r.isLt
    unfold skepOuter at ho
    rw [← Nat.cast_add, ← hsum_row r.val, Nat.cast_add] at ho
    change mergeSkep n gP (fun _ => 0) p2.1 p2.2 - mergeSkep n gP (fun _ => 0) p0.1 p0.2 =
      (a.rowLen r.val : ℤ) + (b.rowLen r.val : ℤ) at ho
    simp only [mergeSkep, dif_pos h2, dif_pos hp2, dif_pos h0, dif_pos hp0] at ho
    exact ho
  have hinf_eq : (fun r : Fin n => ((a ⊓ b).rowLen r.val : ℤ)) =
      fun r : Fin n => min (a.rowLen r.val : ℤ) (b.rowLen r.val : ℤ) := by
    funext r
    have hinf (j : ℕ) : j < (a ⊓ b).rowLen r.val ↔ j < a.rowLen r.val ∧ j < b.rowLen r.val := by
      simp only [← mem_iff_lt_rowLen, mem_inf]
    have := hinf ((a ⊓ b).rowLen r.val)
    have := hinf (a.rowLen r.val)
    have := hinf (b.rowLen r.val)
    omega
  have hsup_eq : (fun r : Fin n => ((a ⊔ b).rowLen r.val : ℤ)) =
      fun r : Fin n => max (a.rowLen r.val : ℤ) (b.rowLen r.val : ℤ) := by
    funext r
    have hsup (j : ℕ) : j < (a ⊔ b).rowLen r.val ↔ j < a.rowLen r.val ∨ j < b.rowLen r.val := by
      simp only [← mem_iff_lt_rowLen, mem_sup]
    have := hsup ((a ⊔ b).rowLen r.val)
    have := hsup (a.rowLen r.val)
    have := hsup (b.rowLen r.val)
    omega
  have hsupmod := skepExt_supermod gP (fun r : Fin n => (a.rowLen r.val : ℤ))
    (fun r : Fin n => (b.rowLen r.val : ℤ))
  have hcomm1 : skepExt n gP (fun r : Fin n => (a.rowLen r.val : ℤ)) =
      skepExt n gP (fun r : Fin n => (b.rowLen r.val : ℤ)) :=
    skepExt_comm gP _ _ hsum_gP
  have hcomm2 : skepExt n gP (fun r : Fin n => min (a.rowLen r.val : ℤ) (b.rowLen r.val : ℤ)) =
      skepExt n gP (fun r : Fin n => max (a.rowLen r.val : ℤ) (b.rowLen r.val : ℤ)) :=
    skepExt_comm gP _ _ fun r h2 hp2 h0 hp0 => by
      have := hsum_gP r h2 hp2 h0 hp0; omega
  rw [← hcomm1, ← hcomm2] at hsupmod
  rw [hinf_eq]
  nlinarith

/-- Main Theorem H2: Okounkov averaging inequality for a nested pair `a ≤ b`. -/
theorem proof_H2 : OMA.R_arxiv_2608_03281_R1_H1_R2.H2 := by
  intro a b c u v hab hu hv
  by_cases h0 : lr a b c = 0
  · rw [h0]; exact Nat.zero_le _
  have hbc : b ≤ c := content_le_of_lr_ne_zero h0
  have hcond : a ≤ c ∧ a.card + b.card = c.card := by
    by_contra hc; simp [lr, hc] at h0
  rcases hcond with ⟨hac, hcard⟩
  have hsum_row : ∀ r, a.rowLen r + b.rowLen r = u.rowLen r + v.rowLen r := fun r => by
    rw [hu r, hv r]; omega
  have hu_le_c : u ≤ c := le_of_rows fun r => by
    rw [hu r]; have := row_mono hac r; have := row_mono hbc r; omega
  have hv_le_c : v ≤ c := le_of_rows fun r => by
    rw [hv r]; have := row_mono hac r; have := row_mono hbc r; omega
  have hcard_uv : u.card + v.card = c.card := by
    set n := c.card + 2
    have hca : a.card ≤ c.card + 2 := by omega
    have hcb : b.card ≤ c.card + 2 := by omega
    have hcu : u.card ≤ c.card + 2 := (Finset.card_le_card (cells_subset_iff.mpr hu_le_c)).trans (Nat.le_add_right _ _)
    have hcv : v.card ≤ c.card + 2 := (Finset.card_le_card (cells_subset_iff.mpr hv_le_c)).trans (Nat.le_add_right _ _)
    rw [card_eq_sum_rowLen hcu, card_eq_sum_rowLen hcv, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun r _ => (hsum_row r).symm]
    rw [Finset.sum_add_distrib, ← card_eq_sum_rowLen hca, ← card_eq_sum_rowLen hcb, hcard]
  set n := c.card + 2
  rw [lr_eq_sum_skepExt hac hcard (by omega : c.card ≤ n),
      lr_eq_sum_skepExt hu_le_c hcard_uv (by omega : c.card ≤ n),
      plusSet_congr hsum_row]
  refine Finset.sum_le_sum fun fP hfP => ?_
  let gP : DeltaPlus n → ℤ := fun p => ((fP p).val : ℤ)
  have houter := (Finset.mem_filter.mp hfP).2.2.1
  have hsum_gP : ∀ r : Fin n,
      let p2 := cornerPt n (2 * r.val + 2)
      let p0 := cornerPt n (2 * r.val)
      ∀ (h2 : p2.1 + p2.2 ≤ n) (hp2 : (p2.1 + p2.2 + n) % 2 = 0)
        (h0 : p0.1 + p0.2 ≤ n) (hp0 : (p0.1 + p0.2 + n) % 2 = 0),
        gP ⟨(⟨p2.1, by omega⟩, ⟨p2.2, by omega⟩), h2, hp2⟩ -
        gP ⟨(⟨p0.1, by omega⟩, ⟨p0.2, by omega⟩), h0, hp0⟩ =
        (a.rowLen r.val : ℤ) + (b.rowLen r.val : ℤ) := by
    intro r p2 p0 h2 hp2 h0 hp0
    have ho := houter r.val r.isLt
    unfold skepOuter at ho
    rw [← Nat.cast_add, ← hsum_row r.val, Nat.cast_add] at ho
    change mergeSkep n gP (fun _ => 0) p2.1 p2.2 - mergeSkep n gP (fun _ => 0) p0.1 p0.2 =
      (a.rowLen r.val : ℤ) + (b.rowLen r.val : ℤ) at ho
    simp only [mergeSkep, dif_pos h2, dif_pos hp2, dif_pos h0, dif_pos hp0] at ho
    exact ho
  let fa : Fin n → ℤ := fun r => (a.rowLen r.val : ℤ)
  let fb : Fin n → ℤ := fun r => (b.rowLen r.val : ℤ)
  have hle_ab : ∀ r : Fin n, fa r ≤ fb r := fun r => by
    change (a.rowLen r.val : ℤ) ≤ (b.rowLen r.val : ℤ); exact_mod_cast row_mono hab r.val
  have havg := lLogConcave_avg (skepExt n gP) (skepExt_trans gP) (skepExt_supermod gP)
    (∑ r : Fin n, (fb r - fa r).toNat) fa fb hle_ab le_rfl
  have hu_eq : (fun r : Fin n => (fa r + fb r) / 2) = fun r : Fin n => (u.rowLen r.val : ℤ) := by
    funext r; dsimp only [fa, fb]; rw [hu r.val]; omega
  have hv_eq : (fun r : Fin n => (fa r + fb r + 1) / 2) = fun r : Fin n => (v.rowLen r.val : ℤ) := by
    funext r; dsimp only [fa, fb]; rw [hv r.val]; omega
  rw [hu_eq, hv_eq] at havg
  have hcomm1 : skepExt n gP fa = skepExt n gP fb := skepExt_comm gP fa fb hsum_gP
  have hcomm2 : skepExt n gP (fun r : Fin n => (u.rowLen r.val : ℤ)) =
      skepExt n gP (fun r : Fin n => (v.rowLen r.val : ℤ)) :=
    skepExt_comm gP _ _ fun r h2 hp2 h0 hp0 => by
      have := hsum_gP r h2 hp2 h0 hp0; have := hsum_row r.val; omega
  rw [← hcomm1, ← hcomm2] at havg
  nlinarith

end OMA.Proof_LPP_Skeps

theorem OMA.solution : OMA.R_arxiv_2608_03281_R1_H1_R2.H2 := OMA.Proof_LPP_Skeps.proof_H2
