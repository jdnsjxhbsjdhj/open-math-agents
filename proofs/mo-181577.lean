import OMAStatements.S_mo_181577
import Mathlib

open Nat Finset Function Set Fin Fintype Polynomial
namespace OMA.P_mo_181577

open Polynomial

theorem wt_cons {F : Type} [Field F] [DecidableEq F] {n : ℕ} (a : F) (y : Fin n → F) :
    hammingNorm (cons a y : Fin (n + 1) → F) = (if a = 0 then 0 else 1) + hammingNorm y := by
  simp only [hammingNorm, card_filter, sum_univ_succ, cons_zero, cons_succ]
  by_cases ha : a = 0 <;> simp [ha]

theorem Ncount {F : Type} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) : ∀ i : ℕ,
    (univ.filter (fun x : Fin n → F => hammingNorm x = i)).card
      = n.choose i * (card F - 1) ^ i := by
  induction n with
  | zero =>
    intro i
    have h0 : ∀ x : Fin 0 → F, hammingNorm x = 0 := fun x => by
      rw [Subsingleton.elim x 0]; exact hammingNorm_zero
    cases i with
    | zero => simp [h0]
    | succ j => simp [h0]
  | succ n ih =>
    intro i
    rw [card_filter, ← (consEquiv (fun _ => F)).sum_comp, sum_prod_type]
    simp only [consEquiv, Equiv.coe_fn_mk, wt_cons]
    rw [← add_sum_erase _ _ (mem_univ (0 : F))]
    have hrest : ∀ a ∈ (univ : Finset F).erase 0,
        (∑ y : Fin n → F, if ((if a = 0 then 0 else 1) + hammingNorm y = i) then 1 else 0)
          = (univ.filter (fun y : Fin n → F => 1 + hammingNorm y = i)).card := by
      intro a ha
      rw [mem_erase] at ha
      rw [card_filter]
      simp [ha.1]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, card_erase_of_mem (mem_univ _),
      Finset.card_univ]
    simp only [if_true, zero_add, smul_eq_mul]
    rw [← card_filter, ih i]
    cases i with
    | zero =>
      have : (univ.filter (fun y : Fin n → F => 1 + hammingNorm y = 0)) = ∅ := by
        ext y; simp
      rw [this]; simp
    | succ j =>
      have : (univ.filter (fun y : Fin n → F => 1 + hammingNorm y = j + 1))
          = univ.filter (fun y : Fin n → F => hammingNorm y = j) := by
        ext y; simp; omega
      rw [this, ih j, choose_succ_succ', pow_succ]
      ring

theorem sphere {F : Type} [Field F] [Fintype F] [DecidableEq F] (n i : ℕ) (c : Fin n → F) :
    (univ.filter (fun r : Fin n → F => hammingDist c r = i)).card
      = n.choose i * (card F - 1) ^ i := by
  rw [← Ncount n i, card_filter, card_filter]
  simp only [hammingDist_eq_hammingNorm]
  exact Equiv.sum_comp (Equiv.addLeft (-c)) (fun x => if hammingNorm x = i then 1 else 0)

theorem ball {F : Type} [Field F] [Fintype F] [DecidableEq F] (n e : ℕ) (c : Fin n → F) :
    (univ.filter (fun r : Fin n → F => hammingDist c r ≤ e)).card
      = ∑ i ∈ Finset.range (e + 1), n.choose i * (card F - 1) ^ i := by
  simp_rw [← sphere n _ c, card_filter]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_ite_eq]
  simp

theorem RS_card {F : Type} [Field F] [Fintype F] [DecidableEq F] (n k : ℕ) (α : Fin n → F)
    (hα : Injective α) (hk : k + 1 ≤ n) :
    (OMA.S_mo_181577.RS n k α).ncard = card F ^ (k + 1) := by
  let ev : degreeLT F (k + 1) → (Fin n → F) := fun p i => p.1.eval (α i)
  have hR : OMA.S_mo_181577.RS n k α = Set.range ev := by
    ext c
    simp only [OMA.S_mo_181577.RS, mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨p, hp, hc⟩
      exact ⟨⟨p, mem_degreeLT.mpr hp⟩, funext fun i => (hc i).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, mem_degreeLT.mp p.2, fun i => rfl⟩
  have hinj : Injective ev := by
    intro p q hpq
    apply Subtype.ext
    rw [← sub_eq_zero]
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hα
    · intro i
      have := congrFun hpq i
      simp only [ev] at this
      simp [this]
    · have h1 : (p.1 - q.1).degree < ((k + 1 : ℕ) : WithBot ℕ) :=
        mem_degreeLT.mp (Submodule.sub_mem _ p.2 q.2)
      simp only [Fintype.card_fin]
      by_cases h0 : p.1 - q.1 = 0
      · rw [h0]; simp; omega
      · rw [degree_eq_natDegree h0] at h1
        have : (p.1 - q.1).natDegree < k + 1 := by exact_mod_cast h1
        omega
  rw [hR, ncard_range_of_injective hinj, card_congr (degreeLTEquiv F (k + 1)).toEquiv]
  simp

end OMA.P_mo_181577

open OMA.P_mo_181577 in
theorem OMA.solution : type_of% @OMA.S_mo_181577.main := by
  intro F _ _ _ n k e α hα hk
  classical
  have key : ∀ P : (Fin n → F) → (Fin n → F) → Prop, ∀ [∀ c r, Decidable (P c r)],
      ∀ K : ℕ, (∀ c, (univ.filter (fun r => P c r)).card = K) →
      (∑ r : Fin n → F, ((ncard {c : Fin n → F | c ∈ OMA.S_mo_181577.RS n k α ∧ P c r} : ℕ) : ℚ))
        = (card F : ℚ) ^ (k + 1) * K := by
    intro P _ K hK
    have h1 : ∀ r, ({c : Fin n → F | c ∈ OMA.S_mo_181577.RS n k α ∧ P c r}).ncard
        = (univ.filter (fun c => c ∈ OMA.S_mo_181577.RS n k α ∧ P c r)).card := by
      intro r
      rw [← ncard_coe_finset]
      congr 1
      ext c; simp
    simp_rw [h1, card_filter]
    push_cast
    rw [sum_comm]
    have h2 : ∀ c : Fin n → F, (∑ r : Fin n → F,
        (if c ∈ OMA.S_mo_181577.RS n k α ∧ P c r then (1 : ℚ) else 0))
        = (if c ∈ OMA.S_mo_181577.RS n k α then (1 : ℚ) else 0) * K := by
      intro c
      by_cases hc : c ∈ OMA.S_mo_181577.RS n k α
      · simp only [hc, true_and, if_true, one_mul]
        rw [← hK c, card_filter]
        push_cast; rfl
      · simp [hc]
    simp_rw [h2]
    rw [← sum_mul]
    congr 1
    have h3 : (univ.filter (fun c => c ∈ OMA.S_mo_181577.RS n k α)).card
        = card F ^ (k + 1) := by
      rw [← RS_card n k α hα hk, ← ncard_coe_finset]
      congr 1; ext; simp
    rw [sum_boole, h3]
    push_cast; rfl
  have hq : 1 ≤ card F := card_pos
  have hcast : ∀ i : ℕ, (((card F - 1) ^ i : ℕ) : ℚ) = ((card F : ℚ) - 1) ^ i := by
    intro i; push_cast [cast_sub hq]; rfl
  constructor
  · rw [key (fun c r => hammingDist c r ≤ e) _ (ball n e)]
    push_cast [cast_sub hq]
    rfl
  · rw [key (fun c r => hammingDist c r = e) _ (sphere n e)]
    push_cast [cast_sub hq]
    rfl
