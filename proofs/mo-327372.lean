import OMAStatements.S_mo_327372
import Mathlib

open OMA.S_mo_327372

private lemma map_commProd_eq_one {G A : Type*} [Group G] [CommGroup A] (α : G →* A)
    (cs : List (G × G)) : α (commProd cs) = 1 := by
  induction cs with
  | nil => simp [commProd]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [commProd, map_mul, map_inv, ih, mul_one]
    rw [mul_comm (α a) (α b), mul_inv_cancel_right, mul_inv_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_327372.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Euler characteristic over Sigma_{h,1}
    intro h g r l
    unfold fibChi; exact ⟨by ring, by ring⟩
  · -- (2) Abelianization kills commutator product independently of h
    intro G A _ _ α cs ts
    refine ⟨map_commProd_eq_one α cs, ?_⟩
    rw [map_mul, map_commProd_eq_one α cs, one_mul, map_list_prod]
  · -- (3) Positivity obstruction when alpha(t_i) = 1 in Z
    intro G _ α cs ts ht
    have heq : α (commProd cs * ts.prod) = (ts.map α).prod := by
      rw [map_mul, map_commProd_eq_one α cs, one_mul, map_list_prod]
    rw [heq]
    have hmap : ∀ (l : List G), (∀ t ∈ l, α t = Multiplicative.ofAdd 1) →
        l.map α = List.replicate l.length (Multiplicative.ofAdd (1 : ℤ)) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons t rest ih =>
        intro hl
        simp only [List.map_cons, List.length_cons, List.replicate_succ]
        rw [hl t (by simp), ih (fun x hx => hl x (by simp [hx]))]
    rw [hmap ts ht]
    have hrep : ∀ n : ℕ, Multiplicative.toAdd
        ((List.replicate n (Multiplicative.ofAdd (1 : ℤ))).prod) = (n : ℤ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [List.replicate_succ, List.prod_cons, toAdd_mul, toAdd_ofAdd, ih]
        push_cast; ring
    exact ⟨hrep ts.length, by rw [hrep ts.length]; exact Int.natCast_nonneg _⟩
