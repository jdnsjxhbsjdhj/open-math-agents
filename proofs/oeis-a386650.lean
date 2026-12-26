import OMAStatements.S_oeis_a386650

-- Source: https://oeis.org/A386650
-- Source: https://oeis.org/A214590
open Finset Polynomial OMA.S_oeis_a386650
namespace TriangularRows

private def rows (k : ℕ) (v : Fin 4) :=
  univ.filter (fun x : Fin k → Fin 4 => ∑ i, (x i).val = k * v.val)

private lemma reflect (k : ℕ) (v : Fin 4) :
    (rows k v).card = (rows k v.rev).card := by
  let f (x : Fin k → Fin 4) (i : Fin k) := (x i).rev
  have map (u : Fin 4) (x : Fin k → Fin 4) (hx : x ∈ rows k u) :
      f x ∈ rows k u.rev := by
    have h := (mem_filter.mp hx).2
    have pair (i : Fin k) : (f x i).val + (x i).val = 3 := by
      unfold f
      rw [Fin.val_rev]
      omega
    have s := sum_congr (s₁:=univ) rfl (fun i _ => pair i)
    rw [sum_add_distrib, h, sum_const, card_univ,Fintype.card_fin,smul_eq_mul] at s
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have hv : u.rev.val + u.val = 3 := by rw [Fin.val_rev]; omega
    nlinarith
  exact card_nbij' f f (map v) (by intro x hx; simpa using map v.rev x hx)
    (fun x _ => by simp [f]) (fun x _ => by simp [f])

private lemma emptyRow (k : ℕ) : (rows k 0).card = 1 := by
  have eq : rows k 0 = {fun _ => 0} := by
    ext x
    simp [rows, funext_iff]
  rw [eq,card_singleton]

private lemma central (k : ℕ) : (rows k 1).card = quadrinomial k := by
  have p : (1+X+X^2+X^3 : ℕ[X]) ^ k =
      ∑ x : Fin k → Fin 4, X ^ (∑ i, (x i).val) := by
    simpa only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 by decide,
      show (3 : Fin 4).val = 3 by decide, pow_zero, pow_one, prod_const,
      card_univ,Fintype.card_fin,prod_pow_eq_pow_sum] using
        Fintype.prod_sum (fun (_:Fin k) (j:Fin 4) => (X:ℕ[X])^j.val)
  rw [quadrinomial,p,finsetSum_coeff]
  simp [rows,coeff_X_pow,eq_comm]

end TriangularRows

open TriangularRows in
theorem OMA.solution : type_of% @OMA.S_oeis_a386650.main := by
  intro n hn
  let z : Fin n := ⟨0,hn⟩
  let head (T : (k : Fin n) → Fin (k.val+1) → Fin 4) := T z 0
  have parts : A214590 n = ∑ v : Fin 4, ∏ k : Fin n, (rows (k.val+1) v).card := by
    unfold A214590
    rw [card_eq_sum_card_fiberwise (f:=head) (t:=univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro v _
    rw [← Fintype.card_piFinset (fun k : Fin n => rows (k.val+1) v)]
    congr 1
    ext T
    rw [Fintype.mem_piFinset]
    simp only [mem_filter,mem_univ,true_and,rows]
    have one : ∑ i : Fin (z.val+1), (T z i).val = (head T).val := by
      change (∑ i : Fin 1, (T z i).val) = _
      rw [Fin.sum_univ_one]
    constructor
    · rintro ⟨h,rfl⟩ k
      have e := h k z
      rw [one,show z.val+1 = 1 from rfl, one_mul] at e
      exact e
    · intro h
      refine ⟨fun i j => by rw [h i,h j]; ring, Fin.ext ?_⟩
      rw [← one,h z,show z.val+1 = 1 from rfl,one_mul]
  have prod1 : (∏ k : Fin n, (rows (k.val+1) 1).card) = a n := by
    unfold a
    rw [prod_range_succ', ← Fin.prod_univ_eq_prod_range (fun k => quadrinomial (k+1))]
    simp [central,show quadrinomial 0 = 1 by simp [quadrinomial]]
  have flip (v : Fin 4) : (∏ k : Fin n, (rows (k.val+1) v).card) =
      ∏ k : Fin n, (rows (k.val+1) v.rev).card := prod_congr rfl fun _ _ => reflect _ _
  rw [parts,Fin.sum_univ_four,flip 2,flip 3,show (2 : Fin 4).rev = 1 by decide,
      show (3 : Fin 4).rev = 0 by decide,prod1]
  simp only [emptyRow,prod_const_one]
  omega
