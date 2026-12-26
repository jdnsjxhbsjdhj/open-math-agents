import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1

/-!
# Reducing the full rank drop to a search over sections

Suppose the 47 input products span a space L containing the target T.
Keep 31 products whose images span L modulo T, padding if necessary.
For the other 16 slots choose only the left factors. Each such factor
gives a linear space of right factors whose products lie in M, the sum
of T and the span of the retained products. The section test asks
whether all these products together with the retained ones span M.

The resulting search uses (2 * 31 + 16) * 16 = 1248 rational entries.
The equivalence is exact even when the 47 products are dependent.
The proof works directly with the pivot subtraction from the parent.
-/

namespace OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1

/-- Compression in a quotient and extraction from the resulting sections. -/
def H1 : Prop :=
  ∀ (V X Y : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (P : X → Y → V) (T : Submodule ℚ V), Module.finrank ℚ T = 16 →
    ((∃ u : Fin 47 → X, ∃ v : Fin 47 → Y,
      T ≤ Submodule.span ℚ (Set.range fun i => P (u i) (v i))) ↔
    (∃ a : Fin 31 → X, ∃ b : Fin 31 → Y, ∃ l : Fin 16 → X,
      let G := Set.range fun i => P (a i) (b i)
      let M := Submodule.span ℚ G ⊔ T
      M ≤ Submodule.span ℚ (G ∪ {m | m ∈ M ∧ ∃ j y, m = P (l j) y})))

/-- Find the two sets of inputs passing the section test. The target
slices are indexed by the output column followed by the output row. -/
def H2 : Prop :=
  ∃ a b : Fin 31 → Fin 4 × Fin 4 → ℚ, ∃ l : Fin 16 → Fin 4 × Fin 4 → ℚ,
    let G := Set.range fun i => Matrix.vecMulVec (a i) (b i)
    let T := Submodule.span ℚ (Set.range fun k : Fin 4 × Fin 4 =>
      Matrix.of fun p q : Fin 4 × Fin 4 =>
        if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1 : ℚ) else 0)
    let M := Submodule.span ℚ G ⊔ T
    M ≤ Submodule.span ℚ (G ∪ {m | m ∈ M ∧ ∃ j v, m = Matrix.vecMulVec (l j) v})

/-- Rank-nullity restricted to the span of the input columns. Flattening
does not change dimension. The loss is full exactly when every element
killed by D was already in the span. -/
theorem full_drop_iff {V I : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] [Fintype I]
    (e : V ≃ₗ[ℚ] (I → ℚ)) (D : V →ₗ[ℚ] (I → ℚ))
    (T : Submodule ℚ V) (kerD : D.ker = T) (dim : Module.finrank ℚ T = 16)
    (x : Fin 47 → V) :
    ((Matrix.of fun p i => e (x i) p).rank =
      (Matrix.of fun p i => D (x i) p).rank + 16 ↔
      T ≤ Submodule.span ℚ (Set.range x)) := by
  let S := Submodule.span ℚ (Set.range x)
  have rn := (D.comp S.subtype).finrank_range_add_finrank_ker
  rw [← Submodule.finrank_map_subtype_eq S, LinearMap.ker_comp,
    Submodule.map_comap_eq, Submodule.range_subtype, kerD, LinearMap.range_comp,
    Submodule.range_subtype] at rn
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  change Module.finrank ℚ (Submodule.span ℚ (Set.range (e.toLinearMap ∘ x))) =
    Module.finrank ℚ (Submodule.span ℚ (Set.range (D ∘ x))) + 16 ↔ T ≤ S
  rw [Set.range_comp, Set.range_comp, ← Submodule.map_span, ← Submodule.map_span,
    e.finrank_map_eq]
  change Module.finrank ℚ S = Module.finrank ℚ (S.map D) + 16 ↔ T ≤ S
  constructor
  · intro ranks
    have d : Module.finrank ℚ ↥(S ⊓ T) = Module.finrank ℚ T :=
      (Nat.add_left_cancel (rn.trans ranks)).trans dim.symm
    exact inf_eq_right.mp (Submodule.eq_of_le_of_finrank_eq inf_le_right d)
  · intro contains
    rw [inf_eq_right.mpr contains, dim] at rn
    exact rn.symm

theorem search_iff (split : H1) :
    H2 ↔ OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1.H2 := by
  let t (k : Fin 4 × Fin 4) := Matrix.of fun p q : Fin 4 × Fin 4 =>
    if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1 : ℚ) else 0
  let T := Submodule.span ℚ (Set.range t)
  have ind : LinearIndependent ℚ t := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw k
    have e := congrArg (fun m : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ =>
      m (k.2,0) (0,k.1)) hw
    simpa [t, Matrix.sum_apply, Matrix.smul_apply, Prod.ext_iff, mul_ite, eq_comm,
      Fintype.sum_prod_type, ite_and] using e
  have dim : Module.finrank ℚ T = 16 :=
    (finrank_span_eq_card ind).trans (by decide)
  have test := split _ _ _ Matrix.vecMulVec T dim
  change (∃ a b : Fin 31 → Fin 4 × Fin 4 → ℚ, ∃ l : Fin 16 → Fin 4 × Fin 4 → ℚ,
    let G := Set.range fun i => Matrix.vecMulVec (a i) (b i)
    let M := Submodule.span ℚ G ⊔ T
    M ≤ Submodule.span ℚ (G ∪ {m | m ∈ M ∧ ∃ j v, m = Matrix.vecMulVec (l j) v})) ↔ _
  rw [← test]
  let e : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ ≃ₗ[ℚ]
      ((Fin 4 × Fin 4) × (Fin 4 × Fin 4) → ℚ) :=
    { toFun := fun m p => m p.1 p.2
      invFun := fun w => Matrix.of fun p q => w (p,q)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let D : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ →ₗ[ℚ]
      ((Fin 4 × Fin 4) × (Fin 4 × Fin 4) → ℚ) :=
    { toFun := fun m p => m p.1 p.2 -
        if p.1.2 = p.2.1 then m (p.1.1,0) (0,p.2.2) else 0
      map_add' := by
        intro x y
        funext p
        by_cases h : p.1.2 = p.2.1 <;> simp [h, sub_add_sub_comm]
      map_smul' := by
        intro r x
        funext p
        by_cases h : p.1.2 = p.2.1 <;> simp [h, mul_sub] }
  have kerD : D.ker = T := by
    apply le_antisymm
    · intro m hm
      apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
      refine ⟨fun k => m (k.2,0) (0,k.1), ?_⟩
      ext ⟨a,b⟩ ⟨c,d⟩
      have z := congrFun (LinearMap.mem_ker.mp hm) ((a,b),(c,d))
      change m (a,b) (c,d) - (if b = c then m (a,0) (0,d) else 0) = 0 at z
      by_cases h : b = c <;>
        simpa [t, Matrix.sum_apply, h, Fintype.sum_prod_type, mul_ite, ite_and] using
          (sub_eq_zero.mp z).symm
    · apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      apply LinearMap.mem_ker.mpr
      funext p
      by_cases h : p.1.2 = p.2.1 <;> simp [D, t, h]
  have drop := full_drop_iff e D T kerD dim
  constructor
  · rintro ⟨u,v,cover⟩
    refine ⟨fun r a b => u r (a,b), fun r a b => v r (a,b), ?_⟩
    exact (drop (fun i => Matrix.vecMulVec (u i) (v i))).mpr cover
  · rintro ⟨u,v,ranks⟩
    refine ⟨fun r p => u r p.1 p.2, fun r p => v r p.1 p.2, ?_⟩
    exact (drop (fun i => Matrix.vecMulVec (fun p => u i p.1 p.2)
      (fun p => v i p.1 p.2))).mp ranks

theorem main : H1 → H2 → OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1.H2 :=
  fun split => (search_iff split).mp

end OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1
