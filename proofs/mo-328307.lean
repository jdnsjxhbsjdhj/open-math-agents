import OMAStatements.S_mo_328307
import Mathlib

open OMA.S_mo_328307

theorem OMA.solution : type_of% @OMA.S_mo_328307.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G T _ _ ⟨t0⟩ hfree
    refine ⟨?_, ?_, ?_⟩
    · intro g1 g2 heq
      have h1 : g1 • t0 = g2 • t0 := congrFun (congrArg DFunLike.coe heq) t0
      have h2 : (g2⁻¹ * g1) • t0 = t0 := by
        rw [mul_smul, h1, inv_smul_smul]
      exact (eq_of_inv_mul_eq_one (hfree (g2⁻¹ * g1) t0 h2)).symm
    · intro g t
      apply Quotient.sound
      exact ⟨g, rfl⟩
    · intro t1 t2 hq
      obtain ⟨g, hg⟩ : MulAction.orbitRel G T t1 t2 := Quotient.exact hq
      dsimp only at hg
      refine ⟨g⁻¹, by dsimp only; rw [← hg, inv_smul_smul], ?_⟩
      intro g' hg'
      have h : (g' * g) • t2 = t2 := by
        rw [mul_smul, hg, hg']
      exact eq_inv_of_mul_eq_one_left (hfree (g' * g) t2 h)
  · intro M1 M2 M3 S1 S2 S3 _ _ _ _ _ _ rho1 rho2 rho3 glueM glueS hcomm
    refine ⟨inferInstance, inferInstance, inferInstance, fun a b ha hb => ?_⟩
    change rho3 (glueM (a, b)) = 1
    have h := congrArg (fun φ => φ (a, b)) hcomm
    change rho3 (glueM (a, b)) = glueS (rho2 a, rho1 b) at h
    rw [h, show rho2 a = 1 from ha, show rho1 b = 1 from hb]
    exact map_one glueS
  · intro A B hA hB
    let idxA : Fin 4 → Fin 6 := ![0, 1, 3, 4]
    let idxB : Fin 2 → Fin 6 := ![2, 5]
    have hA_ent : ∀ (p q : Fin 4),
        (A.transpose * stdJ 2 * A) p q = stdJ 2 p q := fun p q => by rw [hA]
    have hB_ent : ∀ (p q : Fin 2),
        (B.transpose * stdJ 1 * B) p q = stdJ 1 p q := fun p q => by rw [hB]
    have hJ2 : ∀ (p q : Fin 4), stdJ 2 p q = stdJ 3 (idxA p) (idxA q) := by
      intro p q; fin_cases p <;> fin_cases q <;> decide
    have hJ1 : ∀ (p q : Fin 2), stdJ 1 p q = stdJ 3 (idxB p) (idxB q) := by
      intro p q; fin_cases p <;> fin_cases q <;> decide
    have hJcross1 : ∀ (p : Fin 4) (q : Fin 2), stdJ 3 (idxA p) (idxB q) = 0 := by decide
    have hJcross2 : ∀ (p : Fin 2) (q : Fin 4), stdJ 3 (idxB p) (idxA q) = 0 := by decide
    have hMA : ∀ (r : Fin 4) (q : Fin 4), sympGlue A B (idxA r) (idxA q) = A r q := by
      intro r q; fin_cases r <;> fin_cases q <;> rfl
    have hMB : ∀ (r : Fin 2) (q : Fin 2), sympGlue A B (idxB r) (idxB q) = B r q := by
      intro r q; fin_cases r <;> fin_cases q <;> rfl
    have hMAB : ∀ (r : Fin 4) (q : Fin 2), sympGlue A B (idxA r) (idxB q) = 0 := by
      intro r q; fin_cases r <;> fin_cases q <;> rfl
    have hMBA : ∀ (r : Fin 2) (q : Fin 4), sympGlue A B (idxB r) (idxA q) = 0 := by
      intro r q; fin_cases r <;> fin_cases q <;> rfl
    have hsum6 : ∀ (f : Fin 6 → ℤ),
        (∑ k : Fin 6, f k) = (∑ r : Fin 4, f (idxA r)) + (∑ r : Fin 2, f (idxB r)) := by
      intro f
      simp only [Fin.sum_univ_six, Fin.sum_univ_four, Fin.sum_univ_two, idxA, idxB,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hent : ∀ (i j : Fin 6), ((sympGlue A B).transpose * stdJ 3 * sympGlue A B) i j =
        ∑ r : Fin 6, ∑ s : Fin 6, sympGlue A B r i * stdJ 3 r s * sympGlue A B s j := by
      intro i j
      rw [Matrix.mul_apply]
      calc ∑ s : Fin 6, ((sympGlue A B).transpose * stdJ 3) i s * sympGlue A B s j
          = ∑ s : Fin 6, (∑ r : Fin 6, sympGlue A B r i * stdJ 3 r s) * sympGlue A B s j := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Matrix.mul_apply]; rfl
        _ = ∑ s : Fin 6, ∑ r : Fin 6, sympGlue A B r i * stdJ 3 r s * sympGlue A B s j :=
              Finset.sum_congr rfl fun s _ => Finset.sum_mul _ _ _
        _ = ∑ r : Fin 6, ∑ s : Fin 6, sympGlue A B r i * stdJ 3 r s * sympGlue A B s j :=
              Finset.sum_comm
    have hentA : ∀ (p q : Fin 4), (A.transpose * stdJ 2 * A) p q =
        ∑ r : Fin 4, ∑ s : Fin 4, A r p * stdJ 2 r s * A s q := by
      intro p q
      rw [Matrix.mul_apply]
      calc ∑ s : Fin 4, (A.transpose * stdJ 2) p s * A s q
          = ∑ s : Fin 4, (∑ r : Fin 4, A r p * stdJ 2 r s) * A s q := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Matrix.mul_apply]; rfl
        _ = ∑ s : Fin 4, ∑ r : Fin 4, A r p * stdJ 2 r s * A s q :=
              Finset.sum_congr rfl fun s _ => Finset.sum_mul _ _ _
        _ = ∑ r : Fin 4, ∑ s : Fin 4, A r p * stdJ 2 r s * A s q :=
              Finset.sum_comm
    have hentB : ∀ (p q : Fin 2), (B.transpose * stdJ 1 * B) p q =
        ∑ r : Fin 2, ∑ s : Fin 2, B r p * stdJ 1 r s * B s q := by
      intro p q
      rw [Matrix.mul_apply]
      calc ∑ s : Fin 2, (B.transpose * stdJ 1) p s * B s q
          = ∑ s : Fin 2, (∑ r : Fin 2, B r p * stdJ 1 r s) * B s q := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Matrix.mul_apply]; rfl
        _ = ∑ s : Fin 2, ∑ r : Fin 2, B r p * stdJ 1 r s * B s q :=
              Finset.sum_congr rfl fun s _ => Finset.sum_mul _ _ _
        _ = ∑ r : Fin 2, ∑ s : Fin 2, B r p * stdJ 1 r s * B s q :=
              Finset.sum_comm
    have hcaseAA : ∀ p q : Fin 4,
        ((sympGlue A B).transpose * stdJ 3 * sympGlue A B) (idxA p) (idxA q) = stdJ 3 (idxA p) (idxA q) := by
      intro p q
      rw [hent, hsum6]
      simp only [hsum6, hMA, hMBA, hJcross1, ← hJ2, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      rw [← hentA p q, hA_ent p q]
    have hcaseBB : ∀ p q : Fin 2,
        ((sympGlue A B).transpose * stdJ 3 * sympGlue A B) (idxB p) (idxB q) = stdJ 3 (idxB p) (idxB q) := by
      intro p q
      rw [hent, hsum6]
      simp only [hsum6, hMB, hMAB, hJcross2, ← hJ1, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add]
      rw [← hentB p q, hB_ent p q]
    have hcaseAB : ∀ (p : Fin 4) (q : Fin 2),
        ((sympGlue A B).transpose * stdJ 3 * sympGlue A B) (idxA p) (idxB q) = stdJ 3 (idxA p) (idxB q) := by
      intro p q
      rw [hent, hsum6]
      simp [hsum6, hMA, hMB, hMAB, hMBA, hJcross1]
    have hcaseBA : ∀ (p : Fin 2) (q : Fin 4),
        ((sympGlue A B).transpose * stdJ 3 * sympGlue A B) (idxB p) (idxA q) = stdJ 3 (idxB p) (idxA q) := by
      intro p q
      rw [hent, hsum6]
      simp [hsum6, hMA, hMB, hMAB, hMBA, hJcross2]
    let splitIdx : Fin 6 → Fin 4 ⊕ Fin 2 := ![.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inr 1]
    have hback : ∀ i : Fin 6, (match splitIdx i with | .inl p => idxA p | .inr p => idxB p) = i := by
      decide
    ext i j
    rw [← hback i, ← hback j]
    cases splitIdx i <;> cases splitIdx j
    · exact hcaseAA _ _
    · exact hcaseAB _ _
    · exact hcaseBA _ _
    · exact hcaseBB _ _
