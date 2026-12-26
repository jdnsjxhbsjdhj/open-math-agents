import OMAStatements.S_mo_139291

/-!
Source: https://mathoverflow.net/questions/139291
Credit: @Don Shanil, @Kay0k1

Euler-characteristic accounting and exact obstructions for Gabai sutured
manifold hierarchies terminating in a product torus T^2 x I.

Each sutured manifold records (chi_Rp, chi_Rm) = (chi(R_+), chi(R_-)) and each
decomposition step along a compact surface S with Euler characteristic chi_S
adds chi_S to both R_+ and R_- (since the two copies of S are attached to R'_+
and R'_- respectively, while annular suture cuts contribute chi = 0).

Proved:
1. Balance invariance: every sutured decomposition step preserves the
   difference chi(R_+) - chi(R_-).
2. Exact termination identity: if a hierarchy of length k starts at (rp, rm)
   and terminates at T^2 x I (where chi(R_+) = chi(R_-) = 0), then rp = rm and
   sum_i chi(S_i) = -rp.
3. Disc-decomposition rigidity: if every decomposing surface in a hierarchy
   ending at T^2 x I is a disc (chi = 1), then the length k is uniquely
   determined as (k : Z) = -rp (in particular rp <= 0).
4. Torus-boundary obstruction: if chi(partial M) = rp + rm = 0 and the
   hierarchy ends at T^2 x I, then rp = 0, rm = 0, and sum_i chi(S_i) = 0.

Scope caveat: This proves the exact Euler-characteristic invariants and
necessary obstructions of sutured manifold hierarchies terminating at T^2 x I;
it does NOT prove the converse of Gabai's hyperbolization theorem or construct
geometric taut decompositions.
-/

open OMA.S_mo_139291

private lemma runHierarchy_eq (m : SuturedChi) (steps : List ℤ) :
    (runHierarchy m steps).rp = m.rp + steps.sum ∧
    (runHierarchy m steps).rm = m.rm + steps.sum := by
  induction steps generalizing m with
  | nil => simp [runHierarchy]
  | cons χS rest ih =>
    have ⟨h1, h2⟩ := ih (decomposeStep m χS)
    simp only [runHierarchy, decomposeStep, List.sum_cons] at h1 h2 ⊢
    exact ⟨by omega, by omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_139291.main := by
  refine ⟨?_, runHierarchy_eq, ?_, ?_, ?_⟩
  · intro m steps
    have ⟨h1, h2⟩ := runHierarchy_eq m steps
    omega
  · intro m steps hterm
    have ⟨h1, h2⟩ := runHierarchy_eq m steps
    rw [hterm] at h1 h2
    simp only [torusProdChi] at h1 h2
    exact ⟨by omega, by omega⟩
  · intro m steps hterm hdiscs
    have ⟨h1, h2⟩ := runHierarchy_eq m steps
    rw [hterm] at h1 h2
    simp only [torusProdChi] at h1 h2
    have hsum : steps.sum = (steps.length : ℤ) := by
      clear h1 h2 hterm
      induction steps with
      | nil => simp
      | cons s rest ih =>
        have hs : s = 1 := hdiscs s (by simp)
        have hrest : ∀ x ∈ rest, x = 1 := fun x hx => hdiscs x (by simp [hx])
        simp [hs, ih hrest]
        omega
    rw [hsum] at h1
    exact ⟨by omega, by omega⟩
  · intro m steps htorus hterm
    have ⟨h1, h2⟩ := runHierarchy_eq m steps
    rw [hterm] at h1 h2
    simp only [torusProdChi] at h1 h2
    exact ⟨by omega, by omega, by omega⟩
