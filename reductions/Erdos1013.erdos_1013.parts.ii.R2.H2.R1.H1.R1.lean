import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R2_H2_R1

namespace OMA.R_Erdos1013_erdos_1013_parts_ii_R2_H2_R1_H1_R1

open Erdos1013 SimpleGraph

private theorem pad {m n k : ℕ} (hm : m ≤ n) (hk : 0 < k)
    (G : SimpleGraph (Fin m)) (hf : G.CliqueFree 3) (hc : G.chromaticNumber = k) :
    ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧ F.chromaticNumber = k := by
  have hmk : k ≤ m := by
    have h := G.chromaticNumber_le_card
    rw [hc, Fintype.card_fin] at h
    exact_mod_cast h
  letI : Nonempty (Fin m) := ⟨⟨0, hk.trans_le hmk⟩⟩
  let e : Fin m ↪ Fin n := Fin.castLEEmb hm
  let f : G →g G.map e := ⟨e, fun h => map_adj_apply.mpr h⟩
  let g : G.map e →g G := by
    refine ⟨Function.invFun e, ?_⟩
    intro x y h
    obtain ⟨u,v,huv,rfl,rfl⟩ := (map_adj e G x y).mp h
    simpa only [Function.leftInverse_invFun e.injective u,
      Function.leftInverse_invFun e.injective v] using huv
  refine ⟨G.map e, cliqueFree_map_iff.mpr hf, ?_⟩
  rw [← hc]
  exact le_antisymm (chromaticNumber_mono_of_hom g) (chromaticNumber_mono_of_hom f)

/-- Propagate a large increment for t steps and telescope. -/
private theorem growth (a : ℕ → ℕ) (k t D : ℕ)
    (h : ∀ i : ℕ, i < t → 2*a (k+i+1) ≤ a (k+i) + a (k+i+2) + D) :
    t*a (k+1) ≤ a (k+t) + t*(a k + t*D) := by
  have step (i : ℕ) (hi : i ≤ t) :
      a (k+1) + a (k+i) ≤ a k + a (k+i+1) + i*D := by
    induction i with
    | zero => simp [add_comm]
    | succ i ih =>
      have hp := ih (by omega)
      have hq := h i hi
      rw [Nat.succ_mul, ← Nat.add_assoc k i 1]
      change 2*a (k+i+1) ≤ a (k+i) + a (k+i+1+1) + D at hq
      omega
  suffices ∀ i : ℕ, i ≤ t → i*a (k+1) ≤ a (k+i) + i*(a k + t*D) from this t le_rfl
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hp := ih (by omega)
    have hq := step i (by omega)
    have hr := Nat.mul_le_mul_right D (show i ≤ t by omega)
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc k i 1]
    omega

/-- Coarse order bound on square scales, weaker than the known O(j² log j)
construction. Keeping the witness also ensures the infimum is attained. -/
def H1 : Prop :=
  ∃ A T : ℕ, ∀ t j : ℕ, T ≤ t → t^2 ≤ j → j ≤ 4*t^2 →
    ∃ m ≤ A*t^5, ∃ G : SimpleGraph (Fin m), G.CliqueFree 3 ∧ G.chromaticNumber = j

/-- One-sided discrete curvature estimate. The increment in minimum order
can drop by at most O(j^(3/2)) in one step. -/
def H2 : Prop :=
  ∃ B T : ℕ, ∀ t j : ℕ, T ≤ t → t^2 ≤ j → j ≤ 4*t^2 →
    2 * h3 (j+1) ≤ h3 j + h3 (j+2) + B*t^3

theorem main : H1 → H2 → OMA.R_Erdos1013_erdos_1013_parts_ii_R2_H2_R1.H1 := by
  rintro ⟨A,S,ha⟩ ⟨B,T,hb⟩
  refine ⟨A+B, (S+T+1)^2, ?_⟩
  rintro k n hk ⟨G,hf,hc⟩
  let t := Nat.sqrt k
  have ht : S+T+1 ≤ t := Nat.le_sqrt'.mpr hk
  have ht0 : 0 < t := by omega
  have lo : t^2 ≤ k := Nat.sqrt_le' k
  have hi : k+t ≤ 4*t^2 := by
    have h : k ≤ t*t+t+t := Nat.sqrt_le_add k
    nlinarith
  obtain ⟨m,hm,F,hF,cF⟩ := ha t (k+t) (by omega) (by omega) hi
  have bound := (h3_le F hF cF).trans hm
  have hg := growth h3 k t (B*t^3) (fun i hi' =>
    hb t (k+i) (by omega) (by omega) (by omega))
  have gap : h3 (k+1) ≤ n + (A+B)*(k*k) := by
    apply Nat.le_of_mul_le_mul_left _ ht0
    calc
      _ ≤ A*t^5 + t*(n + t*(B*t^3)) :=
        hg.trans (Nat.add_le_add bound (Nat.mul_le_mul_left t
          (Nat.add_le_add_right (h3_le G hf hc) _)))
      _ = t*(n + (A+B)*(t^2*t^2)) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨p,_,P,hP,cP⟩ := ha t (k+1) (by omega) (by omega) (by omega)
  let U : Set ℕ := {r | ∃ Q : SimpleGraph (Fin r), Q.CliqueFree 3 ∧ Q.chromaticNumber = ↑(k+1)}
  have hu : sInf U ∈ U := Nat.sInf_mem (show U.Nonempty from ⟨p,P,hP,cP⟩)
  obtain ⟨Q,hQ,cQ⟩ := hu
  exact pad gap (by omega) Q hQ cQ

end OMA.R_Erdos1013_erdos_1013_parts_ii_R2_H2_R1_H1_R1
