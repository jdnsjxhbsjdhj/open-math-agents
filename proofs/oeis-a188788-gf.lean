import OMAStatements.S_oeis_a188788_gf
import Mathlib

open OMA.S_oeis_a188788_gf Finset Fin PowerSeries
noncomputable section
abbrev E := Fin 4 → ℤ
abbrev T (x : Fin 4 → E) := partialSum x
def L (x : Fin 4 → E) : E := univ.sup' univ_nonempty (-T x)
def H (x : Fin 4 → E) : E := univ.sup' univ_nonempty (T x + 1)
def Q := Fintype.piFinset fun _ : Fin 4 => {e ∈ Fintype.piFinset fun _ : Fin 4 => Icc (-1 : ℤ) 1 | ∑ i, (e i).natAbs = 1}
def F (n : ℕ) (x : Fin 4 → E) := if (T x).Injective then #(Icc (L x) (n - H x)) else 0
def K (x : Fin 4 → E) := x 0 0 + 2 * x 0 1 + 3 * x 0 2 + 4 * x 0 3
theorem key (n : ℕ) : a n = ∑ x ∈ Q, F n x := by
  unfold F
  have M x (p : E) : p ∈ Icc (L x) (n - H x) ↔ ∀ k i, 0 ≤ p i + T x k i ∧ p i + T x k i < n := by
    rw [mem_Icc, le_sub_comm, L, H, sup'_le_iff, sup'_le_iff]
    simp [Pi.le_def, ← forall_and]
    grind
  rw [a, ← sum_filter, ← card_sigma, ← Nat.card_eq_finsetCard]
  have g (w : Fin 5 → Fin 4 → Fin n) k i : T (fun k i => (w k.succ i - w k.castSucc i : ℤ)) k i = w k i - w 0 i :=
    k.induction (by simp) fun k h => by simp [T, partialSum_succ, h]
  refine Nat.card_congr (.ofBijective (fun w => ⟨⟨fun k i => w.1 k.succ i - w.1 k.castSucc i, fun i => w.1 0 i⟩, ?_⟩) ⟨?_, ?_⟩)
  · have ⟨w, h, h'⟩ := w
    simp only [mem_sigma, M, g, Q, mem_filter, Fintype.mem_piFinset]
    refine ⟨⟨fun k => ⟨fun i => ?_, ?_⟩, fun j k e => h ?_⟩, by simp⟩
    · have := single_le_sum (f := fun i => ((w k.castSucc i : ℤ) - w k.succ i).natAbs) (by simp) (mem_univ i)
      have := h' k
      simp only [GridAdj] at this
      grind
    · rw [← h' k]; exact sum_congr rfl fun _ _ => by omega
    · ext i; have := congr($e i); rw [g, g] at this; omega
  · intro v w h
    simp only [Subtype.mk.injEq, Sigma.mk.injEq, heq_eq_eq] at h
    ext k i; have := g v.1 k i; have := g w.1 k i; have : (v.1 0 i : ℤ) = w.1 0 i := congr($(h.2) i)
    rw [h.1] at *; omega
  · rintro ⟨⟨x, p⟩, h⟩
    simp only [mem_sigma, M, Q, mem_filter, Fintype.mem_piFinset] at h
    have ⟨⟨h1, h2⟩, h⟩ := h
    have c k i := Int.toNat_of_nonneg (h k i).1
    refine ⟨⟨fun k i => ⟨(p i + T x k i).toNat, by have := h k i; omega⟩, fun j k e => h2 ?_, fun k => ?_⟩, ?_⟩
    · ext i; have := congr(($e i : ℤ)); simp only [c] at this; omega
    · simp only [GridAdj, c, ← (h1 k).2]; exact sum_congr rfl fun _ _ => by simp [T, partialSum_succ]
    · simp only [c]; simp [T, partialSum_succ]
set_option maxHeartbeats 0 in
theorem S (k : ℤ) (h : k ∈ Icc (-4) 4) : ∀ n : Fin 9, ∑ x ∈ Q with K x = k, F n x = if k = 0 then 0 else ![0, 0, 192, 4926, 27216, 87863, 215760, 447915, 829424] n := by
  simp only [F, Pi.card_Icc, Int.card_Icc]
  fin_cases h <;> decide +kernel
theorem D (n : Fin 9) : a n = 8 * ![0, 0, 192, 4926, 27216, 87863, 215760, 447915, 829424] n := by
  rw [key, ← sum_fiberwise_of_maps_to (g := K) (t := Icc (-4) 4) fun x h => ?_, sum_congr rfl fun k h => S k h n]
  · revert n; decide
  · have := Fintype.mem_piFinset.1 h 0
    unfold K
    generalize x 0 = e at *
    revert e; decide
theorem R (n : ℕ) : (a (n + 9) : ℤ) = 5 * a (n + 8) - 10 * a (n + 7) + 10 * a (n + 6) - 5 * a (n + 5) + a (n + 4) := by
  simp only [key, F, Pi.card_Icc, Int.card_Icc, prod_univ_four, Nat.cast_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x h => ?_
  split_ifs
  swap; · simp
  have g (m : ℕ) i (_ : 4 ≤ m) : (((m - H x : E) i + 1 - L x i).toNat : ℤ) = m + 1 - H x i - L x i := by
    simp only [Q, mem_filter, Fintype.mem_piFinset, mem_Icc] at h
    have h k := (h k).1 i
    have t k := congr($(partialSum_succ x k) i)
    simp [forall_fin_succ] at h t
    simp [H, L, T, Finset.sup'_apply, Fin.univ_succ]
    omega
  simp (disch := omega) only [Nat.cast_mul, g]
  push_cast
  ring
theorem OMA.solution : type_of% @OMA.S_oeis_a188788_gf.main := by
  refine ⟨?_, fun n h => ?_⟩
  · have d := D
    simp [forall_fin_succ] at d
    have r n := congr(($(R n) : ℚ))
    push_cast at r
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [d, r, pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, -eq_intCast, ← map_ofNat C] <;> grind
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact R n
