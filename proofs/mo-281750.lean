import OMAStatements.S_mo_281750
import Mathlib

open OMA.S_mo_281750

namespace OMA_Helpers

lemma le_norm {d : ℕ} (V : Finset (Fin d → ℤ)) (hV : V.Nonempty) (α : Fin d → ℝ)
    (v : Fin d → ℤ) (hv : v ∈ V) : intRealDot v α ≤ thurstonNorm V hV α :=
  Finset.le_sup' (fun v => intRealDot v α) hv

lemma norm_mem {d : ℕ} (V : Finset (Fin d → ℤ)) (hV : V.Nonempty) (α : Fin d → ℝ) :
    ∃ v ∈ V, thurstonNorm V hV α = intRealDot v α :=
  Finset.exists_mem_eq_sup' hV (fun v => intRealDot v α)

lemma dot_neg {d : ℕ} (v : Fin d → ℤ) (α : Fin d → ℝ) :
    intRealDot v (-α) = - intRealDot v α := by
  simp [intRealDot]

lemma neg_dot {d : ℕ} (v : Fin d → ℤ) (α : Fin d → ℝ) :
    intRealDot (-v) α = - intRealDot v α := by
  simp [intRealDot]

lemma dot_add {d : ℕ} (v : Fin d → ℤ) (α β : Fin d → ℝ) :
    intRealDot v (α + β) = intRealDot v α + intRealDot v β := by
  simp [intRealDot, mul_add, Finset.sum_add_distrib]

lemma dot_smul {d : ℕ} (v : Fin d → ℤ) (c : ℝ) (α : Fin d → ℝ) :
    intRealDot v (c • α) = c * intRealDot v α := by
  simp only [intRealDot, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma part1 (d : ℕ) (V : Finset (Fin d → ℤ)) (hV : V.Nonempty) (hs : isSymmetricVerts V) :
      (∀ α, 0 ≤ thurstonNorm V hV α) ∧
      (∀ α, thurstonNorm V hV (-α) = thurstonNorm V hV α) ∧
      (∀ (c : ℝ) α, 0 ≤ c → thurstonNorm V hV (c • α) = c * thurstonNorm V hV α) ∧
      (∀ α β, thurstonNorm V hV (α + β) ≤ thurstonNorm V hV α + thurstonNorm V hV β) ∧
      (∀ v₀ ∈ V, Convex ℝ (faceCone V v₀) ∧
        ∀ α ∈ faceCone V v₀, thurstonNorm V hV α = intRealDot v₀ α) := by
  have key : ∀ α, thurstonNorm V hV (-α) ≤ thurstonNorm V hV α := by
    intro α
    obtain ⟨v, hv, h⟩ := norm_mem V hV (-α)
    rw [h, dot_neg, ← neg_dot]
    exact le_norm V hV α _ (hs v hv)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α
    obtain ⟨v, hv⟩ := hV
    have h1 := le_norm V ⟨v, hv⟩ α v hv
    have h2 := le_norm V ⟨v, hv⟩ α _ (hs v hv)
    rw [neg_dot] at h2
    linarith
  · intro α
    refine le_antisymm (key α) ?_
    have := key (-α)
    rwa [neg_neg] at this
  · intro c α hc
    obtain ⟨v, hv, h⟩ := norm_mem V hV (c • α)
    obtain ⟨u, hu, h'⟩ := norm_mem V hV α
    apply le_antisymm
    · rw [h, dot_smul]
      exact mul_le_mul_of_nonneg_left (le_norm V hV α v hv) hc
    · rw [h', ← dot_smul]
      exact le_norm V hV _ u hu
  · intro α β
    obtain ⟨v, hv, h⟩ := norm_mem V hV (α + β)
    rw [h, dot_add]
    exact add_le_add (le_norm V hV α v hv) (le_norm V hV β v hv)
  · intro v₀ h₀
    constructor
    · intro x hx y hy a b ha hb hab v hv hne
      have h1 := hx v hv hne
      have h2 := hy v hv hne
      simp only [dot_add, dot_smul]
      rcases ha.eq_or_lt with h | h
      · have : b = 1 := by linarith
        subst h; subst this; linarith
      · have h3 := mul_lt_mul_of_pos_left h1 h
        have h4 := mul_le_mul_of_nonneg_left h2.le hb
        linarith
    · intro α hα
      obtain ⟨v, hv, h⟩ := norm_mem V hV α
      refine le_antisymm ?_ (le_norm V hV α v₀ h₀)
      rw [h]
      by_cases e : v = v₀
      · rw [e]
      · exact (hα v hv e).le

lemma wnorm (h : whiteheadDualVerts.Nonempty) (α : Fin 2 → ℝ) :
    thurstonNorm whiteheadDualVerts h α = |α 0| + |α 1| := by
  apply le_antisymm
  · obtain ⟨v, hv, e⟩ := norm_mem _ h α
    rw [e]
    have a1 := le_abs_self (α 0)
    have a2 := neg_abs_le (α 0)
    have a3 := le_abs_self (α 1)
    have a4 := neg_abs_le (α 1)
    simp only [whiteheadDualVerts, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [intRealDot, Fin.sum_univ_two] <;> linarith
  · have h1 := le_norm _ h α ![1, 1] (by simp [whiteheadDualVerts])
    have h2 := le_norm _ h α ![1, -1] (by simp [whiteheadDualVerts])
    have h3 := le_norm _ h α ![-1, 1] (by simp [whiteheadDualVerts])
    have h4 := le_norm _ h α ![-1, -1] (by simp [whiteheadDualVerts])
    simp [intRealDot, Fin.sum_univ_two] at h1 h2 h3 h4
    rcases abs_cases (α 0) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rcases abs_cases (α 1) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> linarith

lemma wcone (α : Fin 2 → ℝ) :
    α ∈ faceCone whiteheadDualVerts ![1, 1] ↔ 0 < α 0 ∧ 0 < α 1 := by
  constructor
  · intro h
    have h2 := h ![1, -1] (by simp [whiteheadDualVerts]) (by decide)
    have h3 := h ![-1, 1] (by simp [whiteheadDualVerts]) (by decide)
    simp [intRealDot, Fin.sum_univ_two] at h2 h3
    constructor <;> linarith
  · rintro ⟨h0, h1⟩ v hv hne
    simp only [whiteheadDualVerts, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    all_goals simp [intRealDot, Fin.sum_univ_two]
    all_goals linarith

def T (a b c d : ℤ) : Torus2 → Torus2 :=
  Quotient.lift (fun p => Quotient.mk torusSetoid (matAct a b c d p)) (by
    rintro p q ⟨m, n, h1, h2⟩
    apply Quotient.sound
    refine ⟨a * m + b * n, c * m + d * n, ?_, ?_⟩
    · simp only [matAct]; push_cast; rw [← h1, ← h2]; ring
    · simp only [matAct]; push_cast; rw [← h1, ← h2]; ring)

lemma T_zero (a b c d : ℤ) : T a b c d torusOrigin = torusOrigin := by
  change Quotient.mk torusSetoid (matAct a b c d (0, 0)) = Quotient.mk torusSetoid (0, 0)
  simp [matAct]

lemma T_inv (a b c d : ℤ) (h : a * d - b * c = 1) (p : Torus2) :
    T d (-b) (-c) a (T a b c d p) = p := by
  have h' : (a : ℝ) * d - b * c = 1 := by exact_mod_cast h
  induction p using Quotient.inductionOn with
  | h p =>
    change Quotient.mk torusSetoid (matAct d (-b) (-c) a (matAct a b c d p)) = _
    congr 1
    ext
    · simp only [matAct]; push_cast; linear_combination p.1 * h'
    · simp only [matAct]; push_cast; linear_combination p.2 * h'

lemma T_inv' (a b c d : ℤ) (h : a * d - b * c = 1) (p : Torus2) :
    T a b c d (T d (-b) (-c) a p) = p := by
  have := T_inv d (-b) (-c) a (by linarith) p
  rwa [neg_neg, neg_neg] at this

def psi (a b c d : ℤ) (h : a * d - b * c = 1) : Equiv.Perm PuncturedTorus where
  toFun p := ⟨T a b c d p.1, fun e => p.2 (by
    rw [← T_inv a b c d h p.1, e, T_zero])⟩
  invFun p := ⟨T d (-b) (-c) a p.1, fun e => p.2 (by
    rw [← T_inv' a b c d h p.1, e, T_zero])⟩
  left_inv p := Subtype.ext (T_inv a b c d h p.1)
  right_inv p := Subtype.ext (T_inv' a b c d h p.1)

lemma stretch (a d : ℤ) (h : 2 < a + d) : 1 < stretchFactor a d ∧
    stretchFactor a d ^ 2 - (a + d) * stretchFactor a d + 1 = 0 := by
  have h' : (2 : ℝ) < a + d := by exact_mod_cast h
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ ((a : ℝ) + d) ^ 2 - 4 by nlinarith)
  have h0 := Real.sqrt_nonneg (((a : ℝ) + d) ^ 2 - 4)
  unfold stretchFactor
  push_cast
  constructor
  · linarith
  · linear_combination hs / 4

lemma eig (a b c d : ℤ) (h : a * d - b * c = 1) (h2 : 2 < a + d) (l : ℝ)
    (hl : l ^ 2 - (a + d) * l + 1 = 0) :
    ∃ v : ℝ × ℝ, v ≠ (0, 0) ∧ matAct a b c d v = (l * v.1, l * v.2) := by
  have h' : (a : ℝ) * d - b * c = 1 := by exact_mod_cast h
  refine ⟨(b, l - a), ?_, ?_⟩
  · intro e
    have hb : (b : ℝ) = 0 := congrArg Prod.fst e
    have hb : b = 0 := by exact_mod_cast hb
    subst hb
    have : a * d = 1 := by linarith
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · ext
    · simp only [matAct]; ring
    · simp only [matAct]; linear_combination -hl - h'

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_281750.main := by
  refine ⟨part1, ⟨wnorm _, wcone⟩, ?_, ?_, ?_, ?_⟩
  · intro S φ
    refine ⟨?_, ?_, ?_⟩
    · intro p
      induction p using Quotient.inductionOn with
      | h p =>
        change Quotient.mk (mappingTorusSetoid φ) (p.1, p.2 + 0) = _
        rw [add_zero]
    · intro s t p
      induction p using Quotient.inductionOn with
      | h p =>
        change Quotient.mk (mappingTorusSetoid φ) (p.1, p.2 + t + s) =
          Quotient.mk (mappingTorusSetoid φ) (p.1, p.2 + (s + t))
        rw [add_assoc, add_comm t s]
    · intro k x
      apply Quotient.sound
      exact ⟨k, rfl, by simp⟩
  · intro a b c d h h2
    obtain ⟨h1, hq⟩ := stretch a d h2
    have hne : stretchFactor a d ≠ 0 := by linarith
    refine ⟨⟨psi a b c d h, fun p hp => rfl⟩, h1, ?_, eig a b c d h h2 _ hq,
      eig a b c d h h2 _ ?_⟩
    · push_cast
      field_simp
      linear_combination hq
    · field_simp
      linear_combination hq
  · rintro w ⟨h1, h2⟩
    constructor
    · refine Eq.trans ?_ (wnorm _ _).symm
      simp [carriedEulerChar, carriedClassReal, carriedClass, ← h1]
    · rw [wcone]
      simp [carriedClassReal, carriedClass, Fin.forall_fin_succ]
      omega
  · intro α hα
    rw [wcone] at hα
    obtain ⟨h0, h1⟩ := hα
    have h0' : 0 < α 0 := by exact_mod_cast h0
    have h1' : 0 < α 1 := by exact_mod_cast h1
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h0'.le
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h1'.le
    refine ⟨![m, n, m + n, n], ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp <;> omega
    · ext i
      fin_cases i <;> simp [carriedClass, hm, hn]
    · refine Eq.trans ?_ (wnorm _ _).symm
      simp [carriedEulerChar, hm, hn]
