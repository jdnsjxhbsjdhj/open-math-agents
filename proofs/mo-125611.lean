import OMAStatements.S_mo_125611
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Problem: Application and relevance of Sobolev gradients
-- Upstream: formal-conjectures statements/mo-125611.lean:0 (declaration OMA.S_mo_125611.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/125611 (shuhalo)
-- We compare exact line searches, with the discrete L² metric included as b = 0.

namespace OMA.P_mo_125611

open OMA.S_mo_125611
noncomputable section
variable {n : ℕ}

lemma deriv (a : ℝ) (u v : Data n) :
    HasDerivAt (fun t : ℝ => energy a (u + t • v))
      (pairing a u v + ∑ p, u p ^ 3 * v p) 0 := by
  have h (p : Grid n) : HasDerivAt (fun t : ℝ => (u + t • v) p) (v p) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (u p)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (v p))
  unfold pairing energy
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro p _
  have hx : HasDerivAt (fun t : ℝ => dx (u + t • v) p) (dx v p) 0 :=
    (h (p + (1, 0))).fun_sub (h p)
  have hy : HasDerivAt (fun t : ℝ => dy (u + t • v) p) (dy v p) 0 :=
    (h (p + (0, 1))).fun_sub (h p)
  have hd := (((hx.fun_pow 2).fun_add (hy.fun_pow 2)).const_mul (a / 2)).fun_add
    (((h p).fun_pow 2).const_mul (1/2))
  convert hd.fun_add (((h p).fun_pow 4).const_mul (1/4)) using 1
  norm_num
  ring

lemma unique {a b : ℝ} (hb : 0 ≤ b) {u g h : Data n}
    (hg : IsGradient a b u g) (hh : IsGradient a b u h) : g = h := by
  have e : pairing b (g - h) (g - h) = 0 := by
    have eq := (hg (g-h)).unique (hh (g-h))
    rw [← sub_eq_zero] at eq
    unfold pairing at *
    rw [← Finset.sum_sub_distrib] at eq
    rw [← eq]
    apply Finset.sum_congr rfl
    intro p _
    simp only [dx, dy, Pi.sub_apply]
    ring
  let v := g - h
  have hn (p : Grid n) : 0 ≤ b * (dx v p * dx v p + dy v p * dy v p) :=
    mul_nonneg hb (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have hz (p : Grid n) : v p * v p + b * (dx v p * dx v p + dy v p * dy v p) = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun p _ => add_nonneg (mul_self_nonneg (v p)) (hn p))).mp e p (Finset.mem_univ _)
  apply sub_eq_zero.mp
  funext p
  change v p = 0
  nlinarith [hz p, hn p]

lemma least {a : ℝ} (ha : 0 < a) (u : Data n) :
    (∀ v : Data n, energy a u ≤ energy a v) ↔ u = 0 := by
  have e0 : energy a (0 : Data n) = 0 := by simp [energy, dx, dy]
  have hn (v : Data n) (p : Grid n) :
      0 ≤ a / 2 * (dx v p ^ 2 + dy v p ^ 2) + 1 / 2 * v p ^ 2 + 1 / 4 * v p ^ 4 := by
    positivity
  have nonneg (v : Data n) : 0 ≤ energy a v := Finset.sum_nonneg fun p _ => hn v p
  constructor
  · intro hm
    have hz := le_antisymm ((hm 0).trans_eq e0) (nonneg u)
    funext p
    have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn u i)).mp hz p
      (Finset.mem_univ _)
    change u p = 0
    have hd : 0 ≤ a / 2 * (dx u p ^ 2 + dy u p ^ 2) := by positivity
    nlinarith [sq_nonneg (u p ^ 2)]
  · rintro rfl v
    rw [e0]
    exact nonneg v

def board (r s : ℝ) : Data n := fun p => if color p = 0 then r else s

lemma flip (r s : ℝ) (p e : Grid n) (he : color e = 1) :
    board r s (p + e) = board s r p := by
  have h : color (p+e) = color p + 1 := by
    rw [← he]
    unfold color
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ac_rfl
  unfold board
  rw [h]
  generalize color p = k
  fin_cases k <;> rfl

-- Crux: on the two-color subspace, a periodic shift interchanges the
-- values. Summation by parts therefore reduces the Riesz map to a 2×2 matrix.
lemma edges (r s : ℝ) (v : Data n) (e : Grid n) (he : color e = 1) :
    (∑ p, (board r s (p+e) - board r s p) * (v (p+e) - v p)) =
      ∑ p, 2 * (board r s p - board s r p) * v p := by
  let f (p : Grid n) := (board r s p - board s r p) * v p
  calc
    _ = ∑ p, (f (p+e) + f p) := by
      apply Finset.sum_congr rfl
      intro p _
      dsimp only [f]
      rw [flip r s p e he, flip s r p e he]
      ring
    _ = _ := by
      have hsum : (∑ p, f (p+e)) = ∑ p, f p := Equiv.sum_comp (Equiv.addRight e) f
      rw [Finset.sum_add_distrib, hsum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      dsimp only [f]
      ring

lemma pair (b r s : ℝ) (v : Data n) :
    pairing b (board r s) v =
      ∑ p, (board r s p + 4*b*(board r s p - board s r p)) * v p := by
  have hx : color ((1,0) : Grid n) = 1 := by simp [color]
  have hy : color ((0,1) : Grid n) = 1 := by simp [color]
  unfold pairing dx dy
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    edges r s v _ hx, edges r s v _ hy, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

def grad (a b : ℝ) : Data n :=
  board ((12*a+2-32*b)/(1+8*b)) ((-12*a-10-32*b)/(1+8*b))

lemma represent (n : ℕ) (a b : ℝ) (hb : 0 ≤ b) :
    IsGradient a b (start n) (grad a b) := by
  have hd : 1 + 8*b ≠ 0 := by positivity
  intro v
  have eq : pairing b (grad a b) v = pairing a (start n) v + ∑ p, start n p ^ 3 * v p := by
    unfold grad
    rw [show start n = board 1 (-2) from rfl, pair, pair, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    unfold board
    split <;> field_simp <;> ring
  rw [eq]
  exact deriv _ _ _

lemma hit (n : ℕ) (a b t : ℝ) (hb : 0 ≤ b) :
    start n = t • grad a b ↔ a = 1/2 + 8*b ∧ t = 1/8 := by
  have hd : 1 + 8*b ≠ 0 := by positivity
  constructor
  · intro h
    have h₀ := congrFun h ((0, 0) : Grid n)
    have h₁ := congrFun h ((1, 0) : Grid n)
    have hc : color ((1,0) : Grid n) = 1 := by simp [color]
    have hz : color ((0,0) : Grid n) = 0 := by simp [color]
    simp only [start, grad, board, Pi.smul_apply, smul_eq_mul, hc, hz, if_true,
      if_neg one_ne_zero] at h₀ h₁
    field_simp at h₀ h₁
    have e : (1+8*b)*(8*t-1) = 0 := by linarith
    have ht : t = 1/8 := by linarith [(mul_eq_zero.mp e).resolve_left hd]
    rw [ht] at h₀
    exact ⟨by linarith, ht⟩
  · rintro ⟨rfl, rfl⟩
    funext p
    simp only [start, grad, board, Pi.smul_apply, smul_eq_mul]
    split <;> field_simp <;> ring

end
end OMA.P_mo_125611

open OMA.P_mo_125611 in
theorem OMA.solution : type_of% @OMA.S_mo_125611.main := by
  intro n a b ha hb
  have hd := represent n a b hb
  refine ⟨⟨_, hd, fun g hg => unique hb hg hd⟩, ?_⟩
  intro g hg t
  rw [unique hb hg hd, least ha, sub_eq_zero, hit n a b t hb]

