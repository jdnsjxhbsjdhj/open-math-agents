import OMAStatements.S_arxiv_2104_07119
import Mathlib
namespace OMA_H_O
open OMA.S_arxiv_2104_07119

lemma lpos (t : ℝ) : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
lemma lz (t : ℝ) (h : Real.log (1 + |t|) = 0) : t = 0 := by
  by_contra hn
  have := Real.log_pos (show 1 < 1 + |t| by linarith [abs_pos.2 hn])
  linarith
lemma ltri (s t : ℝ) : Real.log (1 + |s + t|) ≤ Real.log (1 + |s|) + Real.log (1 + |t|) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by nlinarith [abs_add_le s t, abs_nonneg s, abs_nonneg t, mul_nonneg (abs_nonneg s) (abs_nonneg t)])

lemma strict (x y z : ℝ) (h : x < y) (h' : y < z) :
    lorentzianDist1D x z < lorentzianDist1D x y + lorentzianDist1D y z := by
  unfold lorentzianDist1D
  rw [← Real.log_mul (by positivity) (by positivity), abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith)]
  exact Real.log_lt_log (by linarith) (by nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h')])

lemma ang (N p : ℕ) [NeZero N] (i k : ZMod N) :
    ∃ m : ℤ, modeAngle N p (i - k) = modeAngle N p i - modeAngle N p k + m * (2 * Real.pi) := by
  have h : (((i - k).val : ℤ) : ZMod N) = (((i.val : ℤ) - (k.val : ℤ) : ℤ) : ZMod N) := by
    push_cast; simp
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 h.symm
  have hm' : ((i - k).val : ℝ) = i.val - k.val + N * m := by
    have : (((i - k).val : ℤ) : ℝ) = (((i.val : ℤ) - k.val + N * m : ℤ) : ℝ) := by congr 1; linarith
    push_cast at this; exact this
  have hN : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  refine ⟨p * m, ?_⟩
  unfold modeAngle
  rw [hm']; push_cast; field_simp

lemma csub (N p : ℕ) [NeZero N] (i k : ZMod N) : cosMode N p (i - k) = cosMode N p i * cosMode N p k + sinMode N p i * sinMode N p k := by
  obtain ⟨m, hm⟩ := ang N p i k
  unfold cosMode sinMode
  rw [hm, Real.cos_add_int_mul_two_pi, Real.cos_sub]
lemma ssub (N p : ℕ) [NeZero N] (i k : ZMod N) : sinMode N p (i - k) = sinMode N p i * cosMode N p k - cosMode N p i * sinMode N p k := by
  obtain ⟨m, hm⟩ := ang N p i k
  unfold cosMode sinMode
  rw [hm, Real.sin_add_int_mul_two_pi, Real.sin_sub]

lemma sums (N p : ℕ) [NeZero N] (hp : 1 ≤ p) (hpN : p < N) :
    ∑ j, cosMode N p j = 0 ∧ ∑ j, sinMode N p j = 0 := by
  have e1 : ∑ j, cosMode N p (j - 1) = ∑ j, cosMode N p j := (Equiv.subRight (1 : ZMod N)).sum_comp (cosMode N p)
  have e2 : ∑ j, sinMode N p (j - 1) = ∑ j, sinMode N p j := (Equiv.subRight (1 : ZMod N)).sum_comp (sinMode N p)
  simp only [csub, ssub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at e1 e2
  have hc : cosMode N p 1 < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h => ?_
    have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hp' : (0:ℝ) < p := by exact_mod_cast hp
    have hpN' : (p:ℝ) < N := by exact_mod_cast hpN
    have a : modeAngle N p 1 = 2 * Real.pi * (p / N) := by
      unfold modeAngle; rw [ZMod.val_one'' (by omega)]; push_cast; ring
    have l1 : (p:ℝ)/N < 1 := (div_lt_one hN).2 hpN'
    have l0 : 0 < (p:ℝ)/N := div_pos hp' hN
    have := (Real.cos_eq_one_iff_of_lt_of_lt (x := modeAngle N p 1) (by rw [a]; nlinarith [Real.pi_pos]) (by rw [a]; nlinarith [Real.pi_pos])).1 h
    rw [a] at this
    have : 0 < 2 * Real.pi * (p / N) := by positivity
    linarith
  generalize cosMode N p 1 = c at *
  generalize sinMode N p 1 = s at *
  generalize ∑ j, cosMode N p j = C at *
  generalize ∑ j, sinMode N p j = S at *
  have q : 0 < (1-c)^2 + s^2 := by nlinarith [sq_nonneg s, mul_pos (sub_pos.2 hc) (sub_pos.2 hc)]
  constructor
  · have : ((1-c)^2+s^2) * C = 0 := by linear_combination (-(1-c)) * e1 - s * e2
    exact (mul_eq_zero.1 this).resolve_left q.ne'
  · have : ((1-c)^2+s^2) * S = 0 := by linear_combination s * e1 - (1-c) * e2
    exact (mul_eq_zero.1 this).resolve_left q.ne'

lemma eig (N p : ℕ) [NeZero N] (f : ZMod N → ℝ) (g : ZMod N → ℝ) (hg : ∑ j, g j = 0) (i : ZMod N)
    (h : ∑ k, f k * g (i - k) = (∑ k, f k * cosMode N p k) * g i) :
    ∑ j, classicalMDS (fun a b => f (a - b)) i j * g j = circulantMDSEigenvalue N p f * g i := by
  have r : ∀ j, ∑ k, f (k - j) = ∑ k, f k := fun j => (Equiv.subRight j).sum_comp f
  have h' : ∑ j, f (i - j) * g j = ∑ k, f k * g (i - k) := by
    rw [← (Equiv.subLeft i).sum_comp (fun k => f k * g (i - k))]
    simp
  unfold classicalMDS
  simp only [r]
  generalize (∑ k, ∑ l, f (k - l)) / (Fintype.card (ZMod N) : ℝ)^2 = T
  generalize (∑ k, f (i - k)) / (Fintype.card (ZMod N) : ℝ) = U
  generalize (∑ k, f k) / (Fintype.card (ZMod N) : ℝ) = V
  have e : ∀ j, (-1/2:ℝ) * (f (i-j) - U - V + T) * g j = (-1/2) * (f (i-j) * g j) + (-1/2) * (T - U - V) * g j := fun j => by ring
  simp only [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hg, h', h]
  unfold circulantMDSEigenvalue cosMode; ring
end OMA_H_O
open OMA_H_O OMA.S_arxiv_2104_07119 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07119.main := by
  refine ⟨?_, strict, ?_, ?_, ?_⟩
  · intro m x y z
    unfold lorentzianDist
    refine ⟨Finset.sum_nonneg fun k _ => lpos _, ⟨fun h => ?_, fun h => by simp [h]⟩, ?_, ?_⟩
    · funext k
      exact sub_eq_zero.1 (lz _ ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => lpos _).1 h k (Finset.mem_univ k)))
    · simp only [abs_sub_comm]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have := ltri (x k - y k) (y k - z k)
      rwa [sub_add_sub_cancel] at this
  · intro N hN x i j
    have hn : (N:ℝ) ≠ 0 := by positivity
    unfold classicalMDS sampleMean
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · rintro x h h' ⟨c, u, H⟩
    have t := strict _ _ _ h h'
    have p0 : 0 < lorentzianDist1D (x 0) (x 1) := Real.log_pos (by linarith [abs_pos.2 (sub_ne_zero.2 h.ne)])
    have q0 : 0 < lorentzianDist1D (x 1) (x 2) := Real.log_pos (by linarith [abs_pos.2 (sub_ne_zero.2 h'.ne)])
    have pr : lorentzianDist1D (x 0) (x 1) < lorentzianDist1D (x 0) (x 2) := by
      unfold lorentzianDist1D
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      exact Real.log_lt_log (by linarith) (by linarith)
    have qr : lorentzianDist1D (x 1) (x 2) < lorentzianDist1D (x 0) (x 2) := by
      unfold lorentzianDist1D
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      exact Real.log_lt_log (by linarith) (by linarith)
    have s : ∀ a b, lorentzianDist1D a b = lorentzianDist1D b a := fun a b => by simp only [lorentzianDist1D, abs_sub_comm]
    have z : ∀ a, lorentzianDist1D a a = 0 := fun a => by simp [lorentzianDist1D]
    have H0 := H 0 0
    have H1 := H 1 1
    have H2 := H 0 1
    simp only [classicalMDS, Fin.sum_univ_three, Fintype.card_fin, z, s (x 1) (x 0), s (x 2) (x 0), s (x 2) (x 1)] at H0 H1 H2
    generalize lorentzianDist1D (x 0) (x 1) = p at *
    generalize lorentzianDist1D (x 1) (x 2) = q at *
    generalize lorentzianDist1D (x 0) (x 2) = r at *
    have K : (p+q+r)*(p+q-r)*(p-q+r)*(-p+q+r) = 0 := by
      have m : (c*u 0*u 0)*(c*u 1*u 1) - (c*u 0*u 1)^2 = 0 := by ring
      rw [← H0, ← H1, ← H2] at m
      push_cast at m
      linear_combination 36 * m
    have : 0 < (p+q+r)*(p+q-r)*(p-q+r)*(-p+q+r) :=
      mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
    linarith
  · intro N _ f hf p hp hpN i
    have hs : ∑ k, f k * sinMode N p k = 0 := by
      have e := Equiv.sum_comp (Equiv.neg (ZMod N)) (fun k => f k * sinMode N p k)
      have o : ∀ k, sinMode N p (-k) = - sinMode N p k := fun k => by
        rw [← zero_sub, ssub]; simp [sinMode, cosMode, modeAngle]
      simp only [Equiv.neg_apply, hf, o, mul_neg, Finset.sum_neg_distrib] at e
      linarith
    obtain ⟨s1, s2⟩ := sums N p hp hpN
    constructor
    · apply eig N p f _ s1
      have e : ∀ k, f k * cosMode N p (i-k) = (f k * cosMode N p k) * cosMode N p i + (f k * sinMode N p k) * sinMode N p i := fun k => by rw [csub]; ring
      simp only [e]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hs]; ring
    · apply eig N p f _ s2
      have e : ∀ k, f k * sinMode N p (i-k) = (f k * cosMode N p k) * sinMode N p i - (f k * sinMode N p k) * cosMode N p i := fun k => by rw [ssub]; ring
      simp only [e]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hs]; ring
