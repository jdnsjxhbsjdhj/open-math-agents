import OMAStatements.S_mo_431707

namespace OMA.S_mo_431707
noncomputable section
open Finset
variable {I : Type} [Fintype I]

private lemma directional (w : I → I → ℝ) (hw : ∀ i j, w i j = w j i)
    (r b u d : I → ℝ) :
    HasDerivAt (fun t : ℝ => loss w r b (fun i => u i + t*d i))
      (∑ i, -(rate w r b u i) * d i) 0 := by
  let L (i : I) := -(b i*d i) - r i*(2*u i*d i)/2
  let A (i j : I) := w i j * (u i-u j) * d i
  have eq : (∑ i, -(rate w r b u i) * d i) =
      ∑ i, (L i + ∑ j, (A i j + A j i)/2) := by
    have he : (∑ i, ∑ j, (A i j + A j i)/2) = ∑ i, ∑ j, A i j := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [show (∑ i, ∑ j, A j i) = ∑ i, ∑ j, A i j from Finset.sum_comm]
      ring
    rw [sum_add_distrib, he, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hA : ∑ j, A i j = -(∑ j, w i j * (u j-u i))*d i := by
      rw [← sum_neg_distrib, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      unfold A
      ring
    rw [hA]
    unfold L rate
    ring
  rw [eq]
  have hd (i : I) : HasDerivAt (fun t : ℝ => u i + t*d i) (d i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (d i)).const_add (u i)
  unfold loss
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.add
  · unfold L
    convert! ((hd i).const_mul (b i)).neg.sub ((((hd i).pow 2).const_mul (r i)).div_const 2)
      using 1
    simp
  · apply HasDerivAt.fun_sum
    intro j _
    convert! ((((hd i).sub (hd j)).pow 2).const_mul (w i j)).div_const 4 using 1
    unfold A
    simp only [hw j i, Pi.sub_apply, zero_mul, add_zero]
    ring

private lemma positive : Correspondence := by
  intro I _ _ K _ Y w hw r b θ h n
  have he : Function.Semiconj (net Y) (train Y w r b h) (step w r b h) := by
    intro x
    funext i
    have hg : grad Y w r b x i = -(rate w r b (net Y x) i) := by
      have hdir := (directional w hw r b (net Y x)
        (fun j => if j = i then 1 else 0)).deriv
      unfold grad net
      unfold net at hdir
      simpa [add_assoc] using hdir
    simp only [train, step, net, hg, mul_neg, sub_neg_eq_add, add_assoc]
  exact he.iterate_right n θ

private lemma allsame (c : ℝ) (hc : c < 1) (K N M : ℕ) :
    data c K N M = fun _ _ _ => (0,0,255) := by
  funext k i j
  have he : pixel (fun _ _ _ => c) i.val j.val = c := by
    simp [pixel, intervalIntegral.integral_const]
  unfold data
  simp only [he, Nat.floor_eq_zero.mpr hc]
  rfl

private lemma negative : Obstruction := by
  constructor
  · intro c _ hc
    refine ⟨?_, ?_, allsame c hc⟩
    · intro x y t
      simpa using (hasDerivAt_const t c)
    · intro I _ w h n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        funext i
        simp [step, rate]
  intro N M _ _ L
  by_contra! h
  obtain ⟨n, hn⟩ := h (1/4) (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := h (3/4) (by norm_num) (by norm_num)
  let k := n+m+1
  have h₁ := hn k (by unfold k; omega)
  have h₂ := hm k (by unfold k; omega)
  rw [allsame _ (by norm_num), abs_lt] at h₁ h₂
  linarith

end
end OMA.S_mo_431707

open OMA.S_mo_431707 in
theorem OMA.solution : type_of% @OMA.S_mo_431707.main := by
  exact ⟨positive, negative⟩
