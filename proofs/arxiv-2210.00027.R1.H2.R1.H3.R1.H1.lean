import OMAReductions.R_arxiv_2210_00027_R1_H2_R1_H3_R1
import Mathlib

section

open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology

private noncomputable def dup (u : ℤ → ℂ) (j : ℤ × Bool) (r : ℕ × Bool) :=
  if j.2 && r.2 then -(u j.1)^r.1 else (u j.1)^r.1

private noncomputable def coeff (a : ℤ →₀ ℝ) (j : ℤ × Bool) :=
  if j.2 then -a j.1 else a j.1

private def ord (r : ℕ × Bool) := 2*r.1 + r.2.toNat

private theorem dup_ortho (N : ℕ) (u : ℤ → ℂ) (S : Finset ℤ)
    (hu : ∀ j ∈ S, ∀ k ∈ S, (∑ r ∈ range N, (u j * conj (u k)) ^ r) =
      if j = k then (N:ℂ) else 0) :
    ∀ j ∈ S ×ˢ univ, ∀ k ∈ S ×ˢ univ,
      (∑ r ∈ range N ×ˢ univ, dup u j r * conj (dup u k r)) =
        if j = k then ((2*N:ℕ):ℂ) else 0 := by
  rintro ⟨j,b⟩ hj ⟨k,c⟩ hk
  have h := hu j (mem_product.mp hj).1 k (mem_product.mp hk).1
  simp only [mul_pow,sum_product,Fintype.sum_bool] at h ⊢
  cases b <;> cases c <;>
    simp [dup,sum_add_distrib,h] <;> split_ifs <;> ring

private noncomputable abbrev block (a : ℤ →₀ ℝ) (u : ℤ → ℂ) (r s : ℕ × Bool) :=
  ∑ j ∈ a.support ×ˢ univ, (coeff a j:ℂ) * conj (dup u j r) * dup u j s

private theorem vanish (a : ℤ →₀ ℝ) (u : ℤ → ℂ) (r s : ℕ) (b : Bool) :
    block a u (r,b) (s,b) = 0 := by
  cases b <;> simp [block,sum_product,coeff,dup]

private noncomputable abbrev skew (a : ℤ →₀ ℝ) (u : ℤ → ℂ) (r s : ℕ × Bool) :=
  (if ord s < ord r then -Complex.I else if ord r < ord s then Complex.I else 0) * block a u r s

private noncomputable def kernel (z : ℂ) (r s : ℕ) :=
  (if s ≤ r then (1:ℂ) else -1) * z^r * (conj z)^s

private theorem fold_dilation (N : ℕ) (a : ℤ →₀ ℝ) (u v : ℤ → ℂ) (n : ℤ) (b : Bool) :
    ((∑ r ∈ range N ×ˢ univ, ∑ s ∈ range N ×ˢ univ, skew a u r s * dup v (n,b) r *
        conj (dup v (n,b) s)) / ((2*N:ℕ):ℂ)^2).re =
      (if b then (-1:ℝ) else 1) * (∑ j ∈ a.support, a j *
        ((∑ r ∈ range N, ∑ s ∈ range N, kernel (v n * conj (u j)) r s) / (N:ℂ)^2).im) := by
  let f (r s : ℕ × Bool) := skew a u r s * dup v (n,b) r * conj (dup v (n,b) s)
  let t : ℝ := if b then -1 else 1
  let g (j : ℤ) (r s : ℕ) := (a j:ℂ) * kernel (v n * conj (u j)) r s
  have hh (r s) : f s r = conj (f r s) := by
    unfold f skew block
    split_ifs <;> first | omega | simp [map_sum,mul_right_comm]
  have h (r s) : (f (r,true) (s,false)).re = 2 * t * (∑ j ∈ a.support, g j r s).im := by
    have hu : f (r,true) (s,false) = t * (-2 * Complex.I * ∑ j ∈ a.support, g j r s) := by
      unfold f g skew block kernel
      simp only [sum_product,mul_sum,sum_mul]
      apply sum_congr rfl
      intro j _
      cases b <;> simp [coeff,dup,ord,mul_pow,t] <;> split_ifs <;> first | omega | ring
    rw [hu]
    norm_num [Complex.mul_re,Complex.mul_im]
    ring
  have z (i j b) : f (i,b) (j,b) = 0 := by simp [f,skew,vanish]
  change ((∑ r ∈ _, ∑ s ∈ _, f r s) / _).re = _
  simp only [sum_product,Fintype.sum_bool,z,sum_const_zero,add_zero,zero_add,sum_add_distrib,Complex.re_sum,
    Complex.add_re,hh (_,true) (_,false),Complex.conj_re,h,← Nat.cast_pow,Complex.div_natCast_re,
    Complex.div_natCast_im,Complex.im_sum,g,Complex.im_ofReal_mul,← mul_sum]
  rw [sum_comm,sum_comm_cycle]
  simp only [← mul_sum,mul_div_assoc',← sum_div,t]
  push_cast
  ring

theorem OMA.solution : OMA.R_arxiv_2210_00027_R1_H2_R1_H3_R1.H1 := by
  intro p hp N hN a T u v hu hv
  refine ⟨range N ×ˢ univ,2*N,ord,a.support ×ˢ univ,T ×ˢ univ,coeff a,dup u,dup v,by omega,
    dup_ortho N u _ hu,dup_ortho N v _ hv,?_,?_,?_⟩
  · rintro ⟨i,b⟩ _ ⟨j,c⟩ _ h
    cases b <;> cases c <;> simp [ord] at h <;> first | omega | exact vanish a u i j _
  · simp [sum_product,Finsupp.sum,coeff,two_mul,sum_add_distrib]
  · rw [sum_product,mul_sum]
    apply sum_congr rfl
    intro n _
    rw [Fintype.sum_bool,fold_dilation,fold_dilation]
    simp [two_mul,kernel]

end
