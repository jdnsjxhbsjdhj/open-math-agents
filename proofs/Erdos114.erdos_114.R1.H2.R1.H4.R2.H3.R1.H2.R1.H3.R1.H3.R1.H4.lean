import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Golf: one representative lemma by shift and reflection.

open Real renaming pi→za,sin→zb,cos→zc,sin_add_pi→zd
open Set MeasureTheory
open scoped ENNReal
noncomputable def T (α β f g θ h:ℝ):ℝ:=g^2*zb (5*θ+α)^2*zb (2*θ+α+β)^2+4/27*f^3*zb (5*θ+α)*zb (3*θ+α)^3+2*h*f*g*zb (2*θ)*zb (5*θ+α)*zb (2*θ+α+β)+h^2*f^2*(zb (2*θ)^2-4/3*zb (3*θ+α)^2)+4*h^3*g*zc (5*θ+α)*zb (2*θ+α+β)+4*h^4*f*zc (2*θ)-4*h^6
noncomputable def A (α β f g:ℝ):ℝ≥0∞:=∫⁻θ in Icc 0 za,∫⁻h:ℝ,if 0< T α β f g θ h then 1 else 0
lemma re (α β):∃a∈Icc 0 (za/2),∃b∈Icc 0 za,∀f g,A α β f g=A a b f g:=by
  have p:=Real.pi_pos
  have p1 (β f g):Function.Periodic (A · β f g) za:=fun α=>by
    have e (θ h):T (α+za) β f g θ h=T α β f g θ h:=by
      simp only [T,←add_assoc,add_right_comm _ za,zd,Real.cos_add_pi]
      ring
    simp only [A,e]
  have p2 (α f g):Function.Periodic (A α · f g) za:=fun β=>lintegral_congr fun θ=>by
    rw [←lintegral_neg_eq_self]
    have e (h):T α (β+za) f g θ (-h)=T α β f g θ h:=by
      simp only [T,←add_assoc,zd]
      ring
    simp only [e]
  have p3 (α β f g):A (-α) (-β) f g=A α β f g:=by
    have:=(Measure.measurePreserving_sub_left volume za).setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft za).measurableEmbedding (fun θ=>∫⁻h:ℝ,if 0< T (-α) (-β) f g θ h then (1:ℝ≥0∞) else 0) (Icc 0 za)
    have e (θ h):T (-α) (-β) f g (za-θ) h=T α β f g θ h:=by
      rw [T,show 5*(za-θ)+-α=za-(5*θ+α)+(2:ℕ)*(2*za) by push_cast;ring,show 3*(za-θ)+-α=za-(3*θ+α)+2*za by ring,show 2*(za-θ)+-α+-β=-(2*θ+α+β)+2*za by ring,show 2*(za-θ)=-(2*θ)+2*za by ring]
      simp only [T,Real.sin_add_two_pi,Real.cos_add_two_pi,Real.sin_add_nat_mul_two_pi,Real.cos_add_nat_mul_two_pi,Real.sin_pi_sub,Real.cos_pi_sub,Real.sin_neg,Real.cos_neg]
      ring
    rw [A,←this,A]
    simp only [preimage_const_sub_Icc,sub_self,sub_zero,e]
  obtain ⟨k,⟨k0,k1⟩,-⟩:=existsUnique_add_zsmul_mem_Ico p α (-(za/2))
  rcases le_total 0 (α+k•za) with h|h
  · obtain ⟨j,⟨j0,j1⟩,-⟩:=existsUnique_add_zsmul_mem_Ico p β 0
    exact ⟨_,⟨h,by linarith⟩,_,⟨j0,by linarith⟩,fun f g=>(((p2 _ f g).zsmul j β).trans ((p1 β f g).zsmul k α)).symm⟩
  · obtain ⟨j,⟨j0,j1⟩,-⟩:=existsUnique_add_zsmul_mem_Ico p (-β) 0
    exact ⟨_,⟨neg_nonneg.2 h,by linarith⟩,_,⟨j0,by linarith⟩,fun f g=>(((p2 _ f g).zsmul j _).trans ((p3 _ _ f g).trans ((p1 β f g).zsmul k α))).symm⟩
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1.H4:=fun α β=>by simpa only [A,T] using (re α β).imp fun a h=>⟨h.1,h.2.imp fun b h=>⟨h.1,(h.2 · 1)⟩⟩
