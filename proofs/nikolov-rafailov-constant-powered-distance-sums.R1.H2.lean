import OMAReductions.R_nikolov_rafailov_constant_powered_distance_sums_R1
import Mathlib

-- Credit: @longvvy
-- Adapted from proofs/nikolov-rafailov-constant-powered-distance-sums.R1.H1.R1.H2.lean (@longvvy, AFTD MIT)
-- and reductions/nikolov-rafailov-constant-powered-distance-sums.R1.H1.R1.lean (Apache-2.0, @sbkoth)

/-
Angular ladder and paired radial comparison adapted from AFTD, OP-3583,
https://github.com/rainwangphy/aftd-platform/tree/main/lean/AFTD/Kb/Tcs
Proof overview: https://rainwangphy.github.io/aftd-platform/blog/2026-12-15-op-3583-7/

MIT License

Copyright (c) 2026 AFTD contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace NRPlanar
open Finset Filter Topology
noncomputable section

theorem op3583_autocorrelation_nonneg (θ : ℝ) (p m : ℕ) (hm : m ≤ p)
    (v : ℕ → ℝ) (hv : ∀ i > m, v i = 0) :
    let g := fun l => ∑ i ∈ range (m+1), v i * v (i+l)
    0 ≤ 2*(∑ l ∈ range (p+1), g l * Real.cos (l*θ)) - g 0 := by
  let g := fun l => ∑ i ∈ range (m+1), v i * v (i+l)
  let F := fun i j : ℕ => v i * v j * Real.cos (j*θ-i*θ)
  let H := fun i j => if i ≤ j then F i j else (0:ℝ)
  let S := range (m+1)
  have hu : (∑ l ∈ range (p+1), g l * Real.cos (l*θ)) = ∑ i ∈ S, ∑ j ∈ S, H i j := by
    simp only [g,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hset : S.filter (fun j => i ≤ j) = Ico i (m+1) := by ext j; simp [S,and_comm]
    unfold H
    rw [← sum_filter,hset,sum_Ico_eq_sum_range]
    symm
    trans ∑ l ∈ range (m+1-i), v i*v (i+l)*Real.cos (l*θ)
    · apply sum_congr rfl
      intro l _
      simp only [F,Nat.cast_add,add_mul,add_sub_cancel_left]
    apply sum_subset (range_mono (by omega))
    intro l _ hl
    simp only [mem_range,not_lt] at hl
    rw [hv (i+l) (by omega),mul_zero,zero_mul]
  have he (i j : ℕ) : H i j + H j i = F i j + if i = j then v i*v i else 0 := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [H,h.le,not_le.mpr h,h.ne]
    · simp [H,F]
    · have ht := Real.cos_neg (i*θ-j*θ)
      rw [neg_sub] at ht
      simp [H,h.le,not_le.mpr h,h.ne',F,ht,mul_comm (v j) (v i)]
  have hd : 2*(∑ i ∈ S, ∑ j ∈ S, H i j) - g 0 = ∑ i ∈ S, ∑ j ∈ S, F i j := by
    have hs : (∑ j ∈ S, ∑ i ∈ S, H i j) = ∑ i ∈ S, ∑ j ∈ S, H i j := sum_comm
    rw [two_mul]
    conv_lhs =>
      lhs
      rhs
      rw [← hs]
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib,he,sum_add_distrib]
    have hsum : (∑ i ∈ S, ∑ j ∈ S, if i = j then v i*v i else 0) = g 0 := by
      apply sum_congr rfl
      intro i hi
      simp [hi]
    rw [hsum,add_sub_cancel_right]
  have hf : (∑ i ∈ S, ∑ j ∈ S, F i j) =
      (∑ i ∈ S, v i*Real.cos (i*θ))^2 + (∑ i ∈ S, v i*Real.sin (i*θ))^2 := by
    rw [sq,sq,sum_mul,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp only [F,Real.cos_sub]; ring
  change 0 ≤ 2*(∑ l ∈ range (p+1), g l * Real.cos (l*θ)) - g 0
  rw [hu,hd,hf]
  positivity

noncomputable def op3583_rising (a : ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ range j, (a+i)/((i:ℝ)+1)

theorem op3583_rising_step (a : ℝ) (ha : 0 < a) (j : ℕ) :
    0 < op3583_rising a j ∧
    ((j:ℝ)+1)*op3583_rising a (j+1) = (a+j)*op3583_rising a j ∧
    a * op3583_rising (a+1) j = (a+j)*op3583_rising a j := by
  have hs (b : ℝ) (n : ℕ) : ((n:ℝ)+1)*op3583_rising b (n+1) =
      (b+n)*op3583_rising b n := by
    unfold op3583_rising
    rw [prod_range_succ]
    field_simp
  refine ⟨prod_pos (fun i _ => by positivity),hs a j,?_⟩
  induction j with
  | zero => simp [op3583_rising]
  | succ j ih =>
    apply mul_left_cancel₀ (by positivity : (j:ℝ)+1 ≠ 0)
    push_cast
    linear_combination a * hs (a+1) j - (a+j+1)*hs a j + (a+j+1)*ih

noncomputable def op3583_slice (k : ℝ) (n l : ℕ) : ℝ :=
  if l ≤ n then op3583_rising k (n-l)*op3583_rising k (n+l) else 0

noncomputable def op3583_planar_test (k : ℝ) (n l : ℕ) : ℝ :=
  ((n:ℝ)+k+1-l)*op3583_slice (k+1) n l

noncomputable def op3583_edge_basis (k : ℝ) (m i : ℕ) : ℝ :=
  op3583_slice k m (i+1)

theorem op3583_planar_neighbors (k : ℝ) (hk : 1 ≤ k) (m i : ℕ) :
    let t := op3583_planar_test k m
    let c := op3583_edge_basis k (m+1) i
    let r := (m:ℝ)-i
    let s := (m:ℝ)+i+2
    k^2*(k+s-1)*t i = (r+k+1)*(r+k)*s*(s-1)*c ∧
    k^2*t (i+1) = (r+k)*r*s*c ∧
    k^2*t (i+2) = r*(r-1)*(s+k)*c ∧
    (r+k-1)*(s+k-1)*op3583_edge_basis k m i = r*s*c := by
  have hk' : 0 < k := by linarith
  dsimp only [op3583_planar_test,op3583_edge_basis,op3583_slice]
  by_cases hi : i ≤ m
  · let h := m-i
    let j := m+i
    have hm : m = h+i := by omega
    have he : (m:ℝ) = h+i := by exact_mod_cast hm
    have hj : (j:ℝ) = m+i := by simp [j]
    have hsub : m+1-(i+1) = h := by omega
    have hadd : m+1+(i+1) = j+2 := by omega
    have hstep (b : ℝ) (hb : 0 < b) (n : ℕ) :
        op3583_rising b (n+1) = (b+n)*op3583_rising b n/((n:ℝ)+1) :=
      (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans (op3583_rising_step b hb n).2.1)
    have up (n : ℕ) : op3583_rising (k+1) n = (k+n)*op3583_rising k n/k :=
      (eq_div_iff hk'.ne').mpr ((mul_comm _ _).trans (op3583_rising_step k hk' n).2.2)
    simp only [if_pos hi,if_pos (show i+1 ≤ m+1 by omega),hsub,hadd]
    refine ⟨?_,?_,?_,?_⟩
    · change _ * (_ * (op3583_rising (k+1) h * op3583_rising (k+1) j)) = _
      rw [up,up,hstep k hk' (j+1),hstep k hk' j]
      push_cast
      rw [hj,he]
      field_simp
      ring
    · split
      next hle =>
        let u := m-(i+1)
        have hu : h = u+1 := by omega
        change _ * (_ * (op3583_rising (k+1) u * op3583_rising (k+1) (m+(i+1)))) = _
        rw [show m+(i+1) = j+1 by omega,hu,up,up,hstep k hk' u,hstep k hk' (j+1)]
        push_cast
        rw [hj,he,hu]
        push_cast
        field_simp
        ring
      next hle =>
        have hmi : m = i := by omega
        rw [hmi]; ring
    · split
      next hle =>
        let u := m-(i+2)
        have hu : h = u+2 := by omega
        change _ * (_ * (op3583_rising (k+1) u * op3583_rising (k+1) (m+(i+2)))) = _
        rw [show m+(i+2) = j+2 by omega,hu,up,up,hstep k hk' (u+1),hstep k hk' u]
        push_cast
        rw [hj,he,hu]
        push_cast
        field_simp
        ring
      next hle =>
        have hm : m = i ∨ m = i+1 := by omega
        rcases hm with hm|hm <;> rw [hm] <;> push_cast <;> ring
    · split
      next hle =>
        let u := m-(i+1)
        have hu : h = u+1 := by omega
        change _ * (op3583_rising k u * op3583_rising k (m+(i+1))) = _
        rw [show m+(i+1) = j+1 by omega,hu,hstep k hk' u,hstep k hk' (j+1)]
        push_cast
        rw [hj,he,hu]
        push_cast
        field_simp
        ring
      next hle =>
        have hmi : m = i := by omega
        rw [hmi]; ring
  simp [hi,show ¬i+1 ≤ m by omega,show ¬i+2 ≤ m by omega]

noncomputable def op3583_square_map (k : ℝ) (n : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  { toFun := fun v i =>
      (k+2*((i:ℝ)+1))*(n-(i:ℝ))*(k+2+i+n)*v i -
      2*((i:ℝ)+1)*((k+2)^2+2*(k+2)*n-(k+2)-2*((i:ℝ)+1)^2+2*(n:ℝ)^2)*v (i+1) -
      (k-2*((i:ℝ)+1))*((i:ℝ)+2+n)*(k-i+n)*v (i+2)
    map_add' := by intro f g; ext i; simp only [Pi.add_apply]; ring
    map_smul' := by intro a f; ext i; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }

theorem op3583_planar_residual (k : ℝ) (hk : 1 ≤ k) (m : ℕ) :
    let y := fun i : ℕ => (m:ℝ)-(i+1)
    k • op3583_square_map k m (op3583_planar_test k m) =
      (2*(k+m+1)) • (fun i => y i*(y i+k)*(y i+k+1)*op3583_edge_basis k m i) := by
  ext i
  have hk' : 0 < k := by linarith
  have h := op3583_planar_neighbors k hk m i
  obtain ⟨h1,h2,h3,h4⟩ := h
  let t := k+(m:ℝ)+i+1
  apply mul_left_cancel₀ (by unfold t; positivity : k*t ≠ 0)
  simp only [op3583_square_map,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,t]
  linear_combination
    (k+2*((i:ℝ)+1))*(m-(i:ℝ))*(k+2+i+m) * h1 -
    2*((i:ℝ)+1)*((k+2)^2+2*(k+2)*m-(k+2)-2*((i:ℝ)+1)^2+2*(m:ℝ)^2)*(k+m+i+1) * h2 -
    (k-2*((i:ℝ)+1))*((i:ℝ)+2+m)*(k-i+m)*(k+m+i+1) * h3 -
    2*k*(k+m+1)*((m:ℝ)-(i+1))*((m:ℝ)-(i+1)+k+1) * h4

theorem op3583_square_telescope (k : ℝ) (hk : 0 < k) (m r : ℕ)
    (v : ℕ → ℝ) (hv : ∀ i > m, v i = 0)
    (hs : ∀ i : ℕ, ((i:ℝ)+1)*(k+2+2*m-2*(i+1))*v (i+1) =
      (k+2+2*i)*(m-(i:ℝ))*v i) :
    let g := fun l => ∑ i ∈ range (m+1), v i * v (i+l)
    op3583_square_map k m g r = 0 := by
  let l := (r:ℝ)+1
  let n := (m:ℝ)
  let a := k+2
  let P := fun x : ℝ => x*(a+2*n-2*x)
  let Q := fun x : ℝ => (a+2*x)*(n-x)
  let R := fun x : ℝ => (2*a-4)*l*x+a^2*n+a^2+2*a*l^2-a*l*n-a*l+a*n^2-2*a*n-
    3*a-4*l^2+2*l*n+2*l-2*n^2+2
  let U := (a+2*l-2)*(n-(l-1))*(a+l-1+n)
  let V := -2*l*(a^2+2*a*n-a-2*l^2+2*n^2)
  let W := -(a-2*l-2)*(l+1+n)*(a-l-1+n)
  let Z := fun x : ℝ => -l*(a^2-2*a*x-a*l+3*a*n-a+4*x-2*l^2+2*l+2*n^2-2*n)
  let H := fun i : ℕ => P i * R i * v i * v (i+r) / P ((i:ℝ)+l)
  have hp (i : ℕ) (h : i+r ≤ m) : P ((i:ℝ)+l) ≠ 0 := by
    have h' : (i:ℝ)+r ≤ m := by exact_mod_cast h
    dsimp only [P,a,n,l]
    exact (mul_pos (by positivity) (by linarith)).ne'
  have hstep (i : ℕ) : H i = U*(v i*v (i+r)) + Z i*(v i*v (i+r+1)) := by
    by_cases h : i+r ≤ m
    · have hh : P ((i:ℝ)+l)*v (i+r+1) = Q ((i:ℝ)+l-1)*v (i+r) := by
        have h1 := hs (i+r)
        push_cast at h1
        dsimp only [P,Q,a,l,n]
        linear_combination h1
      unfold H
      rw [div_eq_iff (hp i h)]
      dsimp only [P,Q,R,U,Z] at hh ⊢
      linear_combination -Z i * v i * hh
    · rw [show H i = 0 by simp [H,hv _ (show i+r > m by omega)],
        hv _ (show i+r > m by omega),hv _ (show i+r+1 > m by omega)]
      ring
  have hstep' (i : ℕ) : H (i+1) =
      (Z i - V)*(v i*v (i+r+1)) - W*(v i*v (i+r+2)) := by
    by_cases h : i+1+r ≤ m
    · have h1 : P ((i:ℝ)+1)*v (i+1) = Q i * v i := hs i
      have h2 : P ((i:ℝ)+1+l)*v (i+r+2) = Q ((i:ℝ)+l)*v (i+r+1) := by
        have h2 := hs (i+r+1)
        push_cast at h2
        dsimp only [P,Q,a,l,n]
        linear_combination h2
      unfold H
      rw [div_eq_iff (hp _ h),show i+1+r = i+r+1 by omega]
      push_cast
      dsimp only [P,Q,R,Z,V,W] at h1 h2 ⊢
      linear_combination R ((i:ℝ)+1) * v (i+r+1) * h1 + W * v i * h2
    · have h' : i+r+1 > m := by omega
      simp [H,show i+1+r = i+r+1 by omega,hv _ h',hv _ (show i+r+2 > m by omega)]
  have hh : ∑ i ∈ range (m+1), (U*(v i*v (i+r))+V*(v i*v (i+r+1))+W*(v i*v (i+r+2))) = 0 := by
    trans ∑ i ∈ range (m+1), (H i-H (i+1))
    · exact sum_congr rfl fun i _ => by rw [hstep i,hstep' i]; ring
    rw [sum_range_sub']
    simp [H,P,hv _ (show m+1 > m by omega)]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hh
  dsimp only [op3583_square_map,LinearMap.coe_mk,AddHom.coe_mk]
  simp only [← Nat.add_assoc]
  dsimp only [U,V,W,l,n,a] at hh
  linear_combination hh

theorem op3583_positive_square (k : ℝ) (hk : 0 < k) (m : ℕ) :
    ∃ v : ℕ → ℝ, (∀ i > m, v i = 0) ∧
      let g := fun l => ∑ i ∈ range (m+1), v i * v (i+l)
      (0 < g m) ∧ (∀ i > m, g i = 0) ∧ op3583_square_map k m g = 0 := by
  let v := fun n => ∏ i ∈ range n,
    ((k+2+2*i)*(m-(i:ℝ)))/(((i:ℝ)+1)*(k+2+2*m-2*(i+1)))
  have hv (i) (hi : i > m) : v i = 0 := by
    exact prod_eq_zero (mem_range.mpr hi) (by simp)
  have hs (i : ℕ) : ((i:ℝ)+1)*(k+2+2*m-2*(i+1))*v (i+1) =
      (k+2+2*i)*(m-(i:ℝ))*v i := by
    by_cases h : i ≤ m
    · have h' : (i:ℝ) ≤ m := by exact_mod_cast h
      have hp : 0 < k+2+2*m-2*((i:ℝ)+1) := by linarith
      unfold v
      rw [prod_range_succ]
      have hn : 0 < k+2+2*m-((i:ℝ)+1)*2 := by linarith
      field_simp
    simp [hv i (by omega),hv (i+1) (by omega)]
  refine ⟨v,hv,?_,?_,?_⟩
  · dsimp only
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · rw [zero_add,show v 0 = 1 by simp [v],one_mul]
      apply prod_pos
      intro i hi
      have h' : (i:ℝ) < m := by exact_mod_cast mem_range.mp hi
      exact div_pos (mul_pos (by positivity) (by linarith)) (mul_pos (by positivity) (by linarith))
    exact fun i _ h => by rw [hv (i+m) (by omega),mul_zero]
  · intro i hi
    exact sum_eq_zero fun j _ => by rw [hv (j+i) (by omega),mul_zero]
  · exact funext fun r => op3583_square_telescope k hk m r v hv hs

theorem op3583_square_inverse (k : ℝ) (hk : 0 < k) (n : ℕ)
    (φ : (ℕ → ℝ) →ₗ[ℝ] ℝ) :
    ∃ ψ : (ℕ → ℝ) →ₗ[ℝ] ℝ, ∀ v : ℕ → ℝ, (∀ i ≥ n, v i = 0) →
      ψ (op3583_square_map k n v) = φ v := by
  let S : Submodule ℝ (ℕ → ℝ) :=
    { carrier := {v | ∀ i ≥ n, v i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {_ _} h g i hi => by rw [Pi.add_apply,h i hi,g i hi,add_zero]
      smul_mem' := fun c _ h i hi => by rw [Pi.smul_apply,h i hi,smul_zero] }
  let f := (op3583_square_map k n).comp S.subtype
  have hf : LinearMap.ker f = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have h (t : ℕ) (i : ℕ) (hi : n ≤ t+i) : v.val i = 0 := by
      induction t generalizing i with
      | zero => exact v.property i (by omega)
      | succ t ih =>
        by_cases hn : n ≤ i
        · exact v.property i hn
        have hn' : (i:ℝ) < n := by exact_mod_cast Nat.lt_of_not_ge hn
        have he := congrFun hv i
        change (k+2*((i:ℝ)+1))*(n-(i:ℝ))*(k+2+i+n)*v.val i -
          2*((i:ℝ)+1)*((k+2)^2+2*(k+2)*n-(k+2)-2*((i:ℝ)+1)^2+2*(n:ℝ)^2)*v.val (i+1) -
          (k-2*((i:ℝ)+1))*((i:ℝ)+2+n)*(k-i+n)*v.val (i+2) = 0 at he
        rw [ih (i+1) (by omega),ih (i+2) (by omega),mul_zero,mul_zero,sub_zero,sub_zero] at he
        exact (mul_eq_zero.mp he).resolve_left (by positivity)
    exact Subtype.ext (funext fun i => h n i (by omega))
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective hf
  refine ⟨(φ.comp S.subtype).comp g,fun v hv => ?_⟩
  let x : S := ⟨v,hv⟩
  exact congrArg (φ.comp S.subtype) (LinearMap.congr_fun hg x)

noncomputable def op3583_edge_map (k : ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  { toFun := fun v i => (k+2*((i:ℝ)+1))*v i - 4*((i:ℝ)+1)*v (i+1) -
        (k-2*((i:ℝ)+1))*v (i+2)
    map_add' := by intro f g; ext i; simp only [Pi.add_apply]; ring
    map_smul' := by intro a f; ext i; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }

theorem op3583_planar_edge_identity (k : ℝ) (hk : 1 ≤ k) (n : ℕ) :
    let m := (n:ℝ)+1
    let T := k+2*m-1
    let H := 2*(k-1)*(k+m)
    let A := (T-1)*(T+k)/2
    let E := op3583_edge_basis k (n+1)
    let y := fun i : ℕ => m-(i+1)
    (k*T^3) • op3583_edge_map k (op3583_planar_test k n) =
      (2*m*(k+1)*(k+2*m)*(2*m-1)*T^2) • E -
      (2*((2*k+1)*T^3-H*A)) • (fun i : ℕ => (m^2-((i:ℝ)+1)^2)*E i) -
      (2*H*(A*(T+2*m)-T^3)) • (fun i : ℕ => y i*E i) -
      (2*H*A) • (fun i : ℕ => y i^3/(k+n+(i:ℝ)+1)*E i) := by
  ext i
  have hk' : 0 < k := by linarith
  obtain ⟨h1,h2,h3,_⟩ := op3583_planar_neighbors k hk n i

  let w := k+n+(i:ℝ)+1
  let y := (n:ℝ)+1-(i+1)
  let E := op3583_edge_basis k (n+1) i
  have hw : w ≠ 0 := by unfold w; positivity
  apply mul_left_cancel₀ (mul_ne_zero hk'.ne' hw)
  simp only [op3583_edge_map,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  have hd : w * (y^3/w*E) = y^3*E := by field_simp
  unfold w y E at *
  linear_combination
    (k+2*((i:ℝ)+1))*(k+2*((n:ℝ)+1)-1)^3 * h1 -
    4*((i:ℝ)+1)*(k+2*((n:ℝ)+1)-1)^3*(k+n+i+1) * h2 -
    (k-2*((i:ℝ)+1))*(k+2*((n:ℝ)+1)-1)^3*(k+n+i+1) * h3 +
    k*2*(2*(k-1)*(k+((n:ℝ)+1)))*(((k+2*((n:ℝ)+1)-1)-1)*((k+2*((n:ℝ)+1)-1)+k)/2) * hd

theorem op3583_edge_multipliers (k : ℝ) (hk : 1 ≤ k) (m : ℕ)
    (ψ : (ℕ → ℝ) →ₗ[ℝ] ℝ) (hp : ∀ j < m, 0 ≤ ψ (op3583_edge_basis k j)) :
    let E := op3583_edge_basis k m
    0 ≤ ψ (fun i : ℕ => ((m:ℝ)^2-((i:ℝ)+1)^2)*E i) ∧
    0 ≤ ψ (fun i : ℕ => ((m:ℝ)-(i+1))*E i) ∧
    (∀ c : ℝ, 0 < c → 0 ≤ ψ E → 0 ≤ ψ (fun i : ℕ => (c+(i:ℝ)+1)⁻¹ * E i)) := by
  let E := op3583_edge_basis k
  let D := fun (n i : ℕ) => ((n:ℝ)^2-((i:ℝ)+1)^2)*E n i
  have hz : E 0 = 0 := by ext i; simp [E,op3583_edge_basis,op3583_slice]
  have hd (n : ℕ) (φ : (ℕ → ℝ) →ₗ[ℝ] ℝ) (h : ∀ j < n, 0 ≤ φ (E j)) :
      0 ≤ φ (D n) := by
    induction n with
    | zero => simp [D,hz]; exact le_of_eq (map_zero φ).symm
    | succ n ih =>
      have hrec : D (n+1) = (k*(2*n+k)) • E n + D n := by
        ext i
        have h1 := (op3583_planar_neighbors k hk n i).2.2.2
        simp only [D,E,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
        linear_combination -h1
      have hk' : 0 < k := by linarith
      rw [hrec,map_add,map_smul,smul_eq_mul]
      exact add_nonneg (mul_nonneg (by positivity) (h n (by omega))) (ih (fun j hj => h j (by omega)))
  induction m using Nat.strong_induction_on generalizing ψ with
  | h m ih =>
    have hy (φ : (ℕ → ℝ) →ₗ[ℝ] ℝ) (h : ∀ j < m, 0 ≤ φ (E j)) :
        0 ≤ φ (fun i : ℕ => ((m:ℝ)-(i+1))*E m i) := by
      by_cases hm : m = 0
      · simp [hm,hz]; exact le_of_eq (map_zero φ).symm
      have hm' : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      let f := fun i : ℕ => ((m:ℝ)+i+1)⁻¹
      have he : (fun i : ℕ => ((m:ℝ)-(i+1))*E m i) = f * D m := by
        ext i
        simp only [Pi.mul_apply,D,f]
        field_simp
        ring
      rw [he]
      apply hd m (φ.comp (LinearMap.mulLeft ℝ f))
      intro j hj
      exact (ih j hj φ (fun l hl => h l (by omega))).2.2 _ hm' (h _ hj)
    refine ⟨hd m ψ hp,hy ψ hp,?_⟩
    intro c hc he
    let f := fun i : ℕ => (c+(i:ℝ)+1)⁻¹
    have hf := hy (ψ.comp (LinearMap.mulLeft ℝ f)) (fun j hj =>
      (ih j hj ψ (fun l hl => hp l (by omega))).2.2 c hc (hp j hj))
    have hpos : 0 < c+(m:ℝ) := by positivity
    apply nonneg_of_mul_nonneg_right _ hpos
    rw [← smul_eq_mul,← map_smul]
    have hw : (c+(m:ℝ)) • (fun i : ℕ => (c+(i:ℝ)+1)⁻¹ * E m i) =
        E m + f * (fun i : ℕ => ((m:ℝ)-(i+1))*E m i) := by
      ext i
      simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply,f]
      field_simp
      ring
    change 0 ≤ ψ ((c+(m:ℝ)) • (fun i : ℕ => (c+(i:ℝ)+1)⁻¹ * E m i))
    rw [hw,map_add]
    exact add_nonneg he hf

theorem op3583_edge_iterate (k : ℝ) (hk : 1 ≤ k) (m : ℕ)
    (ψ : (ℕ → ℝ) →ₗ[ℝ] ℝ) (hp : ∀ j < m, 0 ≤ ψ (op3583_edge_basis k j)) :
    let E := op3583_edge_basis k m
    let y := fun i : ℕ => (m:ℝ)-(i+1)
    (0 ≤ ψ (fun i : ℕ => y i*(y i+k)*(y i+k+1)*E i)) ∧
    (∀ c : ℝ, 0 < c → 0 ≤ ψ (fun i : ℕ => (y i)^3/(c+(i:ℝ)+1)*E i)) := by
  let E := op3583_edge_basis k
  let y := fun i : ℕ => (m:ℝ)-(i+1)
  let L := fun (φ : (ℕ → ℝ) →ₗ[ℝ] ℝ) => φ.comp (LinearMap.mulLeft ℝ y)
  have hs (φ : (ℕ → ℝ) →ₗ[ℝ] ℝ) (h : ∀ j < m, 0 ≤ φ (E j)) (j) (hj : j < m) :
      0 ≤ L φ (E j) := by
    have ht := (op3583_edge_multipliers k hk j φ (fun t ht => h t (by omega))).2.1
    have he : y * E j = ((m:ℝ)-j) • E j + (fun i : ℕ => ((j:ℝ)-(i+1))*E j i) := by
      ext i
      simp only [y,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    change 0 ≤ φ (y * E j)
    rw [he,map_add,map_smul,smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hj.le)) (h j hj)) ht
  have h1 : 0 ≤ L ψ (E m) := (op3583_edge_multipliers k hk m ψ hp).2.1
  have h2 : 0 ≤ L (L ψ) (E m) := (op3583_edge_multipliers k hk m _ (hs ψ hp)).2.1
  have h3 : 0 ≤ L (L (L ψ)) (E m) := (op3583_edge_multipliers k hk m _ (hs _ (hs ψ hp))).2.1
  constructor

  · have hw : (fun i : ℕ => y i*(y i+k)*(y i+k+1)*E m i) =
        y * (y * (y * E m)) + (2*k+1) • (y * (y * E m)) + (k*(k+1)) • (y * E m) := by
      ext i
      simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    change 0 ≤ ψ (fun i : ℕ => y i*(y i+k)*(y i+k+1)*E m i)
    rw [hw,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have hk' : 0 < k := by linarith
    exact add_nonneg (add_nonneg h3 (mul_nonneg (by positivity) h2)) (mul_nonneg (by positivity) h1)
  · intro c hc
    have hh := (op3583_edge_multipliers k hk m (L (L (L ψ)))
      (hs _ (hs _ (hs ψ hp)))).2.2 c hc h3
    change 0 ≤ ψ (fun i : ℕ => (y i)^3/(c+(i:ℝ)+1)*E m i)
    exact hh.trans_eq (congrArg ψ (show y * (y * (y *
      (fun i : ℕ => (c+(i:ℝ)+1)⁻¹ * E m i))) = _ by
        ext i
        simp only [Pi.mul_apply,div_eq_mul_inv]
        ring))

theorem op3583_planar_edge_sign (k : ℝ) (hk : 1 ≤ k) (hk' : k = 1 ∨ 2 ≤ k) (n : ℕ)
    (ψ : (ℕ → ℝ) →ₗ[ℝ] ℝ) (hp : ∀ j < n+1, 0 ≤ ψ (op3583_edge_basis k j))
    (hb : 0 ≤ ψ (op3583_edge_map k (op3583_planar_test k n))) :
    0 ≤ ψ (op3583_edge_basis k (n+1)) := by
  let m := (n:ℝ)+1
  let T := k+2*m-1
  let H := 2*(k-1)*(k+m)
  let A := (T-1)*(T+k)/2
  have hm : 1 ≤ m := by unfold m; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hk0 : 0 < k := by linarith
  have hm0 : 0 < m := by linarith
  have hT : 2 ≤ T := by unfold T; linarith
  have hh : 0 ≤ H := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
  have hT0 : 0 < T := by linarith
  have hA : 0 ≤ A := div_nonneg (mul_nonneg (by linarith) (by positivity)) (by norm_num)
  have hx : 0 ≤ (2*k+1)*T^3-H*A := by
    have hx1 : H*A ≤ (2*k)*T*(T*T) := by
      have hx2 : H ≤ (2*k)*T := by
        unfold H
        unfold T; gcongr <;> linarith
      have hx3 : A ≤ T*T := by
        unfold A
        rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_assoc]
        unfold T; gcongr <;> linarith
      exact mul_le_mul hx2 hx3 hA (by positivity)
    nlinarith [show 0 ≤ T^3 by positivity]
  have hy := (op3583_edge_multipliers k hk (n+1) ψ hp).2.1
  have hd := (op3583_edge_multipliers k hk (n+1) ψ hp).1
  have hz := (op3583_edge_iterate k hk (n+1) ψ hp).2 (k+n) (by positivity)
  push_cast at hy hd hz
  have hyy : 0 ≤ 2*H*(A*(T+2*m)-T^3) *
      ψ (fun i : ℕ => (m-(i+1))*op3583_edge_basis k (n+1) i) := by
    by_cases hn : n = 0
    · have he : (fun i : ℕ => (m-(i+1))*op3583_edge_basis k (n+1) i) = 0 := by
        ext i
        cases i <;> simp [m,hn,op3583_edge_basis,op3583_slice]
      rw [he,map_zero,mul_zero]
    rcases hk' with hh1|hh1
    · simp [H,hh1]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hn2 : 0 ≤ m-2 := by unfold m; linarith
    have hk2 : 0 ≤ k-2 := by linarith
    have ha : 0 ≤ A*(T+2*m)-T^3 := by
      unfold A T
      generalize h : k-2 = x at *
      generalize h' : m-2 = z at *
      rw [show k = x+2 by linarith,show m = z+2 by linarith]
      ring_nf
      positivity
    exact mul_nonneg (by positivity) hy
  have hp1 := mul_nonneg (show 0 ≤ 2*((2*k+1)*T^3-H*A) by positivity) hd
  have hp2 := mul_nonneg (show 0 ≤ 2*H*A by positivity) hz
  have eq := congrArg ψ (op3583_planar_edge_identity k hk n)
  simp only [map_sub,map_smul,smul_eq_mul] at eq
  have h2m : 0 < 2*m-1 := by linarith
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 2*m*(k+1)*(k+2*m)*(2*m-1)*T^2)
  have hb' := mul_nonneg (by positivity : 0 ≤ k*T^3) hb
  unfold H A T m at *
  linarith only [hb',eq,hp1,hp2,hyy]

theorem op3583_planar_comparison (k : ℝ) (hk : 1 ≤ k) (hk' : k = 1 ∨ 2 ≤ k)
    (n : ℕ) (φ : (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (hf : ∀ j ≤ n, ∀ v : ℕ → ℝ, (∀ i > j, v i = 0) →
      let g := fun l => ∑ i ∈ range (j+1), v i * v (i+l)
      op3583_square_map k j g = 0 → 0 ≤ φ g) :
    0 ≤ φ (op3583_planar_test k n) := by
  have hk0 : 0 < k := by linarith
  induction n using Nat.strong_induction_on generalizing φ with
  | h n ih =>
    obtain ⟨ψ,hψ⟩ := op3583_square_inverse k hk0 n φ
    have hb (m : ℕ) (hm : m < n) :
        0 ≤ ψ (op3583_edge_map k (op3583_planar_test k m)) := by
      apply ih m hm (ψ.comp (op3583_edge_map k))
      intro j hj v hv g hg
      have h0 (i) (hi : i ≥ n) : g i = 0 :=
        sum_eq_zero fun l _ => by rw [hv (l+i) (by omega),mul_zero]
      let C := ((n:ℝ)-j)*(k+2+n+j)
      have hpos : 0 < C := by
        have h' : (j:ℝ) < n := by exact_mod_cast show j < n by omega
        unfold C
        positivity
      have he : op3583_square_map k n g =
          op3583_square_map k j g + C • op3583_edge_map k g := by
        ext i
        simp only [op3583_edge_map,op3583_square_map,LinearMap.coe_mk,AddHom.coe_mk,
          Pi.add_apply,Pi.smul_apply,smul_eq_mul,C]
        ring
      have hh := hψ g h0
      rw [he,hg,zero_add,map_smul,smul_eq_mul] at hh
      apply nonneg_of_mul_nonneg_right _ hpos
      exact (hf j (by omega) v hv hg).trans_eq hh.symm
    have hE (j) (hj : j ≤ n) : 0 ≤ ψ (op3583_edge_basis k j) := by
      induction j using Nat.strong_induction_on with
      | h j hi =>
        cases j with
        | zero =>
          rw [show op3583_edge_basis k 0 = 0 by ext i; simp [op3583_edge_basis,op3583_slice],map_zero]
        | succ j =>
          exact op3583_planar_edge_sign k hk hk' j ψ (fun l hl => hi l hl (by omega)) (hb j hj)
    have hR : 0 ≤ ψ (op3583_square_map k n (op3583_planar_test k n)) := by
      have he := congrArg ψ (op3583_planar_residual k hk n)
      simp only [map_smul,smul_eq_mul] at he
      apply nonneg_of_mul_nonneg_right _ hk0
      rw [he]
      exact mul_nonneg (by positivity)
        (op3583_edge_iterate k hk n ψ (fun j hj => hE j hj.le)).1
    obtain ⟨v,hv,hg0,hg1,hg2⟩ := op3583_positive_square k hk0 n
    let g := fun l => ∑ i ∈ range (n+1), v i * v (i+l)
    let t := op3583_planar_test k n
    let b := t n / g n
    have ht : 0 ≤ t n := by
      simp only [t,op3583_planar_test,op3583_slice,if_pos le_rfl]
      have h1 := (op3583_rising_step (k+1) (by positivity) (n-n)).1
      have h2 := (op3583_rising_step (k+1) (by positivity) (n+n)).1
      exact mul_nonneg (by linarith) (by positivity)
    have hb' : 0 ≤ b := div_nonneg ht hg0.le
    have h0 (i) (hi : i ≥ n) : (t-b • g) i = 0 := by
      rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      rcases eq_or_lt_of_le hi with he|he
      · rw [← he]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ hg0.ne').symm
      have h1 : g i = 0 := hg1 i he
      simp [h1,t,op3583_planar_test,op3583_slice,not_le.mpr he]
    have hh := hψ _ h0
    have h2 : op3583_square_map k n g = 0 := hg2
    rw [map_sub,map_smul,h2,smul_zero,sub_zero,map_sub,map_smul,smul_eq_mul] at hh
    change 0 ≤ φ t
    rw [← sub_add_cancel (φ t) (b*φ g),← hh]
    exact add_nonneg hR (mul_nonneg hb' (hf n le_rfl v hv hg2))

theorem op3583_trig_test (p k : ℕ) (hk : k ≤ p) (θ : ℝ) :
    let t := op3583_planar_test k (p-k)
    0 ≤ 2*(∑ l ∈ range (p+1), t l * Real.cos (l*θ)) - t 0 := by
  let φ : (ℕ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun t => 2*(∑ l ∈ range (p+1), t l * Real.cos (l*θ)) - t 0
      map_add' := by intro f g; simp only [Pi.add_apply,add_mul,sum_add_distrib]; ring
      map_smul' := by
        intro c f
        simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
        ring }
  by_cases h : k = 0
  · subst k
    let v := fun i : ℕ => if i ≤ p then (1:ℝ) else 0
    have h1 (j : ℕ) : op3583_rising 1 j = 1 := by
      unfold op3583_rising
      exact prod_eq_one fun i _ => by rw [add_comm,div_self (by positivity)]
    have he : op3583_planar_test 0 p = fun l => ∑ i ∈ range (p+1), v i * v (i+l) := by
      ext l
      simp only [op3583_planar_test,op3583_slice,zero_add,add_zero,h1,one_mul]
      by_cases hl : l ≤ p
      · rw [if_pos hl,mul_one]
        have hh : (p:ℝ)+1-l = ∑ _i ∈ range (p+1-l), (1:ℝ) := by
          simp [Nat.cast_sub (show l ≤ p+1 by omega)]
        rw [hh]
        trans ∑ i ∈ range (p+1-l), v i*v (i+l)
        · apply sum_congr rfl
          intro i hi
          have := mem_range.mp hi
          simp [v,show i ≤ p by omega,show i+l ≤ p by omega]
        exact sum_subset (range_mono (Nat.sub_le _ _)) fun i _ hi => by
          simp only [mem_range,not_lt] at hi
          simp [v,show ¬ i+l ≤ p by omega]
      rw [if_neg hl,mul_zero]
      exact (sum_eq_zero fun i _ => by simp [v,show ¬ i+l ≤ p by omega]).symm
    simp only [Nat.cast_zero,Nat.sub_zero,he]
    exact op3583_autocorrelation_nonneg θ p p le_rfl v (fun i hi => if_neg (not_le.mpr hi))
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have h2 : (k:ℝ) = 1 ∨ (2:ℝ) ≤ k := by
    rcases (show k = 1 ∨ 2 ≤ k by omega) with e|e
    · left; exact_mod_cast e
    · right; exact_mod_cast e
  apply op3583_planar_comparison k h1 h2 (p-k) φ
  intro j hj v hv g _
  exact op3583_autocorrelation_nonneg θ p j (by omega) v hv

def op3583_angular_action (d z : ℝ) (A : (ℝ → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  A (fun _ => 1) = 0 ∧
    (∀ n : ℕ, A (fun u => (1-u)^(n+1)) =
      ((n:ℝ)+1)*((n+d-1)*(1-z)^(n+1) - (2*n+d-1)*(1-z)^n)) ∧
    (∀ n : ℕ, A (fun u => u^(n+1)) =
      ((n:ℝ)+1)*((n+d-1)*z^(n+1) - n*z^(n-1)))

theorem op3583_circle_modes (p : ℕ) :
    ∃ H : ℕ → ℝ → ℝ,
      (∀ j : ℕ, ∀ x : ℝ, H j (Real.cos x) = Real.cos (j*x)) ∧
      (∀ j : ℕ, ∀ z A, op3583_angular_action 2 z A → A (H j) = (j:ℝ)^2 * H j z) ∧
      (∀ j ≤ p, ∃ c : ℕ → ℝ, ∀ u, H j u = ∑ l ∈ range (p+1), c l * (1-u)^l) := by
  let H := fun (j : ℕ) (u : ℝ) => (Polynomial.Chebyshev.T ℝ j).eval u
  refine ⟨H,?_,?_,?_⟩
  · intro j x
    simp only [H,Polynomial.Chebyshev.T_real_cos,Int.cast_natCast]
  · intro j z A ha
    have hv (P : Polynomial ℝ) :
        A (fun u => P.eval u) =
          z * P.derivative.eval z - (1-z^2) * P.derivative.derivative.eval z := by
      induction P using Polynomial.induction_on' with
      | add P Q hP hQ =>
        rw [show (fun u => (P+Q).eval u) = (fun u => P.eval u) + (fun u => Q.eval u) by
          ext u; simp,map_add,hP,hQ]
        simp only [map_add,Polynomial.eval_add]
        ring
      | monomial n b =>
        have hmono : (fun u : ℝ => Polynomial.eval u (Polynomial.C b * Polynomial.X ^ n)) =
            b • (fun u : ℝ => u^n) := by ext u; simp
        rw [← Polynomial.C_mul_X_pow_eq_monomial,hmono,map_smul,smul_eq_mul,
          Polynomial.derivative_C_mul_X_pow,Polynomial.derivative_C_mul_X_pow]
        cases n with
        | zero => simp [ha.1]
        | succ n =>
          rw [ha.2.2 n]
          simp only [Nat.add_sub_cancel,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
            Polynomial.eval_X,Nat.cast_add,Nat.cast_one]
          cases n with
          | zero => norm_num; ring
          | succ r =>
            simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
            ring
    unfold H
    rw [hv]
    have he := congrArg (Polynomial.eval z)
      (Polynomial.Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) (j:ℤ))
    simp only [Function.iterate_succ,Function.iterate_zero,Function.comp_apply,id_eq,
      Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_one,
      Polynomial.eval_X,Polynomial.eval_natCast,Int.cast_natCast] at he
    linarith
  · intro j hj
    let P := Polynomial.Chebyshev.T ℝ (j:ℤ)
    let Q := (1-Polynomial.X : Polynomial ℝ)
    have hQ : Q.natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hP : P.natDegree ≤ p := by simpa [P] using hj
    have h : (P.comp Q).natDegree < p+1 := by
      apply Nat.lt_succ_of_le
      exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul hP hQ).trans (by simp))
    refine ⟨(P.comp Q).coeff,fun u => ?_⟩
    rw [← Polynomial.eval_eq_sum_range' h,Polynomial.eval_comp]
    simp [P,Q,H]

theorem op3583_trig_step (k n l : ℕ) :
    (((n:ℝ)+1)^2-(l:ℝ)^2)*op3583_planar_test k (n+1) l =
      ((k:ℝ)+1)^2*op3583_planar_test (k+1:ℝ) n l := by
  have h (j : ℕ) : ((j:ℝ)+1)*op3583_rising ((k:ℝ)+1) (j+1) =
      ((k:ℝ)+1)*op3583_rising ((k:ℝ)+1+1) j :=
    (op3583_rising_step _ (by positivity : 0 < (k:ℝ)+1) j).2.1.trans
      (op3583_rising_step _ (by positivity : 0 < (k:ℝ)+1) j).2.2.symm
  by_cases hl : l ≤ n
  · simp only [op3583_planar_test,op3583_slice,if_pos hl,if_pos (show l ≤ n+1 by omega)]
    rw [show n+1-l = n-l+1 by omega,show n+1+l = n+l+1 by omega]
    have he := congrArg₂ (fun a b : ℝ => a*b) (h (n-l)) (h (n+l))
    rw [Nat.cast_sub hl,Nat.cast_add] at he
    push_cast
    linear_combination ((n:ℝ)+k+2-l) * he
  by_cases h' : l = n+1
  · subst l
    simp [op3583_planar_test,op3583_slice]
  simp [op3583_planar_test,op3583_slice,hl,show ¬l ≤ n+1 by omega]

def op3583_angular_ladder (d : ℝ) (p D : ℕ) : Prop :=
  ∃ (K : ℕ → ℝ → ℝ) (c : ℕ → ℝ),
    (∀ u, K 0 u = ∑ j ∈ range (p+1), c j * (1-u)^j) ∧ K 0 1 = (D:ℝ) ∧
    (∀ k < p, ∀ z A, op3583_angular_action d z A →
      K (k+1) z = ((p:ℝ)-k)*((p:ℝ)-k+d-2)*K k z - A (K k)) ∧
    (∀ k ≤ p, ∀ z : ℝ, |z| ≤ 1 → 0 ≤ K k z) ∧
    K p 1 = ∏ k ∈ range p, ((p:ℝ)-k)*((p:ℝ)-k+d-2)

theorem op3583_planar_ladder (p : ℕ) : op3583_angular_ladder 2 p (p+1) := by
  obtain ⟨H,hcos,hact,hex⟩ := op3583_circle_modes p
  let t := fun k : ℕ => op3583_planar_test (k:ℝ) (p-k)
  let b := fun k : ℕ => (∏ i ∈ range k, ((i:ℝ)+1)^2) / ((p:ℝ)+1)
  let w := fun k l : ℕ => b k * t k l * (if l = 0 then 1 else 2)
  let K := fun k : ℕ => ∑ l ∈ range (p+1), w k l • H l
  have he (k : ℕ) (θ : ℝ) : K k (Real.cos θ) = b k *
      (2*(∑ l ∈ range (p+1), t k l * Real.cos (l*θ)) - t k 0) := by
    have hw (l : ℕ) : (w k l • H l) (Real.cos θ) =
        b k * (2*(t k l*Real.cos (l*θ)) - (if l = 0 then t k 0 else 0)) := by
      simp only [Pi.smul_apply,smul_eq_mul,w,hcos]
      by_cases hl : l = 0
      · rw [hl,if_pos rfl,if_pos rfl,Nat.cast_zero,zero_mul,Real.cos_zero]; ring
      rw [if_neg hl,if_neg hl]; ring
    unfold K
    rw [Finset.sum_apply]
    simp_rw [hw]
    rw [← mul_sum,sum_sub_distrib,← mul_sum]
    simp
  have htop (l) (hl : l ≤ p) : t 0 l = (p:ℝ)+1-l := by
    have h1 (j : ℕ) : op3583_rising 1 j = 1 := by
      unfold op3583_rising
      exact prod_eq_one fun i _ => by rw [add_comm,div_self (by positivity)]
    simp [t,op3583_planar_test,op3583_slice,hl,h1]
  have hc : ∀ j, ∃ c : ℕ → ℝ, j ≤ p → ∀ u, H j u = ∑ l ∈ range (p+1), c l * (1-u)^l := by
    intro j
    by_cases hj : j ≤ p
    · obtain ⟨c,hc⟩ := hex j hj
      exact ⟨c,fun _ => hc⟩
    exact ⟨0,fun h => (hj h).elim⟩
  choose c hc using hc
  refine ⟨K,(fun i => ∑ j ∈ range (p+1), w 0 j*c j i),?_,?_,?_,?_,?_⟩
  · intro u
    unfold K
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [hc j (by simpa using hj),mul_sum]
    exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  · have ht : 2 * ∑ l ∈ range (p+1), t 0 l = ((p:ℝ)+1)*((p:ℝ)+2) := by
      rw [two_mul]
      conv_lhs =>
        rhs
        rw [← sum_range_reflect (t 0) (p+1)]
      rw [← sum_add_distrib]
      trans ∑ _l ∈ range (p+1), ((p:ℝ)+2)
      · apply sum_congr rfl
        intro l hl
        have hl' : l ≤ p := by simpa using hl
        rw [htop _ hl',Nat.add_sub_cancel,htop _ (Nat.sub_le _ _),Nat.cast_sub hl']
        ring
      simp; ring
    have h := he 0 0
    simp only [Real.cos_zero,mul_zero,mul_one] at h
    rw [h,ht,htop 0 (by omega)]
    simp only [b,range_zero,prod_empty,Nat.cast_zero,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  · intro k hk z A ha
    have hb : b (k+1) = b k*((k:ℝ)+1)^2 := by
      unfold b
      rw [prod_range_succ]; ring
    have hw (j) : w (k+1) j =
        (((p:ℝ)-k)*((p:ℝ)-k+2-2)-(j:ℝ)^2)*w k j := by
      have hi := op3583_trig_step k (p-(k+1)) j
      rw [show p-(k+1)+1 = p-k by omega,Nat.cast_sub hk,Nat.cast_succ] at hi
      unfold w t
      rw [hb,Nat.cast_add,Nat.cast_one]
      linear_combination -(b k * (if j = 0 then (1:ℝ) else 2)) * hi
    unfold K
    rw [Finset.sum_apply,Finset.sum_apply,map_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [Pi.smul_apply,Pi.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,hw,hact j z A ha]
    ring
  · intro k hk z hz
    obtain ⟨hl,hr⟩ := abs_le.mp hz
    rw [← Real.cos_arccos hl hr,he]
    exact mul_nonneg (by unfold b; positivity) (op3583_trig_test p k hk _)
  · have h := he p 0
    simp only [Real.cos_zero,mul_zero,mul_one] at h
    rw [h,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · have ht : t p 0 = (p:ℝ)+1 := by simp [t,op3583_planar_test,op3583_slice,op3583_rising]
      rw [ht]
      unfold b
      rw [show 2*((p:ℝ)+1)-((p:ℝ)+1) = (p:ℝ)+1 by ring,div_mul_cancel₀ _ (by positivity)]
      rw [← prod_range_reflect (fun i => ((i:ℝ)+1)^2) p]
      apply prod_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [Nat.cast_sub (by omega : i ≤ p-1),Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
      ring
    intro i _ hne
    simp [t,op3583_planar_test,op3583_slice,hne]

noncomputable def op3583_radial_rec (j : ℕ) : ℝ → ℝ → ℝ × ℝ :=
  Nat.rec (motive := fun _ => ℝ → ℝ → ℝ × ℝ)
    (fun _ _ => (1,0)) (fun k F b t =>
      ((b*t*(F (b-2) t).1 - (t^2-1)*(F (b-2) t).2) / (b-k),
       ((k:ℝ)+1)*(F (b-2) t).1)) j

noncomputable def op3583_expansion_coefficient (d : ℝ) (p j : ℕ) (t : ℝ) : ℝ :=
  (p.choose j : ℝ) * (op3583_radial_rec j (2*p+d-3) t).1

theorem op3583_radial_rec_ode (j : ℕ) (b : ℝ) (hb : 2*(j : ℝ)-1 ≤ b)
    (t : ℝ) (ht : 1 ≤ t) :
    let P := fun u => (op3583_radial_rec j b u).1
    let Q := fun u => (op3583_radial_rec j b u).2
    0 < P t ∧ 0 ≤ Q t ∧ t * Q t ≤ j * P t ∧ HasDerivAt P (Q t) t ∧
      ∃ v : ℝ, HasDerivAt Q v t ∧
        (t^2-1)*v = b*t*Q t - (j : ℝ)*(b+1-j)*P t := by
  induction j generalizing b with
  | zero =>
    dsimp only [op3583_radial_rec,Nat.rec]
    refine ⟨by norm_num,by norm_num,by norm_num,hasDerivAt_const t 1,0,
      hasDerivAt_const t 0,by norm_num⟩
  | succ j ih =>
    have h : 2*(j : ℝ)+1 ≤ b := by push_cast at hb; linarith
    have hbj : 0 < b-j := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have htp : 0 < t := by linarith
    let P := fun u => (op3583_radial_rec j (b-2) u).1
    let Q := fun u => (op3583_radial_rec j (b-2) u).2
    obtain ⟨hp,hq,hbq,hp',v,hq',hv⟩ := ih (b-2) (by linarith)
    change 0 < P t at hp
    change 0 ≤ Q t at hq
    change t * Q t ≤ j * P t at hbq
    change HasDerivAt P (Q t) t at hp'
    change HasDerivAt Q v t at hq'
    change (t^2-1)*v = (b-2)*t*Q t - (j : ℝ)*(b-2+1-j)*P t at hv
    let U := fun u => (b*u*P u - (u^2-1)*Q u) / (b-j)
    let V := fun u => ((j : ℝ)+1)*P u
    have hu : t*P t ≤ U t := by
      unfold U
      rw [le_div_iff₀ hbj]
      linarith [mul_le_mul_of_nonneg_left hbq htp.le]
    have hder : HasDerivAt U (V t) t := by
      have a := (((hasDerivAt_const_mul (x := t) b).mul hp').sub
        ((((hasDerivAt_id' t).pow 2).sub_const 1).mul hq')).div_const (b-j)
      convert! a using 1
      unfold V
      rw [eq_div_iff hbj.ne']
      push_cast
      simp only [Pi.pow_apply]
      linarith
    change 0 < U t ∧ 0 ≤ V t ∧ t * V t ≤ (↑(j+1) : ℝ) * U t ∧ HasDerivAt U (V t) t ∧
      ∃ w : ℝ, HasDerivAt V w t ∧
        (t^2-1)*w = b*t*V t - (↑(j+1) : ℝ)*(b+1-↑(j+1))*U t
    push_cast
    refine ⟨(mul_pos htp hp).trans_le hu,by unfold V; positivity,?_,hder,_,
      hp'.const_mul ((j : ℝ)+1),?_⟩
    · unfold V
      linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ (j : ℝ)+1 by positivity)]
    · dsimp only [U,V]
      rw [show b + 1 - ((j : ℝ)+1) = b-j by ring]
      field_simp
      ring

theorem op3583_expansion_coefficient_step (d : ℝ) (hd : 2 ≤ d)
    (p j : ℕ) (hj : j ≤ p) :
    (∀ t ≥ 1, HasDerivAt (op3583_expansion_coefficient d (p+1) (j+1))
      (((p:ℝ)+1)*op3583_expansion_coefficient d p j t) t) ∧
    op3583_expansion_coefficient d (p+1) (j+1) 1 * (((p:ℝ)+1)*(p+d-1) -
      ((p:ℝ)-j)*(p-j+d-2)) =
    ((p:ℝ)+1)*(2*p+d-1)*op3583_expansion_coefficient d p j 1 := by
  let b := 2*((p:ℝ)+1)+d-3
  have he : b-2 = 2*(p:ℝ)+d-3 := by unfold b; ring
  have hj' : (j:ℝ) ≤ p := by exact_mod_cast hj
  have h : ((p:ℝ)+1)*(p.choose j:ℝ) = ((p+1).choose (j+1):ℝ)*(j+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq p j
  constructor
  · intro t ht
    have hp : 2*((j+1:ℕ):ℝ)-1 ≤ 2*((p+1:ℕ):ℝ)+d-3 := by push_cast; linarith
    have H := (op3583_radial_rec_ode (j+1) _ hp t ht).2.2.2.1
    unfold op3583_expansion_coefficient
    convert! H.const_mul (((p+1).choose (j+1)):ℝ) using 1
    change _ = _ * (((j:ℝ)+1) * (op3583_radial_rec j (2*((p+1:ℕ):ℝ)+d-3-2) t).1)
    push_cast
    rw [show 2*((p:ℝ)+1)+d-3-2 = 2*(p:ℝ)+d-3 from he,← mul_assoc,h]
    ring
  have hb : 0 < b-j := by unfold b; linarith
  unfold op3583_expansion_coefficient
  rw [Nat.cast_add,Nat.cast_one]
  change _ * ((b*1*(op3583_radial_rec j (b-2) 1).1 -
    ((1:ℝ)^2-1)*(op3583_radial_rec j (b-2) 1).2)/(b-j)) * _ = _
  rw [he,show ((p:ℝ)+1)*(p+d-1) - ((p:ℝ)-j)*(p-j+d-2) =
    (j+1)*(b-j) by unfold b; ring]
  rw [show 2*(p:ℝ)+d-1 = b by unfold b; ring]
  field_simp
  linear_combination -(b * (op3583_radial_rec j (2*p+d-3) 1).1) * h

theorem op3583_all_degree_expansion (d : ℝ) (hd : 2 ≤ d) (p : ℕ) :
    ∃ H : ℕ → ℝ → ℝ, H 0 = (fun _ => 1) ∧
      (∀ m ≤ p, ∀ z A, op3583_angular_action d z A →
        A (H m) = (m:ℝ)*(m+d-2)*H m z) ∧
      (∀ m ≤ p, ∀ t ≥ 1, ∀ u : ℝ, (t-u)^m =
        ∑ j ∈ range (m+1), op3583_expansion_coefficient d m j t * H (m-j) u) := by
  let C := op3583_expansion_coefficient d
  have cz (n : ℕ) (t : ℝ) : C n 0 t = 1 := by
    simp [C,op3583_expansion_coefficient,op3583_radial_rec]
  induction p with
  | zero =>
    refine ⟨fun _ _ => 1,rfl,?_,?_⟩
    · intro m hm z A hA
      obtain rfl := Nat.eq_zero_of_le_zero hm
      simpa using hA.1
    · intro m hm t _ u
      obtain rfl := Nat.eq_zero_of_le_zero hm
      simp [op3583_expansion_coefficient,op3583_radial_rec]
  | succ p ih =>
    obtain ⟨H,h0,hA,hpow⟩ := ih
    let F := fun t u : ℝ => (t-u)^(p+1) -
      ∑ j ∈ range (p+1), C (p+1) (j+1) t * H (p-j) u
    let G := fun m => if m = p+1 then F 1 else H m
    have he (m) (hm : m ≤ p) : G m = H m := if_neg (by omega)
    refine ⟨G,(he 0 (by omega)).trans h0,?_,?_⟩
    · intro m hm z A ha
      rcases Nat.eq_or_lt_of_le hm with rfl|hm
      swap
      · rw [he m (by omega)]
        exact hA m (by omega) z A ha
      rw [show G (p+1) = F 1 from if_pos rfl]
      have hF : F 1 = (fun u => (1-u)^(p+1)) -
          ∑ j ∈ range (p+1), C (p+1) (j+1) 1 • H (p-j) := by
        ext u
        simp [F,Finset.sum_apply]
      rw [hF,map_sub,ha.2.1,map_sum,Pi.sub_apply,Finset.sum_apply]
      simp only [map_smul,smul_eq_mul,Pi.smul_apply,Nat.cast_add,Nat.cast_one]
      conv_rhs => rw [mul_sub]
      rw [mul_sub,← mul_assoc _ _ ((1-z)^p),hpow p le_rfl 1 le_rfl z]
      simp only [mul_sum]
      rw [sub_sub]
      apply congrArg₂ (· - ·)
      · ring
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have hj' : j ≤ p := by simpa using hj
      rw [hA _ (by omega) z A ha,Nat.cast_sub hj']
      unfold C
      linear_combination -H (p-j) z * (op3583_expansion_coefficient_step d hd p j hj').2
    intro m hm t ht u
    rcases Nat.eq_or_lt_of_le hm with rfl|hm
    swap
    · rw [hpow m (by omega) t ht u]
      apply sum_congr rfl
      intro j _
      rw [he _ (by omega)]
    have hder (s : ℝ) (hs : 1 ≤ s) : HasDerivAt (fun v => F v u) 0 s := by
      have h1 : HasDerivAt (fun v => (v-u)^(p+1)) (((p:ℝ)+1)*(s-u)^p) s := by
        simpa using (((hasDerivAt_id' s).sub_const u).fun_pow (p+1))
      have h2 (j) (hj : j ∈ range (p+1)) :
          HasDerivAt (fun v => C (p+1) (j+1) v * H (p-j) u)
            ((((p:ℝ)+1)*C p j s) * H (p-j) u) s :=
        ((op3583_expansion_coefficient_step d hd p j (by simpa using hj)).1 s hs).mul_const _
      convert! h1.sub (HasDerivAt.fun_sum h2) using 1
      rw [hpow p le_rfl s hs u,mul_sum]
      simp only [C,mul_assoc,sub_self]
    have hconst : F t u = F 1 u := by
      have mono : MonotoneOn (fun v => F v u) (Set.Ici 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ici _) (fun v hv => (hder v hv).continuousAt.continuousWithinAt)
          (fun v hv => (hder v (interior_subset hv)).differentiableAt.differentiableWithinAt)
          (fun v hv => (hder v (interior_subset hv)).deriv.ge)
      have anti : AntitoneOn (fun v => F v u) (Set.Ici 1) :=
        antitoneOn_of_deriv_nonpos (convex_Ici _) (fun v hv => (hder v hv).continuousAt.continuousWithinAt)
          (fun v hv => (hder v (interior_subset hv)).differentiableAt.differentiableWithinAt)
          (fun v hv => (hder v (interior_subset hv)).deriv.le)
      exact le_antisymm (anti (Set.mem_Ici.mpr le_rfl) ht ht) (mono (Set.mem_Ici.mpr le_rfl) ht ht)
    rw [sum_range_succ',Nat.sub_zero,show G (p+1) = F 1 from if_pos rfl,← hconst,
      show op3583_expansion_coefficient d (p+1) 0 t = 1 from cz _ _,one_mul]
    simp_rw [Nat.add_sub_add_right,fun j => he (p-j) (by omega)]
    dsimp only [F,C]
    ring

theorem op3583_linear_derivative :
    ∃ D : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ),
      ∀ (f : ℝ → ℝ) (x y : ℝ), HasDerivAt f y x → D f x = y := by
  have aux (x : ℝ) : ∃ T : (ℝ → ℝ) →ₗ[ℝ] ℝ,
      ∀ (f : ℝ → ℝ) (y : ℝ), HasDerivAt f y x → T f = y := by
    let S : Submodule ℝ (ℝ → ℝ) :=
      { carrier := {f | DifferentiableAt ℝ f x}
        zero_mem' := differentiableAt_const _
        add_mem' := fun {_ _} hf hg => DifferentiableAt.add hf hg
        smul_mem' := fun c _ hf => DifferentiableAt.const_smul hf c }
    let T : S →ₗ[ℝ] ℝ :=
      { toFun := fun f => deriv (f : ℝ → ℝ) x
        map_add' := fun f g => ((DifferentiableAt.hasDerivAt f.property).add
          (DifferentiableAt.hasDerivAt g.property)).deriv
        map_smul' := fun c f => ((DifferentiableAt.hasDerivAt f.property).const_smul c).deriv }
    obtain ⟨U,hU⟩ := T.exists_extend
    refine ⟨U,fun f y h => ?_⟩
    let u : S := ⟨f,h.differentiableAt⟩
    exact (LinearMap.congr_fun hU u).trans h.deriv
  choose T ht using aux
  exact ⟨LinearMap.pi T,fun f x y h => ht x f y h⟩

theorem op3583_angular_action_exists (d t : ℝ) :
    ∃ B : (ℝ → ℝ) →ₗ[ℝ] ℝ, op3583_angular_action d t B := by
  obtain ⟨D,hD⟩ := op3583_linear_derivative
  let B : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => (d-1)*(t*D f t) - (1-t^2)*D (D f) t
      map_add' := by intros; simp only [map_add,Pi.add_apply]; ring
      map_smul' := by intros; simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  have h (f g : ℝ → ℝ) (b : ℝ) (hf : ∀ s, HasDerivAt f (g s) s) (hg : HasDerivAt g b t) :
      B f = (d-1)*(t*g t) - (1-t^2)*b := by
    have he : D f = g := funext fun s => hD _ _ _ (hf s)
    change (d-1)*(t*D f t) - (1-t^2)*D (D f) t = _
    rw [he,hD _ _ _ hg]
  refine ⟨B,?_,?_,?_⟩
  · rw [h _ (fun _ => 0) 0 (fun s => hasDerivAt_const s _) (hasDerivAt_const t _)]
    ring
  · intro n
    let g := fun s : ℝ => ((n:ℝ)+1)*(1-s)^n * (-1)
    have h1 (s : ℝ) : HasDerivAt (fun u => (1-u)^(n+1)) (g s) s := by
      simpa [g] using (((hasDerivAt_id' s).const_sub 1).fun_pow (n+1))
    have h2 := ((((hasDerivAt_id' t).const_sub 1).fun_pow n).const_mul ((n:ℝ)+1)).mul_const (-1)
    rw [h _ g _ h1 h2]
    dsimp only [g]
    cases n <;> simp [pow_succ] <;> ring
  · intro n
    let g := fun s : ℝ => ((n:ℝ)+1)*s^n
    have h1 (s : ℝ) : HasDerivAt (fun u => u^(n+1)) (g s) s := by
      simpa [g] using ((hasDerivAt_id' s).fun_pow (n+1))
    have h2 := ((hasDerivAt_id' t).fun_pow n).const_mul ((n:ℝ)+1)
    rw [h _ g _ h1 h2]
    dsimp only [g]
    cases n <;> simp [pow_succ]
    ring

theorem op3583_ladder_weights {p D : ℕ} {d : ℝ} (hd : 2 ≤ d)
    (h : op3583_angular_ladder d p D)
    (H : ℕ → ℝ → ℝ) (h0 : H 0 = fun _ => 1)
    (hact : ∀ m ≤ p, ∀ z A, op3583_angular_action d z A →
      A (H m) = (m:ℝ)*(m+d-2)*H m z)
    (hexp : ∀ m ≤ p, ∀ u : ℝ, (1-u)^m =
      ∑ j ∈ range (m+1), op3583_expansion_coefficient d m j 1 * H (m-j) u) :
    ∃ b : ℕ → ℝ, b p = 1 ∧
      (∑ j ∈ range (p+1), b j * H (p-j) 1) = (D:ℝ) ∧
      ∀ z : ℝ, |z| ≤ 1 → ∀ k ≤ p, 0 ≤ ∑ j ∈ range (p+1), b j * H (p-j) z *
        ∏ l ∈ range k, (((j:ℝ)-l)*(2*p+d-2-j-l)) := by
  obtain ⟨K,c,hc,hD,hstep,hpos,hend⟩ := h
  let a := fun m l : ℕ => if l ≤ m then c m * op3583_expansion_coefficient d m (m-l) 1 else 0
  let b := fun j => ∑ m ∈ range (p+1), a m (p-j)
  have hinit (z : ℝ) : K 0 z = ∑ j ∈ range (p+1), b j * H (p-j) z := by
    rw [hc]
    simp only [b,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro m hm
    have hm' : m ≤ p := by simpa using hm
    rw [hexp _ hm' z,mul_sum]
    have refl (n : ℕ) (f : ℕ → ℝ) : ∑ j ∈ range (n+1), f (n-j) = ∑ j ∈ range (n+1), f j :=
      sum_range_reflect f (n+1)
    rw [refl p (fun l => a m l * H l z)]
    trans ∑ j ∈ range (m+1), a m j * H j z
    · rw [← refl m (fun l => a m l * H l z)]
      apply sum_congr rfl
      intro j hj
      have hj' : j ≤ m := by simpa using hj
      simp only [a,if_pos (Nat.sub_le m j),Nat.sub_sub_self hj',mul_assoc]
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have h : ¬j ≤ m := by simpa using hj
    simp [a,h]
  let M := fun j k : ℕ => ∏ l ∈ range k, (((j:ℝ)-l)*(2*p+d-2-j-l))
  have hf (k : ℕ) (hk : k ≤ p) (z : ℝ) :
      K k z = ∑ j ∈ range (p+1), b j * H (p-j) z * M j k := by
    induction k generalizing z with
    | zero => simpa [M] using hinit z
    | succ k ih =>
      have hK : K k = ∑ j ∈ range (p+1), (b j * M j k) • H (p-j) := by
        ext u
        rw [ih (by omega) u,Finset.sum_apply]
        exact sum_congr rfl fun i _ => by rw [Pi.smul_apply,smul_eq_mul]; ring
      obtain ⟨A,ha⟩ := op3583_angular_action_exists d z
      rw [hstep k hk z A ha,hK,Finset.sum_apply,map_sum,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      have hj' : j ≤ p := by simpa using hj
      rw [map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hact _ (by omega) z A ha,Nat.cast_sub hj']
      unfold M
      rw [prod_range_succ]
      ring
  refine ⟨b,?_,(hinit _).symm.trans hD,fun z hz k hk => (hpos k hk z hz).trans_eq (hf k hk z)⟩
  rw [hf p le_rfl 1,sum_eq_single_of_mem p (mem_range.mpr (by omega))] at hend
  · rw [Nat.sub_self,h0,mul_one] at hend
    have hM : M p p = ∏ k ∈ range p, ((p:ℝ)-k)*((p:ℝ)-k+d-2) := by
      exact prod_congr rfl fun k _ => by ring
    rw [hM] at hend
    have hp : 0 < ∏ k ∈ range p, ((p:ℝ)-k)*((p:ℝ)-k+d-2) := by
      refine prod_pos fun k hk => ?_
      have hk' : (k:ℝ) < p := by exact_mod_cast mem_range.mp hk
      exact mul_pos (by linarith) (by linarith)
    exact mul_right_cancel₀ hp.ne' (hend.trans (one_mul _).symm)
  · intro j hj hne
    have hj' := mem_range.mp hj
    have hm : M j p = 0 :=
      prod_eq_zero (mem_range.mpr (show j < p by omega)) (by simp)
    rw [hm,mul_zero]

theorem op3583_tangent_action {d : ℕ} {x w : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : inner ℝ x w = 0) :
    ∃ A : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] ℝ,
      (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ∀ c : ℝ, (∀ a, ‖a‖ = 1 → f a = c) → A f = 0) ∧
      ∀ (v : EuclideanSpace ℝ (Fin d)) (f g : ℝ → ℝ) (b : ℝ),
        (∀ t, HasDerivAt f (g t) t) → HasDerivAt g b (inner ℝ x v) →
        A (fun a => f (inner ℝ a v)) =
          inner ℝ x v * g (inner ℝ x v) - (inner ℝ w v)^2 * b := by
  obtain ⟨D,hD⟩ := op3583_linear_derivative
  let C (t : ℝ) := Real.cos t • x + Real.sin t • w
  have hc (t : ℝ) : ‖C t‖ = 1 := by
    have hsq : ‖C t‖^2 = 1 := by
      unfold C
      rw [norm_add_sq_real,norm_smul,norm_smul,hx,hw,
        real_inner_smul_left,real_inner_smul_right,ho,Real.norm_eq_abs,Real.norm_eq_abs]
      nlinarith [Real.sin_sq_add_cos_sq t, sq_abs (Real.sin t), sq_abs (Real.cos t)]
    nlinarith [norm_nonneg (C t)]
  let L : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (ℝ → ℝ) :=
    { toFun := fun f t => f (C t), map_add' := by intros; rfl, map_smul' := by intros; rfl }
  refine ⟨-((LinearMap.proj (R := ℝ) 0).comp (D.comp (D.comp L))),?_,?_⟩
  · intro f c h
    have hf : L f = fun _ => c := funext (fun t => h _ (hc t))
    have hz : D (fun _ => c) = fun _ => 0 := funext (fun t => hD _ _ _ (hasDerivAt_const t c))
    change -(D (D (L f)) 0) = 0
    rw [hf,hz,hD _ _ _ (hasDerivAt_const (0:ℝ) (0:ℝ)),neg_zero]
  intro v f g b hf hg
  let z := inner ℝ x v
  let y := inner ℝ w v
  let F := fun t => Real.cos t * z + Real.sin t * y
  let G := fun t => -Real.sin t * z + Real.cos t * y
  have hF (t : ℝ) : HasDerivAt F (G t) t :=
    ((Real.hasDerivAt_cos t).mul_const z).add ((Real.hasDerivAt_sin t).mul_const y)
  have hG : HasDerivAt G (-z) 0 := by
    convert! (((Real.hasDerivAt_sin 0).neg.mul_const z).add
      ((Real.hasDerivAt_cos 0).mul_const y)) using 1
    simp
  have he : L (fun a => f (inner ℝ a v)) = f ∘ F := by
    ext t
    change f (inner ℝ (C t) v) = _
    simp [C,inner_add_left,real_inner_smul_left,F,z,y]
  have h1 : D (f ∘ F) = fun t => g (F t) * G t :=
    funext (fun t => hD _ t _ ((hf (F t)).comp t (hF t)))
  have hz : F 0 = z := by simp [F]
  have hy : G 0 = y := by simp [G]
  have h2 : HasDerivAt (fun t => g (F t) * G t) (b * G 0 * G 0 + g (F 0) * -z) 0 :=
    (hg.comp_of_eq 0 (hF 0) hz.symm).mul hG
  change -(D (D (L (fun a => f (inner ℝ a v)))) 0) = z * g z - y^2 * b
  rw [he,h1,hD _ _ _ h2,hz,hy]
  ring

theorem op3583_all_degree_sphere {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) :
    ∃ A : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] ℝ,
      (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ∀ c : ℝ, (∀ a, ‖a‖ = 1 → f a = c) → A f = 0) ∧
      ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        ∃ B : (ℝ → ℝ) →ₗ[ℝ] ℝ, op3583_angular_action d (inner ℝ x v) B ∧
          ∀ f, A (fun a => f (inner ℝ a v)) = B f := by
  let e := fun i : Fin d => EuclideanSpace.single i (1 : ℝ)
  let z := fun i => e i - x i • x
  have hz (i : Fin d) : ‖z i‖^2 = 1 - x i^2 := by
    simp [z,e,norm_sub_sq_real,norm_smul,hx,
      EuclideanSpace.inner_single_left,Real.norm_eq_abs]
    ring
  have hsum : ∑ i, ‖z i‖^2 = (d:ℝ)-1 := by
    simp_rw [hz]
    rw [sum_sub_distrib,← EuclideanSpace.real_norm_sq_eq,hx]
    simp
  have hproj (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) :
      ∑ i, (inner ℝ (z i) v)^2 = 1-(inner ℝ x v)^2 := by
    have he : ∑ i, x i * v i = inner ℝ x v := by
      rw [PiLp.inner_apply]
      simp [RCLike.inner_apply,mul_comm]
    trans ∑ i, (v i^2 - (2 * inner ℝ x v) * (x i * v i) + (inner ℝ x v)^2 * x i^2)
    · apply sum_congr rfl
      intro i _
      simp [z,e,inner_sub_left,real_inner_smul_left,EuclideanSpace.inner_single_left]
      ring
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,he,
      ← EuclideanSpace.real_norm_sq_eq,← EuclideanSpace.real_norm_sq_eq,hx,hv]
    ring
  have hc (i : Fin d) :
      ∃ A : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] ℝ,
        (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ∀ c : ℝ, (∀ a, ‖a‖ = 1 → f a = c) → A f = 0) ∧
        ∀ (v : EuclideanSpace ℝ (Fin d)) (f g : ℝ → ℝ) (b : ℝ),
          (∀ t, HasDerivAt f (g t) t) → HasDerivAt g b (inner ℝ x v) →
          A (fun a => f (inner ℝ a v)) =
            ‖z i‖^2*(inner ℝ x v * g (inner ℝ x v)) - (inner ℝ (z i) v)^2 * b := by
    by_cases hi : z i = 0
    · exact ⟨0,by simp,by simp [hi]⟩
    have hi' := norm_pos_iff.mpr hi
    let w := ‖z i‖⁻¹ • z i
    have hw : ‖w‖ = 1 := by
      rw [show w = ‖z i‖⁻¹ • z i from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hi'.ne']
    have ho : inner ℝ x w = 0 := by
      simp [w,z,e,real_inner_smul_right,inner_sub_right,
        hx,EuclideanSpace.inner_single_right]
    obtain ⟨A,hA,hB⟩ := op3583_tangent_action hx hw ho
    refine ⟨‖z i‖^2 • A,fun f c h => by simp [hA f c h],?_⟩
    intro v f g b hf hg
    rw [LinearMap.smul_apply,smul_eq_mul,hB v f g b hf hg]
    unfold w
    rw [real_inner_smul_left]
    field_simp
  choose A hA hB using hc
  refine ⟨∑ i, A i,?_,?_⟩
  · intro f c h
    simp [LinearMap.sum_apply,fun i => hA i f c h]
  intro v hv
  let L : (ℝ → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) :=
    { toFun := fun f a => f (inner ℝ a v), map_add' := by intros; rfl, map_smul' := by intros; rfl }
  let B := (∑ i, A i).comp L
  let t := inner ℝ x v
  have h (f g : ℝ → ℝ) (b : ℝ) (hf : ∀ s, HasDerivAt f (g s) s) (hg : HasDerivAt g b t) :
      B f = ((d:ℝ)-1)*(t*g t) - (1-t^2)*b := by
    change (∑ i, A i) (fun a => f (inner ℝ a v)) = _
    rw [LinearMap.sum_apply]
    simp_rw [fun i => hB i v f g b hf hg]
    rw [sum_sub_distrib,← sum_mul,← sum_mul,hsum,hproj v hv]
  refine ⟨B,⟨?_,?_,?_⟩,fun _ => rfl⟩
  · change (∑ i, A i) (fun _ => (1:ℝ)) = 0
    simp [LinearMap.sum_apply,fun i => hA i (fun _ => 1) 1 (fun _ _ => rfl)]
  · intro n
    let g := fun s : ℝ => ((n:ℝ)+1)*(1-s)^n * (-1)
    have h1 (s : ℝ) : HasDerivAt (fun u => (1-u)^(n+1)) (g s) s := by
      simpa [g] using (((hasDerivAt_id' s).const_sub 1).fun_pow (n+1))
    have h2 := ((((hasDerivAt_id' t).const_sub 1).fun_pow n).const_mul ((n:ℝ)+1)).mul_const (-1)
    rw [h _ g _ h1 h2]
    dsimp only [g,t]
    cases n <;> simp [pow_succ] <;> ring
  · intro n
    let g := fun s : ℝ => ((n:ℝ)+1)*s^n
    have h1 (s : ℝ) : HasDerivAt (fun u => u^(n+1)) (g s) s := by
      simpa [g] using ((hasDerivAt_id' s).fun_pow (n+1))
    have h2 := ((hasDerivAt_id' t).fun_pow n).const_mul ((n:ℝ)+1)
    rw [h _ g _ h1 h2]
    dsimp only [g,t]
    cases n <;> simp [pow_succ]
    ring

noncomputable def op3583_radial_term (d : ℝ) (p j : ℕ) (t : ℝ) : ℝ :=
  (op3583_radial_rec j (2*p+d-3) t).1

theorem op3583_all_degree_moments {ι : Type} [Fintype ι] {d p : ℕ} (hd : 2 ≤ d)
    (H : ℕ → ℝ → ℝ) (h0 : H 0 = fun _ => 1)
    (hact : ∀ m ≤ p, ∀ z A, op3583_angular_action d z A →
      A (H m) = (m:ℝ)*(m+d-2)*H m z)
    (hexp : ∀ t ≥ 1, ∀ u : ℝ, (t-u)^p =
      ∑ j ∈ range (p+1), op3583_expansion_coefficient d p j t * H (p-j) u)
    (v : ι → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (r : ι → ℝ) (t : ι → ℝ) (ht : ∀ i, 1 ≤ t i)
    (hc : ∃ K : ℝ, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, (r i)^p * (t i - inner ℝ u (v i))^p) = K) :
    ∀ j < p, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, (r i)^p * op3583_radial_term d p j (t i) * H (p-j) (inner ℝ u (v i))) = 0 := by
  classical
  let F := fun l : Fin p =>
    ∑ i, ((r i)^p * op3583_radial_term d p l (t i)) •
      (fun u => H (p-l.val) (inner ℝ u (v i)))
  let L := fun l : Fin p => ((p-l.val:ℕ):ℝ)*(((p-l.val:ℕ):ℝ)+d-2)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hlt₀ (i : Fin p) : 0 < ((p-i.val:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt i.isLt
  have hL : Function.Injective L := by
    intro i j he
    have hi := hlt₀ i
    have hj := hlt₀ j
    apply Fin.ext
    suffices ((p-i.val:ℕ):ℝ) = ((p-j.val:ℕ):ℝ) by
      have hh : p-i.val = p-j.val := by exact_mod_cast this
      omega
    unfold L at he
    rcases lt_trichotomy ((p-i.val:ℕ):ℝ) ((p-j.val:ℕ):ℝ) with h|h|h
    · nlinarith
    · exact h
    · nlinarith
  have step (s : Finset (Fin p)) (a : Fin p → ℝ) (K : ℝ)
      (h : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ∑ l ∈ s, a l * F l u = K)
      (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
      ∑ l ∈ s, a l * L l * F l u = 0 := by
    obtain ⟨A,hA,hB⟩ := op3583_all_degree_sphere u hu
    have hF (l : Fin p) : A (F l) = L l * F l u := by
      simp only [F,map_sum,map_smul,smul_eq_mul,Finset.sum_apply,Pi.smul_apply,mul_sum]
      apply sum_congr rfl
      intro i _
      obtain ⟨B,ha,he⟩ := hB (v i) (hv i)
      rw [he (H (p-l.val)),hact _ (by omega) _ _ ha]
      unfold L
      ring
    have he := hA (∑ l ∈ s, a l • F l) K (by
      intro x hx
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h x hx)
    simpa only [map_sum,map_smul,smul_eq_mul,hF,mul_assoc] using he
  have elim (s : Finset (Fin p)) (a : Fin p → ℝ) (K : ℝ)
      (h : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ∑ l ∈ s, a l * F l u = K) :
      ∀ l ∈ s, ∀ u, ‖u‖ = 1 → a l * F l u = 0 := by
    induction s using Finset.induction_on generalizing a K with
    | empty => simp
    | @insert i s hi ih =>
      have hs (u) (hu : ‖u‖ = 1) :
          ∑ l ∈ s, (a l*(L l-L i))*F l u = -(L i*K) := by
        have ht := step _ _ _ h u hu
        have hm := h u hu
        rw [sum_insert hi] at ht hm
        trans (∑ l ∈ s, a l*L l*F l u) - L i * ∑ l ∈ s, a l*F l u
        · rw [mul_sum,← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by ring
        linear_combination ht - L i * hm
      have hg := ih (fun l => a l*(L l-L i)) _ hs
      have ht (l : Fin p) (hl : l ∈ s) (u) (hu : ‖u‖ = 1) : a l*F l u = 0 := by
        have hn : L l-L i ≠ 0 := sub_ne_zero.mpr (hL.ne (by rintro rfl; contradiction))
        apply mul_left_cancel₀ hn
        rw [mul_zero,← hg l hl u hu]
        ring
      intro l hl u hu
      rcases mem_insert.mp hl with rfl|hl
      · have hn := step _ _ _ h u hu
        rw [sum_insert hi,sum_eq_zero (fun k hk => show a k*L k*F k u = 0 by
          rw [mul_right_comm,ht k hk u hu,zero_mul]),add_zero,mul_right_comm] at hn
        exact (mul_eq_zero.mp hn).resolve_right (by exact (mul_pos (hlt₀ l) (by linarith [hlt₀ l] : 0 < ((p-l.val:ℕ):ℝ)+d-2)).ne')
      · exact ht l hl u hu
  let b := fun j : Fin p => (p.choose j.val:ℝ)
  obtain ⟨K,hK⟩ := hc
  have he (u) (hu : ‖u‖ = 1) :
      ∑ l, b l*F l u = K - ∑ i, (r i)^p * op3583_expansion_coefficient d p p (t i) := by
    rw [eq_sub_iff_add_eq,← hK u hu]
    simp only [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    rw [sum_comm,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [hexp _ (ht i),sum_range_succ,Nat.sub_self,h0,mul_one,mul_add,mul_sum,← Fin.sum_univ_eq_sum_range]
    congr 1
    apply sum_congr rfl
    intro j _
    unfold b op3583_expansion_coefficient op3583_radial_term
    ring
  intro j hj u hu
  let l : Fin p := ⟨j,hj⟩
  have hb : b l ≠ 0 := by unfold b l; exact_mod_cast (Nat.choose_pos hj.le).ne'
  have hm := (mul_eq_zero.mp (elim univ b _ he l (mem_univ _) u hu)).resolve_left hb
  simpa only [F,l,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hm

noncomputable def op3583_potential_row (d : ℝ) (p : ℕ) (w : ℕ → ℝ) (r s : ℝ) : ℝ :=
  (s^p)^2 + (r*s)^p * ∑ j ∈ range p,
    op3583_radial_term d p j ((r+r⁻¹)/2) / op3583_radial_term d p j ((s+s⁻¹)/2) * w j

theorem op3583_radial_term_pos {d : ℝ} (hd : 2 ≤ d) {p j : ℕ} (hj : j ≤ p)
    {t : ℝ} (ht : 1 ≤ t) : 0 < op3583_radial_term d p j t := by
  have hj' : (j:ℝ) ≤ p := by exact_mod_cast hj
  exact (op3583_radial_rec_ode j (2*p+d-3) (by linarith) t ht).1

theorem op3583_potential_row_diag {d : ℝ} (hd : 2 ≤ d) (p : ℕ) {w : ℕ → ℝ}
    (hw : w p = 1) {r : ℝ} (hr : 0 < r) :
    op3583_potential_row d p w r r = (r^p)^2 * ∑ j ∈ range (p+1), w j := by
  have ht : 1 ≤ (r+r⁻¹)/2 := by field_simp; nlinarith [sq_nonneg (r-1)]
  have he (j : ℕ) (hj : j ∈ range p) :
      op3583_radial_term d p j ((r+r⁻¹)/2) / op3583_radial_term d p j ((r+r⁻¹)/2) * w j = w j :=
    by rw [div_self (op3583_radial_term_pos hd (mem_range.mp hj).le ht).ne',one_mul]
  unfold op3583_potential_row
  rw [sum_congr rfl he,sum_range_succ,hw,mul_pow]
  ring

noncomputable def op3583_dd (x : ℕ → ℝ) (n : ℕ) : ℕ → (ℕ → ℝ) →ₗ[ℝ] ℝ :=
  Nat.rec (motive := fun _ => ℕ → (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (fun i => LinearMap.proj i)
    (fun k f i => (x (i+k+1) - x i)⁻¹ • (f (i+1) - f i)) n

theorem op3583_dd_step (x : ℕ → ℝ) (p : ℕ)
    (hx : ∀ i j, i < j → j ≤ p → x i < x j) (f : ℕ → ℝ)
    (i n : ℕ) (h : i + n + 1 ≤ p) :
    op3583_dd x (n+1) i f * (x (i+n+1) - x i) =
      op3583_dd x n (i+1) f - op3583_dd x n i f := by
  change (x (i+n+1) - x i)⁻¹ * (_ - _) * _ = _
  rw [mul_comm _ (x (i+n+1)-x i), ← mul_assoc, mul_inv_cancel₀
    (sub_pos.mpr (hx _ _ (by omega) h)).ne', one_mul]
  rfl

theorem op3583_dd_mul (x : ℕ → ℝ) (p : ℕ)
    (hx : ∀ i j, i < j → j ≤ p → x i < x j) (f g : ℕ → ℝ)
    (i n : ℕ) (h : i + n ≤ p) :
    op3583_dd x n i (fun l => f l * g l) =
      ∑ k ∈ range (n+1), op3583_dd x k i f * op3583_dd x (n-k) (i+k) g := by
  induction n generalizing i with
  | zero => simp [op3583_dd]
  | succ n ih =>
    have h' : i+n+1 ≤ p := by omega
    apply mul_right_cancel₀ (sub_pos.mpr (hx i (i+n+1) (by omega) h')).ne'
    rw [op3583_dd_step x p hx _ i n h',ih _ (by omega),ih _ (by omega)]
    let a := fun k => op3583_dd x k i f * op3583_dd x (n+1-k) (i+k) g
    have split : (∑ k ∈ range (n+1+1), a k) * (x (i+n+1) - x i) =
        (∑ k ∈ range (n+1+1), a k * (x (i+n+1) - x (i+k))) +
        ∑ k ∈ range (n+1+1), a k * (x (i+k) - x i) := by
      rw [sum_mul,← sum_add_distrib]
      apply sum_congr rfl
      intros
      ring
    rw [split, sum_range_succ (fun k => a k * (x (i+n+1) - x (i+k))),
      sum_range_succ' (fun k => a k * (x (i+k) - x i))]
    simp only [← Nat.add_assoc, sub_self, mul_zero, add_zero]
    rw [← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    have hf := op3583_dd_step x p hx f i k (by omega)
    have hg := op3583_dd_step x p hx g (i+k) (n-k) (by omega)
    rw [show i+k+(n-k)+1=i+n+1 by omega] at hg
    dsimp only [a]
    rw [show n+1-k=n-k+1 by omega, show n+1-(k+1)=n-k by omega,
      show i+(k+1)=i+k+1 by omega, show i+1+k=i+k+1 by omega]
    linear_combination -(op3583_dd x (n-k) (i+k+1) g)*hf - (op3583_dd x k i f)*hg

theorem op3583_newton_nonneg (x : ℕ → ℝ) (p : ℕ)
    (hx : ∀ i j, i < j → j ≤ p → x i < x j)
    (w f : ℕ → ℝ)
    (hw : ∀ k ≤ p, 0 ≤ ∑ j ∈ range (p+1), w j * ∏ l ∈ range k, (x j - x l))
    (hf : ∀ n ≤ p, 0 ≤ op3583_dd x n 0 f) :
    0 ≤ ∑ j ∈ range (p+1), w j * f j := by
  let D := op3583_dd x
  have mulX (g : ℕ → ℝ) (a : ℝ) (n i : ℕ) (h : i+n+1 ≤ p) :
      D (n+1) i (fun j => (x j-a)*g j) =
        (x (i+n+1)-a)*D (n+1) i g + D n i g := by
    induction n generalizing i with
    | zero =>
      apply mul_right_cancel₀ (sub_pos.mpr (hx i (i+0+1) (by omega) h)).ne'
      rw [op3583_dd_step x p hx _ _ _ h,add_mul,mul_assoc,op3583_dd_step x p hx _ _ _ h]
      change (x (i+1)-a)*g (i+1)-(x i-a)*g i =
        (x (i+1)-a)*(g (i+1)-g i)+g i*(x (i+1)-x i)
      ring
    | succ n ih =>
      apply mul_right_cancel₀ (sub_pos.mpr (hx i (i+(n+1)+1) (by omega) h)).ne'
      rw [op3583_dd_step x p hx _ _ _ h, add_mul, mul_assoc, op3583_dd_step x p hx _ _ _ h,
        ih (i+1) (by omega),ih i (by omega),show i+1+n+1=i+(n+1)+1 by omega]
      linear_combination -(op3583_dd_step x p hx g i n (by omega))
  let P := fun (k j : ℕ) => ∏ l ∈ range k, (x j - x l)
  have one (n i : ℕ) (h : i+n+1 ≤ p) : D (n+1) i (P 0) = 0 := by
    induction n generalizing i with
    | zero =>
      apply mul_right_cancel₀ (sub_pos.mpr (hx i (i+0+1) (by omega) h)).ne'
      rw [op3583_dd_step x p hx _ _ _ h]
      simp [op3583_dd,P]
    | succ n ih =>
      apply mul_right_cancel₀ (sub_pos.mpr (hx i (i+(n+1)+1) (by omega) h)).ne'
      rw [op3583_dd_step x p hx _ _ _ h, ih (i+1) (by omega), ih i (by omega), sub_self,zero_mul]
  have delta (k n : ℕ) (h : n ≤ p) : D n 0 (P k) = if k=n then 1 else 0 := by
    induction k generalizing n with
    | zero =>
      cases n with
      | zero => simp [D,op3583_dd,P]
      | succ n => rw [one _ _ (by omega),if_neg (by omega)]
    | succ k ih =>
      rw [show P (k+1) = (fun j => (x j - x k)*P k j) by
        funext j; unfold P; rw [prod_range_succ,mul_comm]]
      cases n with
      | zero =>
        change (x 0-x k)*P k 0 = _
        change (x 0-x k)*D 0 0 (P k) = _
        rw [ih 0 (by omega),if_neg (show k+1 ≠ 0 by omega)]
        split <;> simp_all only [sub_self,mul_zero,zero_mul]
      | succ n =>
        rw [mulX _ _ n 0 (by omega),ih (n+1) h, ih n (by omega),zero_add]
        by_cases e : k=n+1
        · rw [e,sub_self,zero_mul,zero_add]
          simp
        · rw [if_neg e,mul_zero,zero_add]; simp
  let F : ℕ → ℝ := ∑ k ∈ range (p+1), D k 0 f • P k
  have base (n : ℕ) (h : n ≤ p) : D n 0 F = D n 0 f := by
    unfold F
    rw [map_sum]
    simp only [map_smul,smul_eq_mul,delta _ n h,mul_ite,mul_one,mul_zero]
    simp [show n < p+1 by omega]
  have eq (i n : ℕ) (h : i+n ≤ p) : D n i F = D n i f := by
    induction i generalizing n with
    | zero => exact base _ (by omega)
    | succ i ih =>
      have e := op3583_dd_step x p hx F i n (by omega)
      rw [ih (n+1) (by omega),ih n (by omega),op3583_dd_step x p hx _ _ _ (by omega)] at e
      exact (sub_left_inj.mp e).symm
  have hsum : (∑ j ∈ range (p+1), w j * f j) = ∑ j ∈ range (p+1), w j * F j := by
    apply sum_congr rfl
    intro i hi
    exact congrArg (w i * ·) (eq i 0 (by have := mem_range.mp hi; omega)).symm
  rw [hsum]
  simp only [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  apply sum_nonneg
  intro k hk
  have hl : k ≤ p := by have := mem_range.mp hk; omega
  convert mul_nonneg (hf k hl) (hw k hl) using 1
  rw [mul_sum]
  apply sum_congr rfl
  intros
  dsimp only [P,D]
  ring

theorem op3583_newton_cosh (x : ℕ → ℝ) (p : ℕ)
    (hx : ∀ i j, i < j → j ≤ p → x i < x j)
    (w f : ℕ → ℝ)
    (hw : ∀ k ≤ p, 0 ≤ ∑ j ∈ range (p+1), w j * ∏ l ∈ range k, (x j - x l))
    (hf : ∀ n i, i+n ≤ p → 0 ≤ op3583_dd x n i f) :
    0 ≤ ∑ j ∈ range (p+1), w j * (Real.cosh (f j) - 1) := by
  have hp (m : ℕ) (hm : 1 ≤ m) (n i : ℕ) (h : i+n ≤ p) :
      0 ≤ op3583_dd x n i (fun j => (f j)^m) := by
    induction m, hm using Nat.le_induction generalizing n i with
    | base => simpa only [pow_one] using hf n i h
    | succ m _ ih =>
      simp only [pow_succ]
      rw [op3583_dd_mul x p hx _ _ _ _ h]
      apply sum_nonneg
      intro k hk
      have := mem_range.mp hk
      exact mul_nonneg (ih k i (by omega)) (hf _ _ (by omega))
  let a := fun (n j : ℕ) => (f j)^(2*(n+1)) / (Nat.factorial (2*(n+1)) : ℝ)
  have lim (j : ℕ) :
      Tendsto (fun N => ∑ n ∈ range N, a n j) atTop (𝓝 (Real.cosh (f j) - 1)) := by
    have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cosh (f j))
    simpa [a] using h.tendsto_sum_nat
  have hl : Tendsto (fun N => ∑ j ∈ range (p+1), w j * (∑ n ∈ range N, a n j)) atTop
      (𝓝 (∑ j ∈ range (p+1), w j * (Real.cosh (f j) - 1))) :=
    tendsto_finsetSum _ fun j _ => (lim j).const_mul (w j)
  apply ge_of_tendsto' hl
  intro N
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_nonneg
  intro n _
  dsimp only [a]
  simp only [← mul_div_assoc,← sum_div]
  apply div_nonneg _ (by positivity)
  exact op3583_newton_nonneg x p hx w (fun j => (f j)^(2*(n+1))) hw
    (fun k hk => hp (2*(n+1)) (by omega) k 0 (by omega))

theorem op3583_dd_hasDerivAt (x : ℕ → ℝ) (f : ℝ → ℕ → ℝ) (g : ℕ → ℝ)
    (p : ℕ) (t : ℝ) (hf : ∀ j ≤ p, HasDerivAt (fun u => f u j) (g j) t)
    (i n : ℕ) (h : i+n ≤ p) :
    HasDerivAt (fun u => op3583_dd x n i (f u)) (op3583_dd x n i g) t := by
  induction n generalizing i with
  | zero => exact hf i h
  | succ n ih =>
    exact ((ih (i+1) (by omega)).sub (ih i (by omega))).const_mul (x (i+n+1)-x i)⁻¹

theorem op3583_radial_slope_sign (x : ℕ → ℝ) (p : ℕ)
    (hx : ∀ i j, i < j → j ≤ p → x i < x j)
    (b : ℝ) (hb : 2*(p : ℝ)-1 ≤ b) (y : ℝ → ℕ → ℝ)
    (hy : ∀ t > 1, ∀ j ≤ p, 0 ≤ y t j ∧ y t j ≤ (j : ℝ)/t)
    (hode : ∀ t > 1, ∀ j ≤ p, HasDerivAt (fun u => y u j)
      (b*t/(t^2-1)*y t j - y t j*y t j - (t^2-1)⁻¹*x j) t)
    (n i : ℕ) (h : i+n ≤ p) (t : ℝ) (ht : 1 < t) :
    0 ≤ op3583_dd x n i (y t) := by
  have lim (n i : ℕ) (hn : i+n ≤ p) :
      Tendsto (fun s => op3583_dd x n i (y s)) atTop (𝓝 0) := by
    induction n generalizing i with
    | zero =>
      change Tendsto (fun s => y s i) atTop (𝓝 0)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_id.const_div_atTop (i : ℝ))
        ((eventually_gt_atTop (1:ℝ)).mono fun s hs => (hy s hs i hn).1)
        ((eventually_gt_atTop (1:ℝ)).mono fun s hs => (hy s hs i hn).2)
    | succ n ih =>
      have hlim := ((ih (i+1) (by omega)).sub (ih i (by omega))).const_mul (x (i+n+1)-x i)⁻¹
      rw [sub_self,mul_zero] at hlim
      exact hlim
  have dx (n i : ℕ) (hn : i+n+1 ≤ p) :
      op3583_dd x (n+1) i x = if n=0 then 1 else 0 := by
    apply mul_right_cancel₀ (sub_pos.mpr (hx i (i+n+1) (by omega) hn)).ne'
    rw [op3583_dd_step x p hx _ _ _ hn]
    induction n generalizing i with
    | zero => simp [op3583_dd]
    | succ n ih =>
      have hh (j : ℕ) (hj : j+n+1 ≤ p) :
          op3583_dd x (n+1) j x = if n=0 then 1 else 0 := by
        apply mul_right_cancel₀ (sub_pos.mpr (hx j (j+n+1) (by omega) hj)).ne'
        rw [op3583_dd_step x p hx _ _ _ hj,ih j hj]
      rw [hh (i+1) (by omega),hh i (by omega),sub_self,if_neg (by omega),zero_mul]
  induction n using Nat.strong_induction_on generalizing i t with
  | h n ih =>
    cases n with
    | zero => exact (hy t ht i h).1
    | succ n =>
      let z := fun u => op3583_dd x (n+1) i (y u)
      let v := fun (u : ℝ) =>
        (b*u/(u^2-1)) • (y u) - (y u * y u) - (u^2-1)⁻¹ • x
      let dz := fun u => op3583_dd x (n+1) i (v u)
      have hd (u : ℝ) (hu : 1 < u) : HasDerivAt z (dz u) u :=
        op3583_dd_hasDerivAt x y (v u) p u (hode u hu) i (n+1) h
      have neg (u : ℝ) (hu : 1 < u) (hz : z u < 0) : dz u < 0 := by
        have hp : 0 < u := by linarith
        have hq : 0 < u^2-1 := by nlinarith
        have hh : y u i + y u (i+(n+1)) < b*u/(u^2-1) := by
          have hi : (i : ℝ)+1 ≤ p := by exact_mod_cast (show i+1 ≤ p by omega)
          have hj : ((i+(n+1) : ℕ) : ℝ) ≤ p := by exact_mod_cast h
          have hpp : 1 ≤ (p : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i]
          have hb' : 0 < b := by linarith
          apply lt_of_le_of_lt (add_le_add (hy u hu i (by omega)).2 (hy u hu _ h).2)
          rw [← add_div]
          apply lt_of_le_of_lt (div_le_div_of_nonneg_right (show (i : ℝ)+↑(i+(n+1)) ≤ b
            by linarith) hp.le)
          rw [div_lt_div_iff₀ hp hq]
          nlinarith
        let w := fun k => op3583_dd x k i (y u) * op3583_dd x (n+1-k) (i+k) (y u)
        have low : (y u i + y u (i+(n+1))) * z u ≤
            op3583_dd x (n+1) i (y u * y u) := by
          change _ ≤ op3583_dd x (n+1) i (fun l => y u l*y u l)
          rw [op3583_dd_mul x p hx _ _ i (n+1) h]
          change _ ≤ ∑ k ∈ range (n+1+1), w k
          rw [sum_range_succ, sum_range_succ']
          have hm : 0 ≤ ∑ k ∈ range n, w (k+1) := by
            apply sum_nonneg
            intro k hk
            have hk' := mem_range.mp hk
            exact mul_nonneg (ih (k+1) (by omega) i (by omega) u hu)
              (ih (n+1-(k+1)) (by omega) (i+(k+1)) (by omega) u hu)
          have h0 : w 0 = y u i * z u := by rfl
          have h1 : w (n+1) = z u * y u (i+(n+1)) := by
            unfold w; rw [Nat.sub_self]; rfl
          rw [h0,h1]
          nlinarith
        unfold dz v
        rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
        have hn : 0 ≤ op3583_dd x (n+1) i x := by
          rw [dx n i (by omega)]; split <;> norm_num
        have hs := mul_nonneg (inv_nonneg.mpr hq.le) hn
        have lt := mul_lt_mul_of_neg_right hh hz
        unfold z at lt low
        linarith
      by_contra! ht'
      have hn : z t < 0 := ht'
      obtain ⟨s,hs,hts⟩ := (( (lim (n+1) i h).eventually (lt_mem_nhds hn)).and
        (eventually_ge_atTop t)).exists
      have hle : z s ≤ z t :=
        image_le_of_deriv_right_lt_deriv_boundary (f := z) (f' := dz) (a := t) (b := s)
          (fun u hu => (hd u (ht.trans_le hu.1)).continuousAt.continuousWithinAt)
          (fun u hu => (hd u (ht.trans_le hu.1)).hasDerivWithinAt)
          (B := fun _ => z t) (B' := fun _ => 0) le_rfl
          (fun u => hasDerivAt_const u (z t))
          (fun u hu he => neg u (ht.trans_le hu.1) (he.trans_lt hn)) ⟨hts,le_rfl⟩
      exact (not_lt.mpr hle) hs

theorem op3583_radial_transfer (x : ℕ → ℝ) (p : ℕ)
    (hx : ∀ i j, i < j → j ≤ p → x i < x j)
    (b : ℝ) (hb : 2*(p : ℝ)-1 ≤ b)
    (G y : ℝ → ℕ → ℝ)
    (hpos : ∀ t ≥ 1, ∀ j ≤ p, 0 < G t j)
    (hG : ∀ t ≥ 1, ∀ j ≤ p, HasDerivAt (fun u => Real.log (G u j)) (y t j) t)
    (hy : ∀ t > 1, ∀ j ≤ p, 0 ≤ y t j ∧ y t j ≤ (j : ℝ)/t)
    (hode : ∀ t > 1, ∀ j ≤ p, HasDerivAt (fun u => y u j)
      (b*t/(t^2-1)*y t j - y t j*y t j - (t^2-1)⁻¹*x j) t)
    (w : ℕ → ℝ)
    (hw : ∀ k ≤ p, 0 ≤ ∑ j ∈ range (p+1), w j * ∏ l ∈ range k, (x j - x l))
    (X Y : ℝ) (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    0 ≤ ∑ j ∈ range (p+1), w j * ((G X j - G Y j)^2 / (G X j * G Y j)) := by
  wlog hXY : Y ≤ X generalizing X Y
  · have hs := this Y X hY hX (le_of_not_ge hXY)
    apply hs.trans_eq
    apply sum_congr rfl
    intro j _
    rw [sub_sq_comm,mul_comm (G Y j)]
  let L := fun (t : ℝ) j => Real.log (G t j)
  have hf (n i : ℕ) (h : i+n ≤ p) :
      0 ≤ op3583_dd x n i (L X - L Y) := by
    have hd (t : ℝ) (ht : 1 ≤ t) :
        HasDerivAt (fun u => op3583_dd x n i (L u)) (op3583_dd x n i (y t)) t :=
      op3583_dd_hasDerivAt x L (y t) p t (hG t ht) i n h
    rw [map_sub,sub_nonneg]
    apply monotoneOn_of_deriv_nonneg (convex_Ici (1:ℝ))
      (f := fun u => op3583_dd x n i (L u)) _ _ _ hY hX hXY
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici,Set.mem_Ioi] at ht
      rw [(hd t ht.le).deriv]
      exact op3583_radial_slope_sign x p hx b hb y hy hode n i h t ht
  have hs := op3583_newton_cosh x p hx w (L X - L Y) hw hf
  apply (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hs).trans_eq
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ p := by have := mem_range.mp hj; omega
  have h1 := hpos X hX j hj'
  have h2 := hpos Y hY j hj'
  rw [Pi.sub_apply]
  dsimp only [L]
  rw [← Real.log_div h1.ne' h2.ne',Real.cosh_log (div_pos h1 h2),inv_div]
  field_simp
  ring

theorem op3583_outer_comparison (p : ℕ) (hp : 0 < p) (G Q : ℝ → ℝ)
    (hG : ∀ t ≥ 1, 0 < G t ∧ 0 ≤ Q t ∧ t * Q t ≤ p * G t ∧ HasDerivAt G (Q t) t)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    let X := (r+r⁻¹)/2
    let Y := (s+s⁻¹)/2
    (G X - G Y)^2/(G X * G Y) < (r^p - s^p)^2/(r*s)^p := by
  let T := fun a : ℝ => (a+a⁻¹)/2
  have ht (a : ℝ) (ha : 0 < a) : 1 ≤ T a := by
    unfold T
    field_simp
    nlinarith [sq_nonneg (a-1)]
  have mono (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
      G (T a)*a^p < G (T b)*b^p ∧ G (T b)*a^p < G (T a)*b^p := by
    have cmp (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x ≤ y) :
        G x ≤ G y ∧ G y * x^p ≤ G x * y^p := by
      have dx (z : ℝ) (hz : 1 ≤ z) := (hG z hz).2.2.2
      have dr (z : ℝ) (hz : 1 ≤ z) := (dx z hz).fun_div (hasDerivAt_pow p z)
        (pow_ne_zero p (show z ≠ 0 by linarith))
      constructor
      · apply monotoneOn_of_deriv_nonneg (convex_Ici (1:ℝ)) (f := G)
          (fun z hz => (dx z hz).continuousAt.continuousWithinAt)
          (fun z hz => (dx z (interior_subset hz)).differentiableAt.differentiableWithinAt)
          _ hx hy hxy
        intro z hz
        rw [(dx z (interior_subset hz)).deriv]
        exact (hG z (interior_subset hz)).2.1
      · have decr : AntitoneOn (fun z => G z / z^p) (Set.Ici 1) := by
          apply antitoneOn_of_deriv_nonpos (convex_Ici (1:ℝ))
            (fun z hz => (dr z hz).continuousAt.continuousWithinAt)
            (fun z hz => (dr z (interior_subset hz)).differentiableAt.differentiableWithinAt)
          intro z hz
          have hz' : 1 ≤ z := interior_subset hz
          have hzp : 0 < z := by linarith
          rw [(dr z hz').deriv]
          apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
          have he : z ^ p = z ^ (p-1) * z := by
            conv_lhs => rw [← Nat.sub_add_cancel hp,pow_succ]
          rw [he]
          linarith [mul_le_mul_of_nonneg_right (hG z hz').2.2.1 (pow_nonneg hzp.le (p-1))]
        exact (div_le_div_iff₀ (pow_pos (show 0 < y by linarith) p)
          (pow_pos (show 0 < x by linarith) p)).mp (decr hx hy hxy)
    have hta := ht a ha
    have htb := ht b hb
    have hpa : 0 < T a := by linarith
    have hpb : 0 < T b := by linarith
    have ab := pow_lt_pow_left₀ hab ha.le hp.ne'
    rcases le_total (T a) (T b) with h|h
    · obtain ⟨h1,h2⟩ := cmp _ _ hta htb h
      refine ⟨mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 ab (by positivity) (hG _ htb).1,?_⟩
      have hh : (T b)^p*a^p < (T a)^p*b^p := by
        rw [← mul_pow,← mul_pow]
        apply pow_lt_pow_left₀ _ (by positivity) hp.ne'
        unfold T
        field_simp
        nlinarith
      apply lt_of_mul_lt_mul_right _ (pow_pos hpa p).le
      linarith only [mul_le_mul_of_nonneg_right h2 (pow_nonneg ha.le p),
        mul_lt_mul_of_pos_left hh (hG _ hta).1]
    · obtain ⟨h1,h2⟩ := cmp _ _ htb hta h
      refine ⟨?_,mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 ab (by positivity) (hG _ hta).1⟩
      have hh : (T a)^p*a^p < (T b)^p*b^p := by
        rw [← mul_pow,← mul_pow]
        apply pow_lt_pow_left₀ _ (by positivity) hp.ne'
        unfold T
        field_simp
        nlinarith
      apply lt_of_mul_lt_mul_right _ (pow_pos hpb p).le
      linarith only [mul_le_mul_of_nonneg_right h2 (pow_nonneg ha.le p),
        mul_lt_mul_of_pos_left hh (hG _ htb).1]
  intro X Y
  have hx := (hG _ (ht r hr)).1
  have hy := (hG _ (ht s hs)).1
  change 0 < G X at hx
  change 0 < G Y at hy
  rw [div_lt_div_iff₀ (by positivity) (by positivity),mul_pow]
  have h : 0 < (G X*r^p - G Y*s^p)*(G Y*r^p - G X*s^p) := by
    rcases lt_or_gt_of_ne hrs with h|h
    · obtain ⟨h1,h2⟩ := mono r s hr hs h
      exact mul_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr h2)
    · obtain ⟨h1,h2⟩ := mono s r hs hr h
      exact mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
  linarith only [h]

theorem op3583_paired_angular_criterion (p : ℕ) (hp : 2 ≤ p) (d : ℝ) (hd : 2 ≤ d)
    (w : ℕ → ℝ) (hw0 : w p = 1)
    (hw : ∀ k ≤ p, 0 ≤ ∑ j ∈ range (p+1), w j *
      ∏ l ∈ range k, (((j:ℝ)-l)*(2*p+d-2-j-l)))
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    let G := fun j t => (op3583_radial_rec j (2*p+d-3) t).1
    let X := (r+r⁻¹)/2
    let Y := (s+s⁻¹)/2
    0 < (r^p-s^p)^2/(r*s)^p +
      ∑ j ∈ range p, w j * ((G j X-G j Y)^2/(G j X*G j Y)) := by
  intro G X Y
  let b := 2*(p : ℝ)+d-3
  let x := fun j : ℕ => (j : ℝ)*(b+1-j)
  let Q := fun j u => (op3583_radial_rec j b u).2
  let y := fun (u : ℝ) j => Q j u / G j u
  have hb : 2*(p : ℝ)-1 ≤ b := by unfold b; linarith
  have hx (i j : ℕ) (hij : i < j) (hj : j ≤ p) : x i < x j := by
    have hl : (i : ℝ)+1 ≤ j := by exact_mod_cast hij
    have hu : (j : ℝ) ≤ p := by exact_mod_cast hj
    unfold x
    nlinarith
  have hh (k : ℕ) (hk : k ≤ p) :
      0 ≤ ∑ j ∈ range (p+1), w j * ∏ l ∈ range k, (x j - x l) := by
    apply (hw k hk).trans_eq
    apply sum_congr rfl
    intro j _
    congr 1
    apply prod_congr rfl
    intros
    unfold x b
    ring
  have hG (t : ℝ) (ht : 1 ≤ t) (j : ℕ) (hj : j ≤ p) :
      0 < G j t ∧ 0 ≤ Q j t ∧ t * Q j t ≤ j * G j t ∧ HasDerivAt (G j) (Q j t) t ∧
        ∃ v : ℝ, HasDerivAt (Q j) v t ∧
          (t^2-1)*v = b*t*Q j t - x j*G j t := by
    have h : (j : ℝ) ≤ p := by exact_mod_cast hj
    exact op3583_radial_rec_ode j b (by linarith) t ht
  have ht (a : ℝ) (ha : 0 < a) : 1 ≤ (a+a⁻¹)/2 := by
    field_simp
    nlinarith [sq_nonneg (a-1)]
  have hmain : 0 ≤ ∑ j ∈ range (p+1), w j * ((G j X-G j Y)^2/(G j X*G j Y)) := by
    refine op3583_radial_transfer x p hx b hb (fun u j => G j u) y
      (fun t ht j hj => (hG t ht j hj).1) ?_ ?_ ?_ w hh X Y (ht r hr) (ht s hs)
    · intro t h j hj
      obtain ⟨hp',_,_,hd',_⟩ := hG t h j hj
      exact hd'.log hp'.ne'
    · intro t h j hj
      obtain ⟨h1,h2,h3,_⟩ := hG t h.le j hj
      refine ⟨div_nonneg h2 h1.le,?_⟩
      unfold y
      rw [div_le_div_iff₀ h1 (by linarith)]
      linarith
    · intro t h j hj
      obtain ⟨h1,_,_,h2,v,h3,h4⟩ := hG t h.le j hj
      have h5 : 0 < t^2-1 := by nlinarith
      unfold y
      convert! h3.fun_div h2 h1.ne' using 1
      rw [show v = (b*t*Q j t - x j*G j t)/(t^2-1) by
        rw [eq_div_iff h5.ne',mul_comm,h4]]
      field_simp
      ring
  have hout := op3583_outer_comparison p (by omega) (G p) (Q p)
    (fun t h => by
      obtain ⟨h1,h2,h3,h4,_⟩ := hG t h p le_rfl
      exact ⟨h1,h2,h3,h4⟩) r s hr hs hrs
  rw [sum_range_succ,hw0,one_mul] at hmain
  exact hmain.trans_lt (by rw [add_comm]; exact add_lt_add_left hout _)

theorem op3583_potential_row_pair {p : ℕ} (hp : 2 ≤ p) {d : ℝ} (hd : 2 ≤ d)
    (w : ℕ → ℝ) (hw : w p = 1)
    (h : ∀ k ≤ p, 0 ≤ ∑ j ∈ range (p+1), w j *
      ∏ l ∈ range k, (((j:ℝ)-l)*(2*p+d-2-j-l)))
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    0 ≤ op3583_potential_row d p w r s + op3583_potential_row d p w s r ∧
    (op3583_potential_row d p w r s + op3583_potential_row d p w s r = 0 → r = s) := by
  have hk : 0 ≤ ∑ j ∈ range (p+1), w j := by simpa using h 0 (by omega)
  by_cases he : r = s
  · subst s
    rw [op3583_potential_row_diag hd p hw hr]
    exact ⟨by positivity,fun _ => rfl⟩
  let X := (r+r⁻¹)/2
  let Y := (s+s⁻¹)/2
  have hx : 1 ≤ X := by unfold X; field_simp; nlinarith [sq_nonneg (r-1)]
  have hy : 1 ≤ Y := by unfold Y; field_simp; nlinarith [sq_nonneg (s-1)]
  let G := op3583_radial_term d p
  let B := fun j => (G j X-G j Y)^2 / (G j X*G j Y)
  have hB : 0 < (r^p-s^p)^2/(r*s)^p + ∑ j ∈ range p, w j * B j :=
    op3583_paired_angular_criterion p hp d hd w hw h r s hr hs he
  have hsum : (∑ j ∈ range p, G j X / G j Y * w j) + (∑ j ∈ range p, G j Y / G j X * w j) =
      (∑ j ∈ range p, w j * B j) + 2 * ∑ j ∈ range p, w j := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have hx' : 0 < G j X := op3583_radial_term_pos hd (mem_range.mp hj).le hx
    have hy' : 0 < G j Y := op3583_radial_term_pos hd (mem_range.mp hj).le hy
    unfold B
    field_simp
    ring
  have hR : op3583_potential_row d p w r s + op3583_potential_row d p w s r =
      (r*s)^p * ((r^p-s^p)^2/(r*s)^p + ∑ j ∈ range p, w j * B j) +
      2*(r*s)^p * (∑ j ∈ range (p+1), w j) := by
    rw [sum_range_succ,hw,mul_add,mul_div_cancel₀ _ (by positivity : (r*s)^p ≠ 0)]
    change (s^p)^2+(r*s)^p*(∑ j ∈ range p, G j X / G j Y * w j) +
      ((r^p)^2+(s*r)^p*(∑ j ∈ range p, G j Y / G j X * w j)) = _
    simp only [mul_pow]
    linear_combination (r^p*s^p) * hsum
  rw [hR]
  have hpos := mul_pos (by positivity : 0 < (r*s)^p) hB
  have hnn := mul_nonneg (by positivity : 0 ≤ 2*(r*s)^p) hk
  exact ⟨by linarith,fun hh => by linarith⟩

theorem op3583_potential_count {ι : Type} [Fintype ι] [Nonempty ι] {d p D : ℕ}
    (hd : 2 ≤ d) (hp : 2 ≤ p) (hD : 0 < D)
    (H : ℕ → ℝ → ℝ) (h0 : H 0 = fun _ => 1) (b : ℕ → ℝ) (hb : b p = 1)
    (he : (∑ j ∈ range (p+1), b j * H (p-j) 1) = (D:ℝ))
    (h : ∀ z : ℝ, |z| ≤ 1 → ∀ k ≤ p, 0 ≤ ∑ j ∈ range (p+1), b j * H (p-j) z *
        ∏ l ∈ range k, (((j:ℝ)-l)*(2*p+(d:ℝ)-2-j-l)))
    (v : ι → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hm : ∀ j < p, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, (r i)^p * op3583_radial_term d p j ((r i+(r i)⁻¹)/2) * H (p-j) (inner ℝ u (v i))) = 0) :
    D ≤ Fintype.card ι ∧
      (Fintype.card ι = D → (∀ i j, r i = r j) ∧ Function.Injective v) := by
  classical
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  let w := fun z j => b j * H (p-j) z
  have hw (z : ℝ) : w z p = 1 := by simp [w,hb,h0]
  let F := fun i j => op3583_potential_row d p (w (inner ℝ (v j) (v i))) (r i) (r j)
  have hs (j : ι) : ∑ i, F i j = (Fintype.card ι : ℝ)*((r j)^p)^2 := by
    unfold F op3583_potential_row
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    rw [add_eq_left]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro l hl
    let g := op3583_radial_term d p l ((r j+(r j)⁻¹)/2)
    trans ((r j)^p*b l/g) * (∑ i, (r i)^p * op3583_radial_term d p l ((r i+(r i)⁻¹)/2) *
        H (p-l) (inner ℝ (v j) (v i)))
    · rw [mul_sum]
      apply sum_congr rfl
      intro i _
      dsimp only [g,w]
      rw [mul_pow]
      ring
    rw [hm l (mem_range.mp hl) _ (hv j),mul_zero]
  let P := fun i j => F i j + F j i
  have hpp (i j : ι) : 0 ≤ P i j ∧ (P i j = 0 → r i = r j) := by
    have hu := abs_real_inner_le_norm (v j) (v i)
    rw [hv,hv,one_mul] at hu
    unfold P F
    rw [real_inner_comm (v j) (v i)]
    exact op3583_potential_row_pair hp hd' _ (hw _) (h _ hu) (hr i) (hr j)
  have hdg (i : ι) : P i i = 2*(D:ℝ)*((r i)^p)^2 := by
    unfold P F
    rw [real_inner_self_eq_norm_sq,hv,one_pow,op3583_potential_row_diag hd' p (hw _) (hr i)]
    unfold w
    rw [he]
    ring
  let M := ∑ i, ((r i)^p)^2
  have hM : 0 < M := sum_pos (fun i _ => pow_pos (pow_pos (hr i) p) 2) univ_nonempty
  have he : ∑ i, (∑ j ∈ univ.erase i, P i j) =
      (2*(Fintype.card ι : ℝ)-2*(D:ℝ))*M := by
    have h : ∑ i, ∑ j, F i j = (Fintype.card ι : ℝ)*M := by
      rw [sum_comm]
      simp_rw [hs]
      rw [← mul_sum]
    have h' : ∑ i, ∑ j, F j i = (Fintype.card ι : ℝ)*M := by
      rw [sum_comm]; exact h
    have hsum : ∑ i, ∑ j, P i j = 2*(Fintype.card ι : ℝ)*M := by
      simp only [P,sum_add_distrib,h,h']
      ring
    simp_rw [sum_erase_eq_sub (mem_univ _),hdg]
    rw [sum_sub_distrib,hsum,← mul_sum]
    unfold M
    ring
  have hnn (i : ι) (_ : i ∈ univ) : 0 ≤ ∑ j ∈ univ.erase i, P i j :=
    sum_nonneg (fun j _ => (hpp i j).1)
  constructor
  · have hh := sum_nonneg hnn
    rw [he] at hh
    have hl : (D : ℝ) ≤ Fintype.card ι := by
      linarith [nonneg_of_mul_nonneg_left hh hM]
    exact_mod_cast hl
  · intro hcard
    rw [hcard] at he
    rw [sub_self,zero_mul] at he
    have hoff (i j : ι) (hne : j ≠ i) : P i j = 0 := by
      have hi := (sum_eq_zero_iff_of_nonneg hnn).mp he i (mem_univ _)
      exact (sum_eq_zero_iff_of_nonneg (fun k _ => (hpp i k).1)).mp hi j
        (mem_erase.mpr ⟨hne,mem_univ _⟩)
    have heq (i j : ι) : r i = r j := by
      by_cases hij : j = i
      · rw [hij]
      exact (hpp i j).2 (hoff i j hij)
    refine ⟨heq,?_⟩
    intro i j hij
    by_contra hn
    have hz := hoff i j (Ne.symm hn)
    have hsame : P i j = P i i := by simp only [P,F,← hij,← heq i j]
    rw [hsame,hdg] at hz
    have hi := hr i
    exact (by positivity : (0:ℝ) < 2*(D:ℝ)*((r i)^p)^2).ne' hz

theorem op3583_moments_at_equal_radii {ι : Type} [Fintype ι] {d p : ℕ} (hd : 2 ≤ d)
    (H : ℕ → ℝ → ℝ) (h0 : H 0 = fun _ => 1)
    (hexp : ∀ m ≤ p, ∀ u : ℝ, (1-u)^m =
      ∑ j ∈ range (m+1), op3583_expansion_coefficient d m j 1 * H (m-j) u)
    (v : ι → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (hm : ∀ j < p, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, H (p-j) (inner ℝ u (v i))) = 0) :
    ∀ j : ℕ, 1 ≤ j → j ≤ p → ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, (inner ℝ u (v i)) ^ j) =
        if Even j then (Fintype.card ι : ℝ) * ∏ l ∈ Finset.range (j/2),
          ((2*(l : ℝ)+1) / ((d:ℝ)+2*(l : ℝ))) else 0 := by
  let C := fun n => op3583_expansion_coefficient d n n 1 * (Fintype.card ι:ℝ)
  have shift (m : ℕ) (h : m ≤ p) (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) :
      (∑ i, (1-inner ℝ x (v i))^m) = C m := by
    simp_rw [hexp m h]
    rw [sum_comm,sum_eq_single_of_mem m (mem_range.mpr (by omega))]
    · simp [C,h0,mul_comm]
    intro j hj hne
    have hj' := mem_range.mp hj
    rw [← mul_sum,← Nat.sub_sub_self (show m-j ≤ p by omega),hm _ (by omega) x hx,mul_zero]
  let M := fun n (x : EuclideanSpace ℝ (Fin d)) => ∑ i, (inner ℝ x (v i)) ^ (n:ℕ)
  have const (m : ℕ) (h : m ≤ p) (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) :
      M m x = ∑ j ∈ range (m+1), C j * (-1)^j * (m.choose j:ℝ) := by
    have e (z : ℝ) : z^m = ∑ j ∈ range (m+1), (1-z)^j * (-1)^j * (m.choose j:ℝ) := by
      conv_lhs => rw [show z = (1-z)*(-1)+1 by ring]
      rw [add_pow]
      simp only [mul_pow,one_pow,mul_one]
    unfold M
    simp_rw [e]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← sum_mul,← sum_mul,shift j (by have := mem_range.mp hj; omega) x hx]
  intro j _ hj u hu
  have hrec (k : ℕ) (hk : k+1 ≤ p) :
      M (k+1) u = (k:ℝ) / (k+d-1) * M (k-1) u := by
    obtain ⟨A,hA,hB⟩ := op3583_all_degree_sphere u hu
    have h := hA (∑ i, (fun x => (inner ℝ x (v i))^(k+1))) _ (by
      intro x hx
      rw [Finset.sum_apply]
      exact const _ hk x hx)
    have ha (i : ι) : A (fun x => (inner ℝ x (v i))^(k+1)) =
        ((k:ℝ)+1)*((k+d-1)*(inner ℝ u (v i))^(k+1) - k*(inner ℝ u (v i))^(k-1)) := by
      obtain ⟨B,hb,he⟩ := hB (v i) (hv i)
      exact (he (fun z => z^(k+1))).trans (hb.2.2 k)
    rw [map_sum] at h
    simp_rw [ha] at h
    rw [← mul_sum,sum_sub_distrib,← mul_sum,← mul_sum] at h
    have he : ((k:ℝ)+d-1)*M (k+1) u - k*M (k-1) u = 0 :=
      (mul_eq_zero.mp h).resolve_left (by positivity)
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    rw [div_mul_eq_mul_div,eq_div_iff (by linarith [Nat.cast_nonneg (α := ℝ) k] :
      (k:ℝ)+d-1 ≠ 0),mul_comm]
    exact sub_eq_zero.mp he
  have ev (l : ℕ) (hl : 2*l ≤ p) : M (2*l) u = (Fintype.card ι:ℝ) *
      ∏ i ∈ range l, ((2*(i:ℝ)+1)/((d:ℝ)+2*i)) := by
    induction l with
    | zero => simp [M]
    | succ l ih =>
      rw [show 2*(l+1) = 2*l+1+1 by omega,hrec _ (by omega),Nat.add_sub_cancel,ih (by omega),
        prod_range_succ]
      push_cast
      rw [show 2*(l:ℝ)+1+d-1 = d+2*(l:ℝ) by ring]
      ring
  have od (l : ℕ) (hl : 2*l+1 ≤ p) : M (2*l+1) u = 0 := by
    induction l with
    | zero => simpa using hrec 0 (by omega)
    | succ l ih =>
      rw [hrec _ hl,show 2*(l+1)-1 = 2*l+1 by omega,ih (by omega),mul_zero]
  split
  next h =>
    obtain ⟨l,hl⟩ := h
    rw [show j = 2*l by omega,show 2*l/2 = l by omega]
    exact ev l (by omega)
  next h =>
    have hh : j = 2*(j/2)+1 := by
      by_contra! hh
      exact h ⟨j/2,by omega⟩
    rw [hh]
    exact od _ (by omega)

theorem op3583_ladder_off_center {ι : Type} [Fintype ι] [Nonempty ι] {d p D : ℕ}
    (hdim : 2 ≤ d) (hp : 2 ≤ p) (hD : 0 < D) (h : op3583_angular_ladder d p D)
    (a : ι → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (R : ℝ) (hR : 0 < R) (ha : ∀ i, a i ≠ c)
    (hconst : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x - c‖ = R →
      (∑ i, ‖x - a i‖ ^ (2*p)) = K) :
    D ≤ Fintype.card ι ∧
    (Fintype.card ι = D → Function.Injective a ∧
      ∃ b : ℝ, 0 < b ∧ (∀ i, ‖a i - c‖ = b) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ p → ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
          (∑ i, (inner ℝ u ((b⁻¹) • (a i - c))) ^ j) =
            if Even j then (Fintype.card ι : ℝ) * ∏ l ∈ Finset.range (j/2),
              ((2*(l : ℝ)+1) / ((d:ℝ)+2*(l : ℝ))) else 0) := by
  let ρ := fun i => ‖a i - c‖
  let r := fun i => ρ i/R
  let v := fun i => (ρ i)⁻¹ • (a i-c)
  let t := fun i => (r i + (r i)⁻¹)/2
  have hd i : 0 < ρ i := norm_pos_iff.mpr (sub_ne_zero.mpr (ha i))
  have hr i : 0 < r i := div_pos (hd i) hR
  have hv i : ‖v i‖ = 1 := by
    have hi := hd i
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hi.ne'
  have hnorm (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) (i : ι) :
      ‖c + R • u - a i‖^2 = 2*R^2 * (r i * (t i-inner ℝ u (v i))) := by
    rw [show c+R • u-a i = R • u-(a i-c) by abel,norm_sub_sq_real,norm_smul,
      Real.norm_of_nonneg hR.le,hu,real_inner_smul_left]
    change (R*1)^2 - 2*(R*inner ℝ u (a i-c)) + (ρ i)^2 = _
    dsimp only [t,r,v]
    rw [real_inner_smul_right]
    have hi := hd i
    field_simp
    ring
  obtain ⟨K,hK⟩ := hconst
  have hc : ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, (r i)^p * (t i - inner ℝ u (v i))^p) = C := by
    refine ⟨K/(2*R^2)^p,fun u hu => ?_⟩
    have hru : ‖c+R • u-c‖ = R := by
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le,hu,mul_one]
    apply (eq_div_iff (by positivity)).2
    rw [← hK _ hru,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [pow_mul,hnorm u hu]
    simp only [mul_pow]
    ring
  have ht i : 1 ≤ t i := by
    have hi := hr i
    unfold t
    field_simp
    nlinarith [sq_nonneg (r i-1)]
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hdim
  obtain ⟨H,h0,hact,hexp⟩ := op3583_all_degree_expansion d hd' p
  have hex (m) (hm : m ≤ p) := hexp m hm 1 le_rfl
  obtain ⟨b,hb,hb1,hbt⟩ := op3583_ladder_weights hd' h H h0 hact hex
  have hm := op3583_all_degree_moments hdim H h0 hact (hexp p le_rfl) v hv r t ht hc
  obtain ⟨hbound,he⟩ := op3583_potential_count hdim hp hD H h0 b hb hb1 hbt v hv r hr hm
  refine ⟨hbound,fun heq => ?_⟩
  obtain ⟨hreq,hiv⟩ := he heq
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hρ i : ρ i = ρ i₀ := (div_left_inj' hR.ne').mp (hreq i i₀)
  refine ⟨fun i j hij => hiv (by simp only [v,ρ,hij]),ρ i₀,hd i₀,hρ,?_⟩
  have hc' (j) (hj : j < p) (u) (hu : ‖u‖ = 1) :
      (∑ i, H (p-j) (inner ℝ u (v i))) = 0 := by
    have hco := mul_pos (pow_pos (hr i₀) p)
      (op3583_radial_term_pos hd' hj.le (ht i₀))
    apply mul_left_cancel₀ hco.ne'
    rw [mul_zero,mul_sum]
    refine Eq.trans ?_ (hm j hj u hu)
    apply sum_congr rfl
    intro i _
    dsimp only [t]
    rw [hreq i i₀]
  have hdsg := op3583_moments_at_equal_radii hdim H h0 hex v hv hc'
  have hveq : v = fun i => (ρ i₀)⁻¹ • (a i-c) := by
    funext i
    dsimp only [v]
    rw [hρ i]
  rw [hveq] at hdsg
  exact hdsg

theorem constant_distance_potential_of_angular_ladder (d p D N : ℕ)
    (hd : 2 ≤ d) (hp : 2 ≤ p) (hD : 0 < D) (h : op3583_angular_ladder d p D)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (R : ℝ) (hR : 0 < R) (ha : ∃ i, a i ≠ c)
    (hconst : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x - c‖ = R →
      (∑ i, ‖x - a i‖ ^ (2*p)) = K) :
    D ≤ {i : Fin N | a i ≠ c}.ncard ∧
    (N = D → Function.Injective a ∧
      ∃ b : ℝ, 0 < b ∧ (∀ i, ‖a i - c‖ = b) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ p → ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
          (∑ i, (inner ℝ u ((b⁻¹) • (a i - c))) ^ j) =
            if Even j then (N : ℝ) * ∏ l ∈ Finset.range (j/2),
              ((2*(l : ℝ)+1) / ((d:ℝ)+2*(l : ℝ))) else 0) := by
  classical
  let P := fun i => a i ≠ c
  obtain ⟨i₀,hi₀⟩ := ha
  let : Nonempty (Subtype P) := ⟨⟨i₀,hi₀⟩⟩
  have hc : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x-c‖ = R →
      (∑ i : Subtype P, ‖x - a i‖^(2*p)) = K := by
    obtain ⟨K,hK⟩ := hconst
    refine ⟨K-∑ _i : {i // ¬ P i}, R^(2*p),fun x hx => ?_⟩
    rw [eq_sub_iff_add_eq,← hK x hx,← Fintype.sum_subtype_add_sum_subtype P]
    congr 1
    apply sum_congr rfl
    intro i _
    have hi : a i = c := by simpa [P] using i.property
    rw [hi,hx]
  have hb := (op3583_ladder_off_center hd hp hD h (fun i : Subtype P => a i) c R hR
    (fun i => i.property) hc).1
  have hn : D ≤ {i : Fin N | a i ≠ c}.ncard := by
    rw [← Set.fintypeCard_eq_ncard]
    exact hb
  refine ⟨hn,fun hN => ?_⟩
  let : Nonempty (Fin N) := ⟨i₀⟩
  have he : ∀ i, a i ≠ c := by
    rw [Set.ncard_eq_toFinset_card'] at hn
    have hs := eq_univ_of_card {i : Fin N | a i ≠ c}.toFinset
      (le_antisymm (card_le_univ _) (by rw [Fintype.card_fin]; omega))
    intro i
    have hi : i ∈ {i : Fin N | a i ≠ c}.toFinset := by rw [hs]; exact mem_univ _
    simpa using hi
  simpa only [Fintype.card_fin] using
    (op3583_ladder_off_center hd hp hD h a c R hR he hconst).2 (by rw [Fintype.card_fin,hN])

theorem constant_distance_potential_planar_rigidity (p N : ℕ) (hp : 2 ≤ p)
    (a : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2))
    (R : ℝ) (hR : 0 < R) (ha : ∃ i, a i ≠ c)
    (hconst : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ‖x - c‖ = R →
      (∑ i, ‖x - a i‖ ^ (2*p)) = K) :
    (p+1) ≤ {i : Fin N | a i ≠ c}.ncard ∧
    (N = (p+1) → Function.Injective a ∧
      ∃ b : ℝ, 0 < b ∧ (∀ i, ‖a i - c‖ = b) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ p → ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
          (∑ i, (inner ℝ u ((b⁻¹) • (a i - c))) ^ j) =
            if Even j then (N : ℝ) * ∏ l ∈ Finset.range (j/2),
              ((2*(l : ℝ)+1) / ((2:ℝ)+2*(l : ℝ))) else 0) := by
  exact constant_distance_potential_of_angular_ladder 2 p (p+1) N (by decide) hp (by omega)
    (by simpa using op3583_planar_ladder p) a c R hR ha hconst


end
end NRPlanar

namespace NRBridge

open OMA.S_nikolov_rafailov_constant_powered_distance_sums
open ComplexConjugate Polynomial Finset

/-- The radial weight polynomial `p_k(x) = ∑_{j=0}^{n-1-k} C(n-1, j) C(n-1, j+k) x^j`. -/
private def radPoly (n k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (n - k),
    ((Nat.choose (n - 1) j * Nat.choose (n - 1) (j + k) : ℕ) : ℝ) * x ^ j

/-- For `1 ≤ k < n` and `x ≥ 0`, the radial weight `radPoly n k x` is strictly positive. -/
private lemma radPoly_pos {n k : ℕ} (hk : k < n) {x : ℝ} (hx : 0 ≤ x) : 0 < radPoly n k x := by
  unfold radPoly
  have hmem : 0 ∈ range (n - k) := mem_range.mpr (by omega)
  have hnn : ∀ j ∈ range (n - k),
      0 ≤ ((Nat.choose (n - 1) j * Nat.choose (n - 1) (j + k) : ℕ) : ℝ) * x ^ j := by
    intro j _; positivity
  have h0 : 0 < ((Nat.choose (n - 1) 0 * Nat.choose (n - 1) (0 + k) : ℕ) : ℝ) * x ^ 0 := by
    have hc : 0 < Nat.choose (n - 1) k := Nat.choose_pos (by omega)
    simpa using (Nat.cast_pos.mpr hc : (0 : ℝ) < (Nat.choose (n - 1) k : ℝ))
  exact lt_of_lt_of_le h0 (single_le_sum hnn hmem)

/-! ## Step 1: Fourier characterization (arXiv:2612.15239, Proposition 2.1) -/

private lemma norm_sq_eq_mul_conj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  have := Complex.mul_conj z
  rw [Complex.normSq_eq_norm_sq] at this
  exact this.symm

private lemma unit_mul_term {z w : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    z ^ (n - 1) * ((‖z - w‖ ^ (2 * n - 2) : ℝ) : ℂ) =
      (z - w) ^ (n - 1) * (1 - conj w * z) ^ (n - 1) := by
  have hzc : z * conj z = 1 := by
    have := norm_sq_eq_mul_conj z
    rw [hz] at this
    simpa using this.symm
  have h2n : 2 * n - 2 = 2 * (n - 1) := by omega
  rw [h2n, pow_mul, Complex.ofReal_pow, norm_sq_eq_mul_conj (z - w), ← mul_pow]
  have hinner : z * ((z - w) * conj (z - w)) = (z - w) * (1 - conj w * z) := by
    rw [map_sub]
    linear_combination (z - w) * hzc
  rw [hinner, mul_pow]

private noncomputable def fourierPoly (n : ℕ) (W : Finset ℂ) (C : ℝ) : ℂ[X] :=
  (∑ w ∈ W, (X - Polynomial.C w) ^ (n - 1) * (1 - Polynomial.C (conj w) * X) ^ (n - 1)) -
    Polynomial.C (C : ℂ) * X ^ (n - 1)

private lemma fourierPoly_eval_unit {n : ℕ} {W : Finset ℂ} {C : ℝ}
    (hC : ∀ z : ℂ, ‖z‖ = 1 → ∑ w ∈ W, ‖z - w‖ ^ (2 * n - 2) = C)
    {z : ℂ} (hz : ‖z‖ = 1) : (fourierPoly n W C).eval z = 0 := by
  unfold fourierPoly
  simp only [eval_sub, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, eval_one]
  have hsum : ∑ w ∈ W, (z - w) ^ (n - 1) * (1 - conj w * z) ^ (n - 1) =
      z ^ (n - 1) * ∑ w ∈ W, ((‖z - w‖ ^ (2 * n - 2) : ℝ) : ℂ) := by
    rw [mul_sum]
    refine sum_congr rfl fun w _ => (unit_mul_term hz n).symm
  rw [hsum]
  have hCr : ∑ w ∈ W, ((‖z - w‖ ^ (2 * n - 2) : ℝ) : ℂ) = (C : ℂ) := by
    exact_mod_cast hC z hz
  rw [hCr]
  ring

private lemma fourierPoly_eq_zero {n : ℕ} {W : Finset ℂ} {C : ℝ}
    (hC : ∀ z : ℂ, ‖z‖ = 1 → ∑ w ∈ W, ‖z - w‖ ^ (2 * n - 2) = C) :
    fourierPoly n W C = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
  have hinj : Function.Injective (fun m : ℕ => Complex.exp (((Real.pi / ((m : ℝ) + 2)) : ℝ) * Complex.I)) := by
    intro a b hab
    have hre := congrArg Complex.re hab
    simp only [Complex.exp_ofReal_mul_I_re] at hre
    have ha0 : 0 ≤ Real.pi / ((a : ℝ) + 2) := by positivity
    have hb0 : 0 ≤ Real.pi / ((b : ℝ) + 2) := by positivity
    have ha1 : Real.pi / ((a : ℝ) + 2) ≤ Real.pi := by
      have : (1 : ℝ) ≤ (a : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) a]
      exact div_le_self Real.pi_pos.le this
    have hb1 : Real.pi / ((b : ℝ) + 2) ≤ Real.pi := by
      have : (1 : ℝ) ≤ (b : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) b]
      exact div_le_self Real.pi_pos.le this
    have heq := Real.strictAntiOn_cos.injOn ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ hre
    have ha2 : (a : ℝ) + 2 ≠ 0 := by positivity
    have hb2 : (b : ℝ) + 2 ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hcast : (a : ℝ) = (b : ℝ) := by
      field_simp [ha2, hb2] at heq
      nlinarith [Real.pi_pos]
    exact_mod_cast hcast
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro z ⟨m, rfl⟩
  change (fourierPoly n W C).eval _ = 0
  refine fourierPoly_eval_unit hC ?_
  exact Complex.norm_exp_ofReal_mul_I _

private lemma coeff_term_eq (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) (w : ℂ) :
    ((X - Polynomial.C w) ^ (n - 1) * (1 - Polynomial.C (conj w) * X) ^ (n - 1)).coeff (n - 1 - k) =
      (-1 : ℂ) ^ k * (w ^ k * (radPoly n k (‖w‖ ^ 2) : ℂ)) := by
  have h1 : (X - Polynomial.C w) ^ (n - 1) =
      ∑ a ∈ range n, Polynomial.C ((-w) ^ (n - 1 - a) * (Nat.choose (n - 1) a : ℂ)) * X ^ a := by
    rw [sub_eq_add_neg, add_pow]
    have hlen : n - 1 + 1 = n := by omega
    rw [hlen]
    refine sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_neg, map_natCast]
    ring
  have h2 : (1 - Polynomial.C (conj w) * X) ^ (n - 1) =
      ∑ b ∈ range n, Polynomial.C ((-conj w) ^ b * (Nat.choose (n - 1) b : ℂ)) * X ^ b := by
    have hsub : (1 : ℂ[X]) - Polynomial.C (conj w) * X = Polynomial.C (-conj w) * X + 1 := by
      simp [map_neg]; ring
    rw [hsub, add_pow]
    have hlen : n - 1 + 1 = n := by omega
    rw [hlen]
    refine sum_congr rfl fun b _ => ?_
    simp only [one_pow, mul_one, mul_pow, map_mul, map_pow, map_natCast]
    ring
  rw [h1, h2, sum_mul_sum, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ a b : ℕ,
      (Polynomial.C ((-w) ^ (n - 1 - a) * (Nat.choose (n - 1) a : ℂ)) * X ^ a *
        (Polynomial.C ((-conj w) ^ b * (Nat.choose (n - 1) b : ℂ)) * X ^ b)).coeff (n - 1 - k) =
        if a + b = n - 1 - k then
          ((-w) ^ (n - 1 - a) * (Nat.choose (n - 1) a : ℂ)) *
          ((-conj w) ^ b * (Nat.choose (n - 1) b : ℂ))
        else 0 := by
    intro a b
    have heq : Polynomial.C ((-w) ^ (n - 1 - a) * (Nat.choose (n - 1) a : ℂ)) * X ^ a *
        (Polynomial.C ((-conj w) ^ b * (Nat.choose (n - 1) b : ℂ)) * X ^ b) =
        Polynomial.C (((-w) ^ (n - 1 - a) * (Nat.choose (n - 1) a : ℂ)) *
          ((-conj w) ^ b * (Nat.choose (n - 1) b : ℂ))) * X ^ (a + b) := by
      simp only [map_mul, pow_add]; ring
    rw [heq, coeff_C_mul_X_pow]
    by_cases h : n - 1 - k = a + b
    · simp [h]
    · have h' : a + b ≠ n - 1 - k := Ne.symm h
      simp [h, h']
  simp_rw [hterm]
  have hcollapse : ∑ a ∈ range n, ∑ b ∈ range n,
      (if a + b = n - 1 - k then
        ((-w) ^ (n - 1 - a) * (Nat.choose (n - 1) a : ℂ)) *
        ((-conj w) ^ b * (Nat.choose (n - 1) b : ℂ))
      else 0) =
      ∑ b ∈ range (n - k),
        ((-w) ^ (b + k) * (Nat.choose (n - 1) (n - 1 - k - b) : ℂ)) *
        ((-conj w) ^ b * (Nat.choose (n - 1) b : ℂ)) := by
    rw [sum_comm]
    have hsub : range (n - k) ⊆ range n := range_mono (by omega)
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun b hb => ?_
      have hblt : b < n - k := mem_range.mp hb
      have hamem : n - 1 - k - b ∈ range n := mem_range.mpr (by omega)
      rw [sum_eq_single (n - 1 - k - b)]
      · have hsum_ab : n - 1 - k - b + b = n - 1 - k := by omega
        have hsub_a : n - 1 - (n - 1 - k - b) = b + k := by omega
        simp [hsum_ab, hsub_a]
      · intro a _ hne
        have : a + b ≠ n - 1 - k := by omega
        simp [this]
      · intro hnot; exact absurd hamem hnot
    · intro b _ hbnot
      have hbge : n - k ≤ b := by
        simp only [mem_range, not_lt] at hbnot; exact hbnot
      refine sum_eq_zero fun a _ => ?_
      have : a + b ≠ n - 1 - k := by omega
      simp [this]
  rw [hcollapse]
  unfold radPoly
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hblt : b < n - k := mem_range.mp hb
  have hch : Nat.choose (n - 1) (n - 1 - k - b) = Nat.choose (n - 1) (b + k) := by
    have := Nat.choose_symm (show b + k ≤ n - 1 by omega)
    have hsub : n - 1 - (b + k) = n - 1 - k - b := by omega
    rw [hsub] at this
    exact this
  rw [hch, ← Complex.ofReal_pow, norm_sq_eq_mul_conj w]
  have hsign : (-w) ^ (b + k) * (-conj w) ^ b = (-1 : ℂ) ^ k * w ^ k * (w * conj w) ^ b := by
    rw [pow_add]
    have : (-w) ^ b * (-conj w) ^ b = (w * conj w) ^ b := by
      rw [← mul_pow]; congr 1; ring
    calc (-w) ^ b * (-w) ^ k * (-conj w) ^ b
        = (-w) ^ k * ((-w) ^ b * (-conj w) ^ b) := by ring
      _ = ((-1 : ℂ) * w) ^ k * (w * conj w) ^ b := by rw [this]; congr 2; ring
      _ = (-1 : ℂ) ^ k * w ^ k * (w * conj w) ^ b := by rw [mul_pow]
  push_cast
  calc (-w) ^ (b + k) * (Nat.choose (n - 1) (b + k) : ℂ) * ((-conj w) ^ b * (Nat.choose (n - 1) b : ℂ))
      = ((-w) ^ (b + k) * (-conj w) ^ b) * ((Nat.choose (n - 1) b : ℂ) * (Nat.choose (n - 1) (b + k) : ℂ)) := by ring
    _ = (-1 : ℂ) ^ k * w ^ k * (w * conj w) ^ b * ((Nat.choose (n - 1) b : ℂ) * (Nat.choose (n - 1) (b + k) : ℂ)) := by rw [hsign]
    _ = (-1 : ℂ) ^ k * (w ^ k * ((Nat.choose (n - 1) b : ℂ) * (Nat.choose (n - 1) (b + k) : ℂ) * (w * conj w) ^ b)) := by ring

/-- Proposition 2.1: constancy on the unit circle implies the `n - 1` Fourier equations. -/
private theorem fourier_of_const_on_unit_circle {n : ℕ} {W : Finset ℂ} {C : ℝ}
    (hC : ∀ z : ℂ, ‖z‖ = 1 → ∑ w ∈ W, ‖z - w‖ ^ (2 * n - 2) = C)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∑ w ∈ W, w ^ k * (radPoly n k (‖w‖ ^ 2) : ℂ) = 0 := by
  have hzero := congrArg (fun p : ℂ[X] => p.coeff (n - 1 - k)) (fourierPoly_eq_zero hC)
  simp only [fourierPoly, coeff_sub, coeff_zero, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow] at hzero
  have hne : n - 1 - k ≠ n - 1 := by omega
  simp only [hne, ite_false, sub_zero] at hzero
  have hsum : ∑ w ∈ W, (-1 : ℂ) ^ k * (w ^ k * (radPoly n k (‖w‖ ^ 2) : ℂ)) = 0 := by
    simpa [coeff_term_eq n k hk1 hkn] using hzero
  rw [← mul_sum] at hsum
  have hunit : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  exact (mul_eq_zero.mp hsum).resolve_left hunit

/-! ## Step 2: Equal-radius classification via the Fejér kernel (Proposition 3.1) -/

private lemma fejer_sum_eq {n : ℕ} {W : Finset ℂ}
    (hcard : W.card = n) {w0 : ℂ}
    (hunit : ∀ w ∈ W, ‖w / w0‖ = 1)
    (hmom : ∀ k : ℕ, 1 ≤ k → k < n → ∑ w ∈ W, (w / w0) ^ k = 0) :
    ∑ w ∈ W, ((‖∑ ℓ ∈ range n, (w / w0) ^ ℓ‖ ^ 2 : ℝ) : ℂ) = ((n : ℂ) ^ 2) := by
  have hpair : ∀ w ∈ W, ((‖∑ ℓ ∈ range n, (w / w0) ^ ℓ‖ ^ 2 : ℝ) : ℂ) =
      ∑ ℓ ∈ range n, ∑ m ∈ range n, (w / w0) ^ ℓ * (conj (w / w0)) ^ m := by
    intro w _
    rw [norm_sq_eq_mul_conj, map_sum, sum_mul_sum]
    refine sum_congr rfl fun ℓ _ => sum_congr rfl fun m _ => ?_
    rw [map_pow]
  rw [sum_congr rfl hpair, sum_comm]
  have hdiag : ∀ ℓ m : ℕ, ℓ < n → m < n →
      ∑ w ∈ W, (w / w0) ^ ℓ * (conj (w / w0)) ^ m = if ℓ = m then (n : ℂ) else 0 := by
    intro ℓ m hℓ hm
    have hpow : ∀ w ∈ W, (w / w0) ^ ℓ * (conj (w / w0)) ^ m =
        if ℓ = m then 1
        else if m < ℓ then (w / w0) ^ (ℓ - m)
        else conj ((w / w0) ^ (m - ℓ)) := by
      intro w hw
      have huc : (w / w0) * conj (w / w0) = 1 := by
        have := norm_sq_eq_mul_conj (w / w0)
        rw [hunit w hw] at this
        simpa using this.symm
      by_cases heq : ℓ = m
      · subst heq
        simp only [ite_true]
        rw [← mul_pow, huc, one_pow]
      · simp only [heq, ite_false]
        by_cases hlt : m < ℓ
        · simp only [hlt, ite_true]
          conv_lhs => rw [show ℓ = (ℓ - m) + m by omega, pow_add]
          calc (w / w0) ^ (ℓ - m) * (w / w0) ^ m * conj (w / w0) ^ m
              = (w / w0) ^ (ℓ - m) * ((w / w0) * conj (w / w0)) ^ m := by rw [mul_pow]; ring
            _ = (w / w0) ^ (ℓ - m) := by rw [huc, one_pow, mul_one]
        · simp only [hlt, ite_false]
          have hlt' : ℓ < m := by omega
          conv_lhs => rw [show m = (m - ℓ) + ℓ by omega, pow_add]
          calc (w / w0) ^ ℓ * (conj (w / w0) ^ (m - ℓ) * conj (w / w0) ^ ℓ)
              = conj (w / w0) ^ (m - ℓ) * ((w / w0) * conj (w / w0)) ^ ℓ := by rw [mul_pow]; ring
            _ = conj ((w / w0) ^ (m - ℓ)) := by rw [huc, one_pow, mul_one, map_pow]
    rw [sum_congr rfl hpow]
    by_cases heq : ℓ = m
    · simp [heq, hcard]
    · simp only [heq, ite_false]
      by_cases hlt : m < ℓ
      · simp only [hlt, ite_true]
        exact hmom (ℓ - m) (by omega) (by omega)
      · simp only [hlt, ite_false]
        rw [← map_sum, hmom (m - ℓ) (by omega) (by omega), map_zero]
  calc ∑ ℓ ∈ range n, ∑ w ∈ W, ∑ m ∈ range n, (w / w0) ^ ℓ * (conj (w / w0)) ^ m
      = ∑ ℓ ∈ range n, ∑ m ∈ range n, ∑ w ∈ W, (w / w0) ^ ℓ * (conj (w / w0)) ^ m := by
        refine sum_congr rfl fun ℓ _ => sum_comm
    _ = ∑ ℓ ∈ range n, ∑ m ∈ range n, (if ℓ = m then (n : ℂ) else 0) := by
        refine sum_congr rfl fun ℓ hℓ => sum_congr rfl fun m hm =>
          hdiag ℓ m (mem_range.mp hℓ) (mem_range.mp hm)
    _ = ∑ ℓ ∈ range n, (n : ℂ) := by
        refine sum_congr rfl fun ℓ hℓ => by simp [hℓ]
    _ = (n : ℂ) ^ 2 := by simp [sq]

private lemma exists_exp_of_pow_eq_one {n : ℕ} (hn : 1 ≤ n) {u : ℂ} (hu : u ^ n = 1) :
    ∃ k ∈ range n, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) = u := by
  have hne : u ≠ 0 := by intro h; rw [h, zero_pow (by omega)] at hu; exact zero_ne_one hu
  have harg := Complex.norm_mul_exp_arg_mul_I u
  have hnorm : ‖u‖ = 1 := by
    have hp : ‖u‖ ^ n = 1 := by rw [← norm_pow, hu, norm_one]
    nlinarith [norm_nonneg u, pow_eq_one_iff_of_nonneg (norm_nonneg u) (by omega : n ≠ 0) |>.mp hp]
  rw [hnorm, Complex.ofReal_one, one_mul] at harg
  have hexp1 : Complex.exp ((n : ℂ) * ((Complex.arg u : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, harg, hu]
  rw [Complex.exp_eq_one_iff] at hexp1
  obtain ⟨m, hm⟩ := hexp1
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hθ : (Complex.arg u : ℂ) * Complex.I = 2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ) := by
    have : (n : ℂ) * ((Complex.arg u : ℂ) * Complex.I) = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
    rw [eq_div_iff hn0]
    linear_combination this
  let k : ℕ := (m % (n : ℤ)).toNat
  have hkm : (m % (n : ℤ)) = (k : ℤ) := by
    have hnn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by exact_mod_cast (by omega : n ≠ 0))
    exact (Int.toNat_of_nonneg hnn).symm
  have hklt : k < n := by
    have hlt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast (by omega : 0 < n))
    omega
  refine ⟨k, mem_range.mpr hklt, ?_⟩
  rw [← harg, hθ]
  have hdiv : (m : ℂ) = (k : ℂ) + ((m / (n : ℤ) : ℤ) : ℂ) * (n : ℂ) := by
    have hz : m = m % (n : ℤ) + (m / (n : ℤ)) * (n : ℤ) := by linarith [Int.emod_add_mul_ediv m (n : ℤ)]
    rw [hkm] at hz
    exact_mod_cast hz
  rw [hdiv]
  have hsplit : 2 * Real.pi * Complex.I * ((k : ℂ) + ((m / (n : ℤ) : ℤ) : ℂ) * (n : ℂ)) / (n : ℂ) =
      2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) + ((m / (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hn0]
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma regularPolygon_card_le (n : ℕ) (c a : ℂ) : (regularPolygon n c a).card ≤ n := by
  unfold regularPolygon
  exact (card_image_le).trans (by simp)

/-- Proposition 3.1: equal positive radii plus vanishing angular power sums force a regular
`n`-gon centered at `0`. -/
private theorem regularPolygon_of_equal_radius {n : ℕ} (hn : 1 ≤ n) {W : Finset ℂ}
    (hcard : W.card = n) {r : ℝ} (hr : 0 < r)
    (hrad : ∀ w ∈ W, ‖w‖ = r)
    (hmom : ∀ k : ℕ, 1 ≤ k → k < n → ∑ w ∈ W, w ^ k = 0) :
    ∃ a : ℂ, a ≠ 0 ∧ W = regularPolygon n 0 a := by
  have hne : W.Nonempty := card_pos.mp (by omega)
  obtain ⟨w0, hw0⟩ := hne
  have hw0_ne : w0 ≠ 0 := by
    intro h; have := hrad w0 hw0; rw [h, norm_zero] at this; linarith
  have hunit : ∀ w ∈ W, ‖w / w0‖ = 1 := by
    intro w hw; rw [norm_div, hrad w hw, hrad w0 hw0, div_self hr.ne']
  have hmom' : ∀ k : ℕ, 1 ≤ k → k < n → ∑ w ∈ W, (w / w0) ^ k = 0 := by
    intro k hk1 hkn
    have hrew : ∑ w ∈ W, (w / w0) ^ k = (w0 ^ k)⁻¹ * ∑ w ∈ W, w ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun w _ => by rw [div_pow, div_eq_inv_mul]
    rw [hrew, hmom k hk1 hkn, mul_zero]
  have hfejerC := fejer_sum_eq hcard hunit hmom'
  have hfejer : ∑ w ∈ W, ‖∑ ℓ ∈ range n, (w / w0) ^ ℓ‖ ^ 2 = (n : ℝ) ^ 2 := by
    exact_mod_cast hfejerC
  rw [← add_sum_erase _ _ hw0] at hfejer
  have hself : ‖∑ ℓ ∈ range n, (w0 / w0) ^ ℓ‖ ^ 2 = (n : ℝ) ^ 2 := by
    rw [div_self hw0_ne]; simp [sq]
  rw [hself] at hfejer
  have herase_zero : ∑ w ∈ W.erase w0, ‖∑ ℓ ∈ range n, (w / w0) ^ ℓ‖ ^ 2 = 0 := by linarith
  have hpow1 : ∀ w ∈ W, (w / w0) ^ n = 1 := by
    intro w hw
    by_cases hww0 : w = w0
    · rw [hww0, div_self hw0_ne, one_pow]
    · have hmem : w ∈ W.erase w0 := mem_erase.mpr ⟨hww0, hw⟩
      have hterm0 : ‖∑ ℓ ∈ range n, (w / w0) ^ ℓ‖ ^ 2 = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)).mp herase_zero w hmem
      have hgsum : ∑ ℓ ∈ range n, (w / w0) ^ ℓ = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
      have hgm := geom_sum_mul (w / w0) n
      rw [hgsum, zero_mul] at hgm
      exact sub_eq_zero.mp hgm.symm
  have hsub : W ⊆ regularPolygon n 0 w0 := by
    intro w hw
    obtain ⟨k, hk, hexp⟩ := exists_exp_of_pow_eq_one hn (hpow1 w hw)
    unfold regularPolygon
    refine mem_image.mpr ⟨k, hk, ?_⟩
    rw [zero_add, hexp, mul_div_cancel₀ _ hw0_ne]
  refine ⟨w0, hw0_ne, eq_of_subset_of_card_le hsub ?_⟩
  exact (regularPolygon_card_le n 0 w0).trans hcard.symm.le


theorem solve_ge607 : OMA.R_nikolov_rafailov_constant_powered_distance_sums_R1.H2 := by
  intro n hn607 W hcard c ρ hρ ⟨C, hC⟩
  let φ : ℂ → ℂ := fun w => (w - c) / (ρ : ℂ)
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have : x - c = y - c := (div_left_inj' hρC).mp hxy
    exact sub_left_inj.mp this
  let W' : Finset ℂ := W.image φ
  have hcard' : W'.card = n := (card_image_of_injective W hφ_inj).trans hcard
  have hconst' : ∀ z : ℂ, ‖z‖ = 1 → ∑ u ∈ W', ‖z - u‖ ^ (2 * n - 2) = C / ρ ^ (2 * n - 2) := by
    intro z hz
    rw [sum_image (fun x _ y _ hxy => hφ_inj hxy)]
    have hzc : ‖c + (ρ : ℂ) * z - c‖ = ρ := by
      have : c + (ρ : ℂ) * z - c = (ρ : ℂ) * z := by ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, hz, mul_one]
    have hsum_orig := hC (c + (ρ : ℂ) * z) hzc
    have hterm : ∀ w ∈ W, ‖z - φ w‖ ^ (2 * n - 2) = ‖c + (ρ : ℂ) * z - w‖ ^ (2 * n - 2) / ρ ^ (2 * n - 2) := by
      intro w _
      have heq : z - φ w = (c + (ρ : ℂ) * z - w) / (ρ : ℂ) := by
        dsimp [φ]; field_simp [hρC]; ring
      rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_pow]
    rw [sum_congr rfl hterm, ← sum_div, hsum_orig]
  have hf : ∀ k : ℕ, 1 ≤ k → k < n → ∑ u ∈ W', u ^ k * (radPoly n k (‖u‖ ^ 2) : ℂ) = 0 :=
    fun k hk1 hkn => fourier_of_const_on_unit_circle hconst' hk1 hkn
  obtain ⟨r, hr, hrad⟩ : ∃ r : ℝ, 0 < r ∧ ∀ u ∈ W', ‖u‖ = r := by
    obtain _ | m := n
    · omega
    let e : Fin (m + 1) ≃ ↥W' := (Finset.equivFinOfCardEq hcard').symm
    let L := Complex.orthonormalBasisOneI.repr
    let a := fun i => L (e i).val
    have ha : ∃ i, a i ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsub0 : W' ⊆ ({0} : Finset ℂ) := by
        intro u hu
        obtain ⟨i, hi⟩ := e.surjective ⟨u, hu⟩
        have hai := hall i
        have hu0 : u = 0 := by
          have : L u = 0 := by simpa [a, hi] using hai
          exact L.map_eq_zero_iff.mp this
        simp [hu0]
      have hle : W'.card ≤ 1 := (card_le_card hsub0).trans (by simp)
      omega
    have hconstE : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ‖x - 0‖ = 1 →
        (∑ i, ‖x - a i‖ ^ (2 * m)) = K := by
      refine ⟨C / ρ ^ (2 * (m + 1) - 2), ?_⟩
      intro x hx
      obtain ⟨z, rfl⟩ := L.surjective x
      simp only [sub_zero, LinearIsometryEquiv.norm_map] at hx
      simp only [a, ← map_sub, LinearIsometryEquiv.norm_map]
      rw [e.sum_comp (fun i : ↥W' => ‖z - i.val‖ ^ (2 * m))]
      have h2m : 2 * m = 2 * (m + 1) - 2 := by omega
      rw [h2m]
      exact (Finset.sum_attach W' (fun u => ‖z - u‖ ^ (2 * (m + 1) - 2))).trans (hconst' z hx)
    obtain ⟨_, r, hr, he, _⟩ := (NRPlanar.constant_distance_potential_planar_rigidity
      m (m + 1) (by omega) a 0 1 one_pos ha hconstE).2 rfl
    refine ⟨r, hr, ?_⟩
    intro u hu
    obtain ⟨i, hi⟩ := e.surjective ⟨u, hu⟩
    simpa [a, hi] using he i
  have hmom : ∀ k : ℕ, 1 ≤ k → k < n → ∑ u ∈ W', u ^ k = 0 := by
    intro k hk1 hkn
    have hfk := hf k hk1 hkn
    have hrew : ∑ u ∈ W', u ^ k * (radPoly n k (‖u‖ ^ 2) : ℂ) =
        (radPoly n k (r ^ 2) : ℂ) * ∑ u ∈ W', u ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun u hu => by rw [hrad u hu]; ring
    rw [hrew] at hfk
    have hpos : (radPoly n k (r ^ 2) : ℂ) ≠ 0 := by
      exact_mod_cast (radPoly_pos hkn (sq_nonneg r)).ne'
    exact (mul_eq_zero.mp hfk).resolve_left hpos
  obtain ⟨a', ha', hpoly⟩ := regularPolygon_of_equal_radius (by omega) hcard' hr hrad hmom
  refine ⟨(ρ : ℂ) * a', mul_ne_zero hρC ha', ?_⟩
  ext w
  constructor
  · intro hw
    have hmem : φ w ∈ regularPolygon n 0 a' := hpoly ▸ mem_image_of_mem φ hw
    unfold regularPolygon at hmem ⊢
    obtain ⟨k, hk, heq⟩ := mem_image.mp hmem
    refine mem_image.mpr ⟨k, hk, ?_⟩
    rw [zero_add] at heq
    have : w - c = (ρ : ℂ) * (a' * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) := by
      dsimp [φ] at heq
      rw [mul_comm]
      exact (div_eq_iff hρC).mp heq.symm
    linear_combination -this
  · intro hw
    unfold regularPolygon at hw
    obtain ⟨k, hk, heq⟩ := mem_image.mp hw
    have hmem : φ w ∈ W' := by
      rw [hpoly]; unfold regularPolygon
      refine mem_image.mpr ⟨k, hk, ?_⟩
      rw [zero_add]
      dsimp [φ]; rw [← heq]; field_simp [hρC]; ring
    obtain ⟨w1, hw1, hφeq⟩ := mem_image.mp hmem
    rwa [hφ_inj hφeq] at hw1

end NRBridge

theorem OMA.solution : OMA.R_nikolov_rafailov_constant_powered_distance_sums_R1.H2 :=
  NRBridge.solve_ge607
