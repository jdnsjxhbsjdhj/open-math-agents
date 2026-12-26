import OMAStatements.S_heisenberg_icosahedron_single_metamagnetic_transition
/-!
Credit: @mrjohnson27
The two directions of the unrestricted minimum-energy differentiability
criterion are proved using compactness of the spin domain and a little-o
estimate for nearby minimizers. Saturation is resolved by a spectral
energy bound. The remaining subproblems are a bracketed coexistence
of distinct ground-state magnetizations and exclusion of multiple
coexistence fields below saturation. Neither subproblem assumes a
restricted symmetry family.
-/



namespace IcoGraph
open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition
open scoped BigOperators

private def adjZ : Fin 12 → Fin 12 → ℤ :=
  ![
    ![0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    ![0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1],
    ![1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0],
    ![0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1],
    ![1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0],
    ![1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1],
    ![1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0],
    ![0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1],
    ![0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0]]

private def anti : Fin 12 → Fin 12 := ![3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8]

set_option maxRecDepth 10000 in
theorem adjZ_symm : ∀ i j, adjZ i j = adjZ j i := by decide

set_option maxRecDepth 10000 in
theorem adjZ_diag : ∀ i, adjZ i i = 0 := by decide

set_option maxRecDepth 10000 in
theorem adjZ_row : ∀ i, (∑ j, adjZ i j) = 5 := by decide

set_option maxRecDepth 10000 in
theorem adjZ_sq : ∀ i j, (∑ l, adjZ i l * adjZ l j) =
    3*(if i=j then 1 else 0)+2-2*(if anti i=j then 1 else 0) := by decide

theorem anti_inv : Function.Involutive anti := by intro i; fin_cases i <;> decide

private def A (i j : Fin 12) : ℝ := adjZ i j

lemma A_symm (i j : Fin 12) : A i j = A j i := by unfold A; rw [adjZ_symm]
lemma A_diag (i : Fin 12) : A i i = 0 := by unfold A; rw [adjZ_diag]; norm_num
lemma A_row (i : Fin 12) : ∑ j, A i j = 5 := by unfold A; exact_mod_cast adjZ_row i
lemma A_col (j : Fin 12) : ∑ i, A i j = 5 := by simp_rw [A_symm _ j]; exact A_row j
lemma A_sq (i j : Fin 12) : (∑ l, A i l * A l j) =
    3*(if i=j then 1 else 0)+2-2*(if anti i=j then 1 else 0) := by
  unfold A
  have h := adjZ_sq i j
  exact_mod_cast h

lemma phi_pos : 1 < φ := by
  unfold φ
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg 5
  nlinarith
lemma phi_sq : φ^2=φ+1 := by
  unfold φ
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

set_option maxHeartbeats 0 in
lemma edge_iff (i j : Fin 12) : IsEdge i j ↔ adjZ i j = 1 := by
  unfold IsEdge
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Real.dist_eq, sq_abs]
  have hp := phi_pos
  have hq := phi_sq
  fin_cases i <;> fin_cases j <;>
    norm_num [adjZ,vertex,Fin.sum_univ_succ] <;> nlinarith

open Classical in
lemma A_edge (i j : Fin 12) : A i j = if IsEdge i j then 1 else 0 := by
  classical
  have hz : adjZ i j = 0 ∨ adjZ i j = 1 := by fin_cases i <;> fin_cases j <;> decide
  rcases hz with h|h
  · have hn : ¬IsEdge i j := by rw [edge_iff,h]; decide
    simp [A,h,hn]
  · have he : IsEdge i j := (edge_iff i j).mpr h
    simp [A,h,he]

end IcoGraph


namespace IcoGraph
open scoped BigOperators

private abbrev Vec := Fin 12 → ℝ
private noncomputable def dot (x y : Vec) : ℝ := ∑ i, x i*y i
private noncomputable def ax (x : Vec) : Vec := fun i => ∑ j, A i j*x j
private noncomputable def q (x : Vec) : ℝ := ∑ i, (x i)^2
private noncomputable def total (x : Vec) : ℝ := ∑ i, x i

lemma dot_self (x : Vec) : dot x x=q x := by simp [dot,q,pow_two]
lemma q_nonneg (x : Vec) : 0≤q x := by unfold q; positivity
lemma dot_symm (x y : Vec) : dot x y=dot y x := by simp [dot,mul_comm]

lemma ax_symm (x y : Vec) : dot x (ax y)=dot (ax x) y := by
  unfold dot ax
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [A_symm j i]
  ring

lemma ax_sq (x : Vec) (i : Fin 12) : ax (ax x) i=3*x i+2*total x-2*x (anti i) := by
  calc
    ax (ax x) i = ∑ k, (∑ j, A i j*A j k)*x k := by
      unfold ax
      simp_rw [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      simp_rw [A_sq]
      have h (j : Fin 12) : (3*(if i=j then (1:ℝ) else 0)+2-2*(if anti i=j then 1 else 0))*x j =
          (if i=j then 3*x j else 0)+2*x j-(if anti i=j then 2*x j else 0) := by
        split_ifs <;> ring
      simp_rw [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
      simp [total]

private noncomputable def antiEquiv : Equiv.Perm (Fin 12) := ⟨anti,anti,anti_inv,anti_inv⟩

lemma anti_q (x : Vec) : q (fun i => x (anti i))=q x := by
  unfold q
  exact Equiv.sum_comp antiEquiv (fun i => (x i)^2)

lemma anti_lower (x : Vec) : -q x ≤ dot x (fun i => x (anti i)) := by
  have h : 0≤∑ i, (x i+x (anti i))^2 := by positivity
  have h' : (∑ i, (x i+x (anti i))^2)=q x+q (fun i => x (anti i))+2*dot x (fun i => x (anti i)) := by
    unfold q dot
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [h',anti_q] at h
  linarith

lemma ax_q_centered (x : Vec) (hx : total x=0) : q (ax x)≤5*q x := by
  have h : q (ax x)=dot x (ax (ax x)) := by rw [ax_symm, dot_self]
  rw [h]
  have he : dot x (ax (ax x)) = 3*q x-2*dot x (fun i => x (anti i)) := by
    unfold dot q
    simp_rw [ax_sq,hx, mul_zero,add_zero]
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he]
  linarith [anti_lower x]

/-- The minimum Rayleigh quotient on the centered subspace is at
least -√5, using only A²=3I+2J−2P and Cauchy–Schwarz. -/
theorem centered_lower (x : Vec) (hx : total x=0) : -Real.sqrt 5*q x≤dot x (ax x) := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (ax x)
  change (dot x (ax x))^2≤q x*q (ax x) at hc
  have hh : (dot x (ax x))^2≤(Real.sqrt 5*q x)^2 := by
    calc
      _ ≤ q x*q (ax x) := hc
      _ ≤ q x*(5*q x) := mul_le_mul_of_nonneg_left (ax_q_centered x hx) (q_nonneg x)
      _ = _ := by rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]; ring
  simpa only [neg_mul] using (abs_le_of_sq_le_sq' hh (mul_nonneg (Real.sqrt_nonneg 5) (q_nonneg x))).1

lemma ax_add_const (x : Vec) (c : ℝ) (i : Fin 12) : ax (fun j => x j+c) i=ax x i+5*c := by
  unfold ax
  simp_rw [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,A_row]

lemma total_ax (x : Vec) : total (ax x)=5*total x := by
  unfold total ax
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,A_col,←Finset.mul_sum]

lemma total_centered (x : Vec) : total (fun i => x i-total x/12)=0 := by
  unfold total
  rw [Finset.sum_sub_distrib]
  norm_num [Finset.sum_const]
  ring

lemma q_shift (x : Vec) (c : ℝ) : q (fun i => x i+c)=q x+2*c*total x+12*c^2 := by
  unfold q total
  have h (i : Fin 12) : (x i+c)^2=(x i)^2+(2*c)*x i+c^2 := by ring
  simp_rw [h,Finset.sum_add_distrib,←Finset.mul_sum]
  norm_num [Finset.sum_const]

lemma dot_shift (x : Vec) (c : ℝ) (hx : total x=0) :
    dot (fun i => x i+c) (ax (fun i => x i+c))=dot x (ax x)+60*c^2 := by
  unfold dot
  simp_rw [ax_add_const]
  have h (i : Fin 12) : (x i+c)*(ax x i+5*c)=x i*ax x i+5*c*x i+c*ax x i+5*c^2 := by ring
  simp_rw [h,Finset.sum_add_distrib,←Finset.mul_sum]
  change (∑ i, x i*ax x i)+5*c*total x+c*total (ax x)+5*(∑ _ : Fin 12, c^2)=_
  rw [total_ax,hx]
  norm_num [Finset.sum_const]
  ring

/-- Spectral lower bound for an arbitrary real scalar coordinate. -/
theorem scalar_lower (x : Vec) :
    -Real.sqrt 5*q x+(5+Real.sqrt 5)/12*(total x)^2≤dot x (ax x) := by
  let c := total x/12
  let u : Vec := fun i => x i-c
  have hu : total u=0 := total_centered x
  have hx : (fun i => u i+c)=x := by funext i; dsimp [u]; ring
  have hq := q_shift u c
  rw [hx,hu] at hq
  have hd := dot_shift u c hu
  rw [hx] at hd
  have hh := centered_lower u hu
  have hc : total x=12*c := by dsimp [c]; ring
  rw [hc]
  rw [hd,hq]
  nlinarith

end IcoGraph


namespace IcoGraph
open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition
open scoped BigOperators

private abbrev Spins := Fin 12 → EuclideanSpace ℝ (Fin 3)
private noncomputable def coordinate (s : Spins) (j : Fin 3) : Vec := fun i => s i j
private noncomputable def exch (s : Spins) : ℝ := by
  classical exact ∑ u, ∑ v, if u < v ∧ IsEdge u v then inner ℝ (s u) (s v) else 0
private noncomputable def fieldTotal (s : Spins) : ℝ := ∑ v, inner ℝ (s v) ez

lemma energy_split (h : ℝ) (s : Spins) : energy h s=exch s-h*fieldTotal s := rfl

lemma inner_coord (x y : EuclideanSpace ℝ (Fin 3)) : inner ℝ x y=∑ j, x j*y j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,mul_comm]

lemma field_eq (s : Spins) : fieldTotal s=total (coordinate s 2) := by
  unfold fieldTotal total coordinate ez
  simp [EuclideanSpace.inner_single_right]

lemma exch_double (s : Spins) : 2*exch s=∑ i, ∑ j, A i j * inner ℝ (s i) (s j) := by
  classical
  let F (i j : Fin 12) := A i j * inner ℝ (s i) (s j)
  have hf (i j : Fin 12) : F i j=F j i := by unfold F; rw [A_symm j i,real_inner_comm (s i) (s j)]
  have hd (i : Fin 12) : F i i=0 := by simp [F,A_diag]
  have hs (i j : Fin 12) : F i j=(if i < j then F i j else 0)+(if j < i then F j i else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · have hn:=not_lt_of_ge h.le
      simp [h,hn]
    · subst j; simp [hd]
    · have hn:=not_lt_of_ge h.le
      simp [h,hn,hf i j]
  have he : exch s=∑ i, ∑ j, if i < j then F i j else 0 := by
    unfold exch
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    unfold F
    rw [A_edge]
    by_cases h : i < j <;> by_cases g : IsEdge i j <;> simp [h,g]
  change _ = ∑ i, ∑ j, F i j
  have hsplit : (∑ i : Fin 12, ∑ j : Fin 12, F i j)=
      ∑ i : Fin 12, ∑ j : Fin 12, ((if i < j then F i j else 0)+(if j < i then F j i else 0)) := by
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    exact hs i j
  rw [hsplit]
  simp_rw [Finset.sum_add_distrib]
  rw [he]
  have hcomm : (∑ i : Fin 12, ∑ j : Fin 12, if j < i then F j i else 0)=
      ∑ i : Fin 12, ∑ j : Fin 12, if i < j then F i j else 0 := Finset.sum_comm
  rw [hcomm]
  ring

lemma exch_coords (s : Spins) : 2*exch s=∑ j : Fin 3, dot (coordinate s j) (ax (coordinate s j)) := by
  rw [exch_double]
  simp_rw [inner_coord,Finset.mul_sum]
  unfold dot coordinate ax
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ i : Fin 12, ∑ k : Fin 3, ∑ j : Fin 12, A i j*(s i k*s j k) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ k : Fin 3, ∑ i : Fin 12, ∑ j : Fin 12, A i j*(s i k*s j k) := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

lemma unit_q_total (s : Spins) (hs : ∀ i, ‖s i‖=1) : ∑ j : Fin 3, q (coordinate s j)=12 := by
  unfold q coordinate
  rw [Finset.sum_comm]
  simp_rw [←EuclideanSpace.real_norm_sq_eq,hs]
  norm_num

lemma coord_le_one (s : Spins) (hs : ∀ i, ‖s i‖=1) (i : Fin 12) (j : Fin 3) : s i j≤1 := by
  have h : (s i j)^2≤∑ k : Fin 3,(s i k)^2 := Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  rw [←EuclideanSpace.real_norm_sq_eq,hs] at h
  exact (abs_le_of_sq_le_sq' h (by norm_num)).2

lemma field_le (s : Spins) (hs : ∀ i, ‖s i‖=1) : fieldTotal s≤12 := by
  rw [field_eq]
  unfold total coordinate
  calc
    _ ≤ ∑ _i : Fin 12, (1:ℝ) := Finset.sum_le_sum (fun i _ => coord_le_one s hs i 2)
    _ = _ := by norm_num

/-- A global quadratic lower bound in the actual magnetisation coordinate. -/
theorem energy_lower (h : ℝ) (s : Spins) (hs : ∀ i, ‖s i‖=1) :
    -6*Real.sqrt 5+(5+Real.sqrt 5)/24*(fieldTotal s)^2-h*fieldTotal s≤energy h s := by
  have hl (j : Fin 3) := scalar_lower (coordinate s j)
  have hsum := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin 3))) => hl j)
  rw [←exch_coords] at hsum
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  rw [unit_q_total s hs] at hsum
  have hm : (fieldTotal s)^2 ≤ ∑ j : Fin 3,(total (coordinate s j))^2 := by
    rw [field_eq]
    exact Finset.single_le_sum (f:=fun j : Fin 3 => (total (coordinate s j))^2) (fun j _ => sq_nonneg _) (Finset.mem_univ (2:Fin 3))
  have hc : 0≤(5+Real.sqrt 5)/12 := by positivity
  have hh := mul_le_mul_of_nonneg_left hm hc
  rw [energy_split]
  linarith

lemma ez_norm : ‖ez‖=1 := by simp [ez]

lemma aligned_energy (h : ℝ) : energy h (fun _ => ez)=30-12*h := by
  have hf : fieldTotal (fun _ => ez)=12 := by
    unfold fieldTotal
    have h : inner ℝ ez ez=1 := by rw [real_inner_self_eq_norm_sq,ez_norm]; norm_num
    change (∑ _ : Fin 12, inner ℝ ez ez)=12
    rw [h]
    norm_num
  have he := exch_double (fun _ => ez)
  have h : inner ℝ ez ez=1 := by rw [real_inner_self_eq_norm_sq,ez_norm]; norm_num
  simp_rw [h,mul_one,A_row] at he
  norm_num at he
  rw [energy_split,hf]
  linarith

/-- Saturation is exact for every h at least 5+√5. This known part of the
problem is not the unsaturated single-transition conjecture. -/
theorem saturated_ground (h : ℝ) (hh : 5+Real.sqrt 5≤h) : groundEnergy h=30-12*h := by
  have hl (s : Spins) (hs : ∀ i, ‖s i‖=1) : 30-12*h≤energy h s := by
    have hq:=energy_lower h s hs
    have hm:=field_le s hs
    have hc : 0≤(5+Real.sqrt 5)/24 := by positivity
    have hprod := mul_nonneg hc (sq_nonneg (12-fieldTotal s))
    have hlin := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hm)
    nlinarith
  unfold groundEnergy
  apply le_antisymm
  · apply csInf_le
    · refine ⟨30-12*h,?_⟩
      rintro e ⟨s,hs,rfl⟩; exact hl s hs
    · exact ⟨fun _ => ez,fun _ => ez_norm, (aligned_energy h).symm⟩
  · apply le_csInf
    · exact ⟨30-12*h,fun _ => ez,fun _ => ez_norm,(aligned_energy h).symm⟩
    · rintro e ⟨s,hs,rfl⟩; exact hl s hs

end IcoGraph


namespace IcoGraph
open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition
open scoped BigOperators
open Filter Topology Classical Asymptotics

private def unitStates : Set Spins := {s | ∀ i, ‖s i‖=1}

lemma unitStates_eq : unitStates=Set.pi Set.univ (fun _ : Fin 12 => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  ext s
  simp [unitStates,Set.mem_pi]

lemma unitStates_compact : IsCompact unitStates := by
  rw [unitStates_eq]
  exact isCompact_univ_pi (fun _ => isCompact_sphere _ _)

lemma unitStates_nonempty : unitStates.Nonempty :=
  ⟨fun _ => ez,fun _ => ez_norm⟩

lemma continuous_exch : Continuous exch := by
  unfold exch
  apply continuous_finsetSum
  intro u hu
  apply continuous_finsetSum
  intro v hv
  split_ifs
  · exact (continuous_apply u).inner (continuous_apply v)
  · exact continuous_const

lemma continuous_field : Continuous fieldTotal := by
  unfold fieldTotal
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).inner continuous_const)

lemma continuous_energy (h : ℝ) : Continuous (energy h) := by
  have he : energy h=(fun s => exch s-h*fieldTotal s) := funext (energy_split h)
  rw [he]
  exact continuous_exch.sub (continuous_const.mul continuous_field)

lemma ground_attained (h : ℝ) : ∃ s ∈ unitStates, groundEnergy h=energy h s := by
  obtain ⟨s,hs,hmin⟩ := unitStates_compact.exists_isMinOn unitStates_nonempty (continuous_energy h).continuousOn
  refine ⟨s,hs,?_⟩
  unfold groundEnergy
  apply le_antisymm
  · apply csInf_le
    · refine ⟨energy h s,?_⟩
      rintro e ⟨t,ht,rfl⟩; exact hmin ht
    · exact ⟨s,hs,rfl⟩
  · apply le_csInf
    · exact ⟨energy h s,s,hs,rfl⟩
    · rintro e ⟨t,ht,rfl⟩; exact hmin ht

lemma ground_le (h : ℝ) (s : Spins) (hs : s∈unitStates) : groundEnergy h≤energy h s := by
  obtain ⟨t,ht,hmin⟩ := unitStates_compact.exists_isMinOn unitStates_nonempty (continuous_energy h).continuousOn
  unfold groundEnergy
  apply csInf_le
  · exact ⟨energy h t,by rintro e ⟨v,hv,rfl⟩; exact hmin hv⟩
  · exact ⟨s,hs,rfl⟩

theorem deriv_of_minimizer (h d : ℝ) (s : Spins) (hs : s∈unitStates)
    (hm : groundEnergy h=energy h s) (hd : HasDerivAt groundEnergy d h) :
    d= -fieldTotal s := by
  let f : ℝ → ℝ := fun x => energy x s-groundEnergy x
  have he : HasDerivAt (fun x : ℝ => energy x s) (-fieldTotal s) h := by
    apply HasDerivAt.of_isLittleO
    apply (Asymptotics.isLittleO_zero _ _).congr_left
    intro x
    rw [energy_split,energy_split]
    simp only [smul_eq_mul]
    ring
  have hf : HasDerivAt f (-fieldTotal s-d) h := he.sub hd
  have hmin : IsLocalMin f h := by
    apply Eventually.of_forall
    intro x
    unfold f
    linarith [ground_le x s hs,hm]
  linarith [hmin.hasDerivAt_eq_zero hf]

theorem magnetization_jump_of_distinct_minimizers (h : ℝ) (s t : Spins)
    (hs : s∈unitStates) (ht : t∈unitStates)
    (hm : groundEnergy h=energy h s) (hn : groundEnergy h=energy h t)
    (hne : fieldTotal s≠fieldTotal t) : ¬DifferentiableAt ℝ groundEnergy h := by
  intro hd
  have hds := deriv_of_minimizer h _ s hs hm hd.hasDerivAt
  have hdt := deriv_of_minimizer h _ t ht hn hd.hasDerivAt
  exact hne (by linarith)

lemma field_abs_le (s : Spins) (hs : s∈unitStates) : |fieldTotal s|≤12 := by
  have hunit : (fun i => -s i) ∈ unitStates := by
    intro i; simpa using hs i
  have hn : fieldTotal (fun i => -s i) = -fieldTotal s := by
    simp [fieldTotal,Finset.sum_neg_distrib]
  have hl := field_le _ hunit
  rw [hn] at hl
  exact abs_le.mpr ⟨by linarith,field_le s hs⟩

lemma ground_lipschitz : LipschitzWith 12 groundEnergy := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  obtain ⟨s,hs,hms⟩ := ground_attained x
  obtain ⟨t,ht,hmt⟩ := ground_attained y
  have h1 := ground_le y s hs
  have h2 := ground_le x t ht
  rw [energy_split] at hms hmt h1 h2
  rw [Real.dist_eq,Real.dist_eq]
  change |groundEnergy x-groundEnergy y|≤12*|x-y|
  have habs (u : Spins) (hu : u∈unitStates) : |(x-y)*fieldTotal u|≤12*|x-y| := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left (field_abs_le u hu) (abs_nonneg (x-y))]
  have he1 : groundEnergy x-groundEnergy y≤ 12*|x-y| := by
    have hle : -(x-y)*fieldTotal t≤|(x-y)*fieldTotal t| := by rw [neg_mul]; exact neg_le_abs _
    linarith [habs t ht]
  have he2 : -(12*|x-y|)≤groundEnergy x-groundEnergy y := by
    have hle := le_abs_self ((x-y)*fieldTotal s)
    linarith [habs s hs]
  exact abs_le.mpr ⟨he2,he1⟩

lemma nearby_minimizers (h m ε : ℝ) (hε : 0<ε)
    (same : ∀ s∈unitStates, groundEnergy h=energy h s → fieldTotal s=m) :
    ∃ δ>0, ∀ x : ℝ, |x-h|<δ → ∀ t∈unitStates,
      groundEnergy x=energy x t → |fieldTotal t-m|<ε := by
  obtain ⟨s,hs,hms⟩ := ground_attained h
  let bad : Set Spins := unitStates ∩ {t | ε≤|fieldTotal t-m|}
  have hc : IsCompact bad := unitStates_compact.inter_right
    (isClosed_le continuous_const ((continuous_field.sub continuous_const).abs))
  by_cases hne : bad.Nonempty
  · obtain ⟨u,hu,hmu⟩ := hc.exists_isMinOn hne (continuous_energy h).continuousOn
    have hu0 : u∈unitStates := hu.1
    let gap := energy h u-groundEnergy h
    have hgap : 0<gap := by
      have hle := ground_le h u hu0
      by_contra hn
      have heq : groundEnergy h=energy h u := by dsimp [gap] at hn; linarith
      have huv := same u hu0 heq
      have hbad : ε≤|fieldTotal u-m| := hu.2
      rw [huv,sub_self,abs_zero] at hbad
      linarith
    refine ⟨gap/24,by positivity,?_⟩
    intro x hx t ht hmt
    by_contra hn
    have htbad : t∈bad := ⟨ht,le_of_not_gt hn⟩
    have hlow : energy h u≤energy h t := hmu htbad
    have hle := ground_le x s hs
    have hmag : |fieldTotal t-fieldTotal s|≤24 := by
      calc
        |fieldTotal t-fieldTotal s|≤|fieldTotal t|+|fieldTotal s| := by
          simpa [sub_eq_add_neg,abs_neg] using abs_add_le (fieldTotal t) (-fieldTotal s)
        _ ≤ 24 := by linarith [field_abs_le t ht,field_abs_le s hs]
    have hdiff : (x-h)*(fieldTotal t-fieldTotal s)<gap := by
      calc
        _ ≤ |(x-h)*(fieldTotal t-fieldTotal s)| := le_abs_self _
        _ = |x-h| * |fieldTotal t-fieldTotal s| := abs_mul _ _
        _ ≤ |x-h| * 24 := mul_le_mul_of_nonneg_left hmag (abs_nonneg _)
        _ < gap := by linarith
    simp_rw [energy_split] at hms hmt hle hlow
    dsimp [gap] at hdiff
    rw [energy_split] at hdiff
    nlinarith only [hms,hmt,hle,hlow,hdiff]
  · refine ⟨1,by norm_num,?_⟩
    intro x hx t ht hmt
    by_contra hn
    exact hne ⟨t,ht,le_of_not_gt hn⟩

theorem derivative_of_common_magnetization (h m : ℝ)
    (same : ∀ s∈unitStates, groundEnergy h=energy h s → fieldTotal s=m) :
    HasDerivAt groundEnergy (-m) h := by
  let f : ℝ → ℝ := fun x => groundEnergy x-groundEnergy h+(x-h)*m
  have ho : f =o[𝓝 h] (fun x : ℝ => x-h) := by
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hnear⟩ := nearby_minimizers h m ε hε same
    obtain ⟨s,hs,hms⟩ := ground_attained h
    have hm := same s hs hms
    filter_upwards [Metric.ball_mem_nhds h hδ] with x hx
    have hx' : |x-h|<δ := by simpa [Metric.mem_ball,Real.dist_eq] using hx
    obtain ⟨t,ht,hmt⟩ := ground_attained x
    have hclose := hnear x hx' t ht hmt
    have hupper := ground_le x s hs
    have hlower := ground_le h t ht
    simp_rw [energy_split] at hms hmt hupper hlower
    rw [hm] at hms hupper
    have hnon : f x≤0 := by dsimp [f]; nlinarith only [hms,hupper]
    have hlin : -f x≤ (x-h)*(fieldTotal t-m) := by
      dsimp [f]; nlinarith only [hmt,hlower]
    have hbound : (x-h)*(fieldTotal t-m)≤|x-h| * ε := by
      calc
        _ ≤ |(x-h)*(fieldTotal t-m)| := le_abs_self _
        _ = |x-h| * |fieldTotal t-m| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hclose.le (abs_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonpos hnon,Real.norm_eq_abs]
    nlinarith only [hlin,hbound]
  apply HasDerivAt.of_isLittleO
  apply ho.congr_left
  intro x
  unfold f
  simp only [smul_eq_mul]
  ring

theorem differentiable_iff_common_magnetization (h : ℝ) :
    DifferentiableAt ℝ groundEnergy h ↔
      ∃ m : ℝ, ∀ s∈unitStates, groundEnergy h=energy h s → fieldTotal s=m := by
  constructor
  · intro hd
    refine ⟨-deriv groundEnergy h,?_⟩
    intro s hs hm
    have he := deriv_of_minimizer h _ s hs hm hd.hasDerivAt
    linarith
  · rintro ⟨m,hm⟩
    exact (derivative_of_common_magnetization h m hm).differentiableAt

end IcoGraph


namespace OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1
open IcoGraph OMA.S_heisenberg_icosahedron_single_metamagnetic_transition
noncomputable section
open Classical

/-- This predicate involves only finite-spin polynomial equalities and
inequalities, with no differentiability or infinite-dimensional search. -/
private def IsGround (h : ℝ) (s : Spins) : Prop :=
    s ∈ unitStates ∧ ∀ t ∈ unitStates, energy h s ≤ energy h t

private theorem isGround_iff (h : ℝ) (s : Spins) :
    IsGround h s ↔ s ∈ unitStates ∧ groundEnergy h = energy h s := by
  constructor
  · rintro ⟨hs, hmin⟩
    obtain ⟨t, ht, heq⟩ := ground_attained h
    refine ⟨hs, le_antisymm (ground_le h s hs) ?_⟩
    rw [heq]
    exact hmin t ht
  · rintro ⟨hs, heq⟩
    refine ⟨hs, ?_⟩
    intro t ht
    rw [← heq]
    exact ground_le h t ht

private def coexist (h : ℝ) : Prop :=
    ∃ s t : Spins, IsGround h s ∧ IsGround h t ∧ fieldTotal s ≠ fieldTotal t

private theorem coexist_iff_not_differentiable (h : ℝ) :
    coexist h ↔ ¬ DifferentiableAt ℝ groundEnergy h := by
  constructor
  · rintro ⟨s, t, hs, ht, hne⟩
    obtain ⟨hsu, hse⟩ := (isGround_iff h s).mp hs
    obtain ⟨htu, hte⟩ := (isGround_iff h t).mp ht
    exact magnetization_jump_of_distinct_minimizers h s t hsu htu hse hte hne
  · intro hd
    by_contra hc
    obtain ⟨s, hs, hse⟩ := ground_attained h
    apply hd
    apply (derivative_of_common_magnetization h (fieldTotal s) ?_).differentiableAt
    intro t ht hte
    by_contra hne
    exact hc ⟨t, s, (isGround_iff h t).mpr ⟨ht,hte⟩,
      (isGround_iff h s).mpr ⟨hs,hse⟩, hne⟩

private theorem saturated_magnetization (h : ℝ) (hh : 5 + Real.sqrt 5 ≤ h)
    (s : Spins) (hs : IsGround h s) : fieldTotal s = 12 := by
  obtain ⟨hu, he⟩ := (isGround_iff h s).mp hs
  have hl := energy_lower h s hu
  rw [← he, saturated_ground h hh] at hl
  have hm := field_le s hu
  have hpos : 0 < (5 + Real.sqrt 5)/24 := by positivity
  have hn := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hm)
  have hsquare : (5 + Real.sqrt 5)/24 * (12-fieldTotal s)^2 ≤ 0 := by
    nlinarith only [hl,hn]
  have hz : (12-fieldTotal s)^2 ≤ 0 := nonpos_of_mul_nonpos_right hsquare hpos
  have hzero := (sq_nonpos_iff (12-fieldTotal s)).mp hz
  linarith

private theorem no_coexist_saturated (h : ℝ) (hh : 5 + Real.sqrt 5 ≤ h) :
    ¬ coexist h := by
  rintro ⟨s,t,hs,ht,hne⟩
  exact hne ((saturated_magnetization h hh s hs).trans
    (saturated_magnetization h hh t ht).symm)

/-- Establish a field in the specified bracket with two ground
configurations of different total magnetization. -/
def H1 : Prop :=
    ∃ hc : ℝ, 2.938 < hc ∧ hc < 2.939 ∧ coexist hc

/-- Exclude coexistence at two distinct positive sub-saturation fields.
Saturation and its endpoint require no additional hypothesis. -/
def H2 : Prop :=
    ∀ h k : ℝ, 0 < h → h < 5 + Real.sqrt 5 →
      0 < k → k < 5 + Real.sqrt 5 →
      coexist h → coexist k → h = k

theorem main : H1 → H2 →
    type_of% @OMA.S_heisenberg_icosahedron_single_metamagnetic_transition.main := by
  intro h1 h2
  obtain ⟨hc, hlo, hhi, hco⟩ := h1
  refine ⟨hc,hlo,hhi,?_⟩
  have hcp : 0 < hc := by linarith
  have hcs : hc < 5 + Real.sqrt 5 := by linarith [Real.sqrt_nonneg 5]
  intro h hp
  constructor
  · intro hd he
    subst h
    exact (coexist_iff_not_differentiable hc).mp hco hd
  · intro hn
    by_contra hd
    have hhco := (coexist_iff_not_differentiable h).mpr hd
    have hsub : h < 5 + Real.sqrt 5 := by
      by_contra hge
      exact no_coexist_saturated h (le_of_not_gt hge) hhco
    exact hn (h2 h hc hp hsub hcp hcs hhco hco)

end
end OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1

