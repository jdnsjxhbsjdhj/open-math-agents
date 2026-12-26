import OMAReductions.R_oeis_a139004_R1_H3_R2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/48fffdffb04dedb15904d8c3ba5c2b57c397f51f/proofs/oeis-a139004.R1.H1.lean
-- Phase magnification by dzako and collaborators, H1, based on desk note 2469902.
namespace Knuth
open Filter Topology Set Real OMA.S_oeis_a139004 OMA.R_oeis_a139004_R1_H3_R2
noncomputable section

abbrev T := AddCircle (1 : ℝ)

def L (x : ℝ) := logb 2 (logb 2 x)
def tower (t : ℝ) := (2 : ℝ)^((2:ℝ)^t)

def K : Set T := ⋂ n : ℕ, closure {p | ∃ b : ℕ, Reach b ∧ 2 ≤ b ∧
    (n : ℝ) ≤ L b ∧ (L b : T) = p}

theorem closedK : IsClosed K := isClosed_iInter fun _ => isClosed_closure

lemma tower_pos (t : ℝ) : 0 < tower t := by unfold tower; positivity

/-- A reachable point close to the tower: lift a nearby phase from the closure, then lower it
with the floor square roots of the reduction (`lower_shift`). -/
theorem near (t : ℝ) : ∃ b : ℕ, (t : T) ∈ K → Reach b ∧ |(b : ℝ) - tower t| ≤ 1 := by
  by_cases ht : (t : T) ∈ K
  swap; exact ⟨0, (absurd · ht)⟩
  obtain ⟨m,hm⟩ := exists_nat_gt t
  obtain ⟨_,⟨y,⟨h3,h4,h5⟩,rfl⟩,b,hb,h2,hbig,he⟩ := mem_closure_iff_nhds.mp (mem_iInter.mp ht m) _
    (QuotientAddGroup.isOpenMap_coe.image_mem_nhds (inter_mem (Iio_mem_nhds hm)
      ((show Continuous tower by unfold tower; fun_prop (disch := norm_num)).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (by linarith [Nat.ceil_lt_add_one (tower_pos t).le] : (⌈tower t⌉₊:ℝ) - 1 < tower t) (lt_add_one _)))))
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp he.symm)
  simp at hk
  lift k to ℕ using (by exact_mod_cast (show (0:ℝ) ≤ k by linarith [mem_Iio.1 h3]))
  push_cast at hk
  have : (⌈tower t⌉₊:ℝ) ≤ ⌊tower y⌋₊ + 1 := by
    exact_mod_cast Nat.floor_add_one (tower_pos y).le ▸
      Nat.le_floor (show (⌈tower t⌉₊:ℝ) ≤ tower y + 1 by linarith)
  refine ⟨⌊tower y⌋₊, fun _ => ⟨?_, abs_le.2 ⟨by linarith [Nat.le_ceil (tower t)],
    by linarith [Nat.floor_le (tower_pos y).le]⟩⟩⟩
  rw [tower, show y = L b - k by linarith, Real.rpow_sub two_pos, Real.rpow_natCast, L,
    Real.rpow_logb (by norm_num) (by norm_num) (Real.logb_pos (by norm_num) (by exact_mod_cast h2))]
  exact lower_shift hb h2 k

theorem mag {j : ℕ → ℕ} {t : ℕ → ℝ} {a : ℝ} {z : T}
    (hj : Tendsto j atTop atTop) (ht : Tendsto t atTop (𝓝 a))
    (hm : ∀ᶠ i in atTop, (t i : T) ∈ K)
    (hz : Tendsto (fun i => (((2:ℝ)^j i * (2:ℝ)^t i : ℝ) : T)) atTop (𝓝 z)) :
    (a : T) + z ∈ K := by
  choose b hb using fun i => near ((j i:ℝ)+t i)
  have h := hm.mono fun i h => hb i (by rw [AddCircle.coe_add,cast_nat,zero_add]; exact h)
  refine zoom (Y := fun i => (2:ℝ)^((j i:ℝ) + t i)) ((tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp
    ((tendsto_natCast_atTop_atTop.comp hj).atTop_add ht)) (h.mono fun _ => And.left)
    (h.mono fun _ => And.right) ?_
  apply ((cont_cast.continuousAt.tendsto.comp ht).add hz).congr
  intro i
  rw [Real.logb_rpow two_pos (by norm_num), Real.rpow_add two_pos, Real.rpow_natCast,
    AddCircle.coe_add, AddCircle.coe_add, cast_nat, zero_add, add_comm]
  rfl

/-- Any sequence in the circle whose finite subset sums avoid a nonempty arc
has all its cluster points in a single finite subgroup. -/
lemma finite_cluster (x : ℕ → T) (p : T)
    (hf : ∀ s : Finset ℕ, p + ∑ i ∈ s, x i ∈ K) (gap : K ≠ univ) :
    ∃ m : ℕ, 0 < m ∧ Tendsto (fun n => m • x n) atTop (𝓝 0) := by
  let A : Set T := {y | MapClusterPt y atTop x}
  have hs : ∀ w ∈ AddSubmonoid.closure A, ∀ s : Finset ℕ, p + ∑ i ∈ s, x i + w ∈ K := by
    intro w hw
    induction hw using AddSubmonoid.closure_induction_right with
    | zero =>
      intro s
      simpa using hf s
    | add_right a ha b hb ih =>
      intro s
      have h : ∀ᶠ n in atTop, p + ∑ i ∈ s, x i + (a + x n) ∈ K := by
        filter_upwards [eventually_gt_atTop (s.sup id)] with n hn
        have := ih (insert n s)
        rw [Finset.sum_insert fun h => hn.not_ge (Finset.le_sup (f:=id) h)] at this
        convert this using 1
        abel
      obtain ⟨φ,hφ,ht⟩ := MapClusterPt.tendsto_subseq hb
      exact closedK.mem_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.add ht))
        (hφ.tendsto_atTop.eventually h)
  have nd : ¬ Dense (AddSubmonoid.closure A : Set T) := fun hd => gap (eq_univ_of_forall fun y => by
    simpa using closure_minimal (fun z hz => by simpa using hs z hz ∅)
      (closedK.preimage (continuous_const_add p)) (hd (y-p)))
  rw [dense_addSubmonoidClosure_iff_addSubgroupClosure,AddCircle.dense_addSubgroup_iff_ne_zmultiples] at nd
  push Not at nd
  obtain ⟨a,ha,ha'⟩ := nd
  refine ⟨addOrderOf a,Nat.pos_of_ne_zero ha,?_⟩
  by_contra bad
  obtain ⟨U,hU,hbad⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.mp bad
  obtain ⟨V,hV,ho,hz⟩ := mem_nhds_iff.mp hU
  have hc : IsCompact {y : T | addOrderOf a • y ∉ V} :=
    (ho.isClosed_compl.preimage (continuous_const_smul (addOrderOf a))).isCompact
  obtain ⟨y,hy,hc'⟩ := hc.exists_mapClusterPt_of_frequently (f:=x)
    (hbad.mono fun _ h hv => h (hV hv))
  have hys : y ∈ AddSubgroup.closure A := AddSubgroup.subset_closure hc'
  obtain ⟨z,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (ha' ▸ hys)
  exact hy (by rwa [smul_comm,addOrderOf_nsmul_eq_zero,smul_zero])

/-- Derivative of the mantissa at the dyadic magnification scales. -/
theorem scale_limit (t d : ℝ) :
    Tendsto (fun n : ℕ => (2:ℝ)^n * (2:ℝ)^(t+((2:ℝ)^n)⁻¹*d) -
      (2:ℝ)^n * (2:ℝ)^t) atTop (𝓝 (log 2 * d * (2:ℝ)^t)) := by
  have h : HasDerivAt (fun x : ℝ => (2:ℝ)^(t+x*d)) (log 2*d*(2:ℝ)^t) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const d).const_add t).const_rpow
      (by norm_num : (0:ℝ)<2)
  simpa only [Function.comp_def, inv_inv, smul_eq_mul, zero_mul, zero_add, add_zero, mul_sub] using
    h.tendsto_slope_zero_right.comp (tendsto_inv_atTop_nhdsGT_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)))

/-- One translate works simultaneously for every displacement, with no
uniformity requirement on when each displacement becomes available. -/
theorem tangent_copy (t : ℝ) (j : ℕ → ℕ) (hj : Tendsto j atTop atTop) :
    ∃ p : T, ∀ d : ℝ, (∀ᶠ n in atTop, ((t+((2:ℝ)^j n)⁻¹*d:ℝ):T) ∈ K) →
      p + ((log 2 * d * (2:ℝ)^t : ℝ):T) ∈ K := by
  let z (n : ℕ) := (((2:ℝ)^j n * (2:ℝ)^t : ℝ) : T)
  obtain ⟨w,φ,hφ,hw⟩ := CompactSpace.tendsto_subseq z
  refine ⟨(t:T) + w, fun d hd => ?_⟩
  let u (n : ℕ) := t+((2:ℝ)^j n)⁻¹*d
  have hu : Tendsto u atTop (𝓝 t) := by
    have h := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp hj).inv_tendsto_atTop
    simpa only [u,Pi.inv_apply,zero_mul,add_zero,Function.comp_def] using (h.mul_const d).const_add t
  have hc := (cont_cast.continuousAt.tendsto.comp
    ((scale_limit t d).comp (hj.comp hφ.tendsto_atTop)))
  have hlim : Tendsto (fun n => (((2:ℝ)^j (φ n)*(2:ℝ)^u (φ n) : ℝ) : T))
      atTop (𝓝 (w + ((log 2*d*(2:ℝ)^t : ℝ):T))) := by
    apply (hw.add hc).congr
    intro n
    simp only [Function.comp_apply, z, u, AddCircle.coe_sub, add_sub_cancel]
  rw [add_assoc]
  exact mag (hj.comp hφ.tendsto_atTop) (hu.comp hφ.tendsto_atTop) (hφ.tendsto_atTop.eventually hd) hlim

private theorem exactNorm96 (z : T) (n : ℕ) (h : (n : ℝ) * ‖z‖ ≤ 1/2) :
    ‖n • z‖ = (n : ℝ) * ‖z‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  let y := x - (round x : ℝ)
  have he : (↑y : T) = ↑x := by
    have hi : (↑(↑(round x) : ℝ) : T) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨round x, by simp⟩
    rw [show y = x - (round x : ℝ) from rfl, AddCircle.coe_sub, hi, sub_zero]
  have hy : ‖(↑x : T)‖ = |y| := by simp [AddCircle.norm_eq, y]
  change ‖n • (↑x : T)‖ = (n : ℝ) * ‖(↑x : T)‖
  change (n : ℝ) * ‖(↑x : T)‖ ≤ 1 / 2 at h
  rw [hy] at h
  rw [hy, ← he, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  have h1 : |(n : ℝ) * y| = n * |y| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))]
  rw [← h1]
  exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa only [abs_one,h1] using h)

theorem geometric (p : T) (q : ℕ) (hq : 2 ≤ q) (a : ℝ) (ha : Irrational a)
    (hf : ∀ s : Finset ℕ, p + ∑ i ∈ s, (q^i : ℕ) • (a:T) ∈ K) : K = univ := by
  by_contra gap
  obtain ⟨m,hm,ht⟩ := finite_cluster (fun i => (q^i : ℕ) • (a:T)) p hf gap
  let u (i : ℕ) := m • ((q^i:ℕ) • (a:T))
  have ne (i : ℕ) (h : u i = 0) : False := by
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
      (show ((↑((m*q^i) • a) : T)) = 0 by rwa [AddCircle.coe_nsmul,mul_smul])
    rw [nsmul_eq_mul,zsmul_eq_mul,mul_one] at hk
    exact (ha.natCast_mul (Nat.mul_pos hm (pow_pos (by omega) _)).ne').ne_int k hk.symm
  have hlim : Tendsto (fun i => ‖u i‖) atTop (𝓝 0) := by simpa using ht.norm
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((mul_zero (q:ℝ) ▸ hlim.const_mul (q:ℝ)).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  have lo (i : ℕ) (hi : N ≤ i) : ‖u N‖ ≤ ‖u i‖ := Nat.le_induction le_rfl (fun j hj ih => ih.trans (by
    rw [show u (j+1) = q • u j by unfold u; rw [pow_succ',mul_smul,smul_comm m q],
      exactNorm96 _ _ (hN j hj)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_cast; omega))) i hi
  exact (norm_pos_iff.mpr (ne N)).not_ge
    (ge_of_tendsto hlim ((eventually_ge_atTop N).mono lo))

theorem cube_rule {t d : ℝ} {q : ℕ} (hq : 2 ≤ q)
    (j : ℕ → ℕ) (hj : Tendsto j atTop atTop)
    (irr : Irrational (log 2 * d * (2:ℝ)^t))
    (pattern : ∀ s : Finset ℕ, ∀ᶠ n in atTop,
      ((t+((2:ℝ)^j n)⁻¹*(d * ∑ i ∈ s, (q:ℝ)^i) : ℝ):T) ∈ K) :
    K = univ := by
  obtain ⟨p,hp⟩ := tangent_copy t j hj
  refine geometric p q hq _ irr fun s => ?_
  rw [Finset.sum_nsmul_assoc, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  convert hp _ (pattern s) using 3
  push_cast
  ring

private theorem irrationalPow96 {n : ℕ} (hn : 2 ≤ n) :
    Irrational ((2:ℝ) ^ ((1:ℝ) / n)) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  apply irrational_nrt_of_notint_nrt n 2 _ _ (by omega)
  · rw [← Real.rpow_mul_natCast zero_le_two, div_mul_cancel₀ _ (by linarith), Real.rpow_one]
    norm_cast
  · rintro ⟨z,hz⟩
    have hl := Real.one_lt_rpow one_lt_two (by positivity : 0 < (1:ℝ)/n)
    have hu := Real.rpow_lt_rpow_of_exponent_lt one_lt_two ((div_lt_one (by linarith)).mpr hn')
    rw [hz] at hl hu
    rw [Real.rpow_one] at hu
    have : (1:ℤ) < z ∧ z < 2 := ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
    omega

/-- Every finite subset of the binary digits at positions m,2m,... can be toggled. -/
theorem free_digits (t : ℝ) (m : ℕ) (hm : 0 < m)
    (h : ∀ n : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, i < n) →
      ((t + ((2:ℝ)^(m*n))⁻¹ * ∑ i ∈ s, ((2^m:ℕ):ℝ)^i : ℝ):T) ∈ K) :
    K = univ := by
  let q : ℕ := 2^m
  have hq : 2 ≤ q := Nat.le_self_pow hm.ne' 2
  have red (a : ℝ) (hi : Irrational (log 2 * 1 * (2:ℝ)^a))
      (hc : ∀ n : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, i < n) →
        ((a+((2:ℝ)^(m*(n+1)))⁻¹*∑ i ∈ s, (q:ℝ)^i:ℝ):T) ∈ K) : K = univ := by
    apply cube_rule hq (fun n => m*(n+1))
      (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ hm) (tendsto_add_atTop_nat 1)) hi
    intro s
    filter_upwards [eventually_gt_atTop (s.sup id)] with n hn
    rw [one_mul]
    exact hc n s fun i hi => lt_of_le_of_lt (Finset.le_sup (f:=id) hi) hn
  by_cases ir : Irrational (log 2 * 1 * (2:ℝ)^t)
  · exact red t ir fun n s hs => h (n+1) s fun i hi => Nat.lt_succ_of_lt (hs i hi)
  obtain ⟨r,hr⟩ := not_not.mp ir
  have ir' : Irrational (log 2 * 1 * (2:ℝ)^(t + 1/(q:ℝ))) := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2),← mul_assoc,← hr]
    exact (irrationalPow96 hq).ratCast_mul (Rat.cast_ne_zero.mp (show (r:ℝ) ≠ 0 by rw [hr]; positivity))
  apply red _ ir'
  intro n s hs
  have hh := h (n+1) (insert n s)
    ((Finset.forall_mem_insert _ _ _).2 ⟨n.lt_succ_self, fun i hi => Nat.lt_succ_of_lt (hs i hi)⟩)
  rw [Finset.sum_insert fun hns => (hs n hns).false] at hh
  convert hh using 2
  unfold q
  simp only [pow_mul, Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  field_simp
  ring

end
end Knuth

theorem OMA.solution : OMA.R_oeis_a139004_R1_H3_R2.H2 := by
  exact Knuth.free_digits
