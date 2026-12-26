import OMAStatements.S_mo_100972

/-!
Source: https://mathoverflow.net/questions/100972
Credit: @Cameron-Lyons (Codex)

The ordered Čech matrices and exterior spaces occur explicitly in
the statement. We prove the cutoff first for every finite-dimensional
weight sum governed by integral threshold tests, then specialize to
presentations and the subspace complex of a smooth fan.
-/

namespace OMA.S_mo_100972
noncomputable section
open scoped Classical
open Module
open scoped BigOperators DirectSum

variable {n : ℕ} {I : Type}
variable {k U V W : Type} [Field k] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module k U] [Module k V] [Module k W]

theorem same_bin (D L x y : ℤ) (hl : 0 < L)
    (h : x % D / L = y % D / L) :
    |x - y - D*(x/D - y/D)| < L := by
  have h₁ := Int.ediv_mul_le (x%D) hl.ne'
  have h₃ := Int.lt_ediv_add_one_mul_self (x%D) hl
  rw [h] at h₁ h₃
  rw [abs_lt]
  constructor <;> linarith [Int.emod_def x D, Int.emod_def y D, Int.ediv_mul_le (y%D) hl.ne',
    Int.lt_ediv_add_one_mul_self (y%D) hl]

theorem simultaneous (w : Weight n) (M : ℕ) (hm : 0 < M) (L : ℤ) (hl : 0 < L) :
    ∃ (k : ℤ) (v : Weight n), 0 < k ∧ k ≤ (M:ℤ)^n ∧
      ∀ j, |k*w j - (M*L)*v j| < L := by
  let D : ℤ := M*L
  have hd : 0 < D := by unfold D; positivity
  let box : ℤ → Fin M := fun z => ⟨(z%D/L).toNat,by
    have h := Int.ediv_lt_of_lt_mul hl (show z%D < M*L from Int.emod_lt_of_pos _ hd)
    omega⟩
  let f : Fin (M^n+1) → Fin n → Fin M := fun i j => box ((i.val:ℤ) * w j)
  obtain ⟨x,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨i,j,hij,he⟩ : ∃ i j, i < j ∧ f i = f j :=
    (lt_or_gt_of_ne ne).elim (⟨_,_,·,e⟩) (⟨_,_,·,e.symm⟩)
  refine ⟨j.val - i.val,fun t => (j.val*w t)/D - (i.val*w t)/D,
    by omega,by have := Int.natCast_pow M n; omega,fun t => ?_⟩
  rw [sub_mul]
  apply same_bin D L _ _ hl
  simpa only [f,box,Int.toNat_of_nonneg (Int.ediv_nonneg (Int.emod_nonneg _ hd.ne') hl.le)] using
    congrArg (fun a : ℕ => (a:ℤ)) (congrArg Fin.val (congrFun he.symm t))

theorem dot_error (w v a : Weight n) (k D L : ℤ)
    (he : ∀ j, |k*w j - D*v j| < L) :
    |k*pairing a w - D*pairing a v| ≤ (∑ j, |a j|) * L := by
  unfold pairing
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [show k*(a j*w j)-D*(a j*v j) = a j*(k*w j - D*v j) by ring, abs_mul]
  gcongr
  exact (he j).le

theorem preserves (x v b k D t : ℤ) (hk : 0 < k) (hd : 0 < D) (ht : 0 ≤ t)
    (hb : 2*k*|b| < D) (he : 2*|k*x - D*v| < D) :
    b ≤ x + t*v ↔ b ≤ x := by
  have := neg_le_abs (k*x-D*v)
  have := le_abs_self (k*x-D*v)
  obtain ⟨h1,h2⟩ := abs_lt.1 (show |2*k*b| < D by rwa [abs_mul,abs_of_pos (by omega : 0 < 2*k)])
  by_cases h : b ≤ x
  · have : 0 ≤ v := by
      by_contra! hv
      linarith [mul_le_mul_of_nonneg_left (show v ≤ -1 by omega) hd.le,
        mul_le_mul_of_nonneg_left h hk.le]
    have := mul_nonneg ht this
    constructor <;> intro <;> linarith
  · have : v ≤ 0 := by
      by_contra! hv
      linarith [mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) hd.le,
        mul_le_mul_of_nonneg_left (show x ≤ b by omega) hk.le]
    have := mul_nonpos_of_nonneg_of_nonpos ht this
    constructor <;> intro <;> linarith

theorem large_direction (a : I → Weight n) (b : I → ℤ) (M B : ℕ) (hm : 0 < M)
    (ha : ∀ i, 2*(∑ j, |a i j|) < M) (hb : ∀ i, |b i| ≤ B)
    (w : Weight n) (hw : w ∉ window n M B) :
    ∃ γ : ℕ → Weight n, Function.Injective γ ∧ ∀ t, pattern a b (γ t) = pattern a b w := by
  let L := width n M B
  have hl : 0 < L := by unfold L width; positivity
  obtain ⟨j,hj⟩ : ∃ j, L ≤ |w j| := by
    by_contra! h
    exact hw (Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 (by have := abs_lt.1 (h j); omega))
  obtain ⟨k,v,hk,hkp,he⟩ := simultaneous w M hm L hl
  have h := pow_le_pow_right₀ (show (1:ℤ) ≤ M by omega) (show n ≤ n-1+1 by omega)
  rw [pow_succ] at h
  have hv : v j ≠ 0 := fun hv => by
    have e := he j
    rw [hv,mul_zero,sub_zero,abs_mul,abs_of_pos hk] at e
    linarith [mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (abs_nonneg (w j))]
  refine ⟨fun t j => w j+(t:ℤ)*v j,fun p q e =>
    Int.ofNat_inj.mp (mul_right_cancel₀ hv (add_left_cancel (congrFun e j))),fun t => ?_⟩
  ext i
  have hp : pairing (a i) (fun j => w j+(t:ℤ)*v j) =
      pairing (a i) w + (t:ℤ)*pairing (a i) v := by
    simp only [pairing,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm (t:ℤ)]
  unfold pattern
  rw [hp]
  exact preserves _ _ _ k (M*L) _ hk (by positivity) (by positivity)
    (by unfold L width; linarith [mul_le_mul (by linarith : 2*k ≤ 2*M^n) (hb i) (abs_nonneg _)
          (by positivity), mul_le_mul_of_nonneg_right h (show (0:ℤ) ≤ B by omega)])
    (by linarith [dot_error w v (a i) k _ L he, mul_lt_mul_of_pos_right (ha i) hl])

section Components
variable (K : Type) [Field K] (E : Weight n → Type)
    [∀ w, AddCommGroup (E w)] [∀ w, Module K (E w)]

theorem project_onto (s : Finset (Weight n)) : Function.Surjective (project K E s) :=
  fun u => ⟨DirectSum.mk E s u,funext fun w => DirectSum.mk_apply_of_mem w.property⟩

variable [∀ w, Module.Finite K (E w)] [Module.Finite K (⨁ w, E w)]

theorem finite_bound (s : Finset (Weight n)) :
    ∑ w ∈ s, finrank K (E w) ≤ finrank K (⨁ w, E w) := by
  have h := LinearMap.finrank_le_finrank_of_surjective (project_onto K E s)
  rw [Module.finrank_pi_fintype] at h
  rw [← Finset.sum_attach]
  exact h

theorem cutoff (a : I → Weight n) (b : I → ℤ) (M B : ℕ) (hm : 0 < M)
    (ha : ∀ i, 2*(∑ j, |a i j|) < M) (hb : ∀ i, |b i| ≤ B)
    (f : (I → Prop) → ℕ) (hf : ∀ w, finrank K (E w) = f (pattern a b w)) :
    Function.Bijective (project K E (window n M B)) ∧
    finrank K (⨁ w, E w) = ∑ w ∈ window n M B, f (pattern a b w) := by
  have h : Function.Bijective (project K E (window n M B)) := by
    refine ⟨fun x y he => DirectSum.ext fun w => ?_,project_onto K E _⟩
    by_cases hw : w ∈ window n M B
    · exact congrFun he ⟨w,hw⟩
    obtain ⟨γ,hγ,hpat⟩ := large_direction a b M B hm ha hb w hw
    have hs := finite_bound K E ((Finset.range (finrank K (⨁ w, E w)+1)).image γ)
    simp only [Finset.sum_image hγ.injOn,hf,hpat,Finset.sum_const,Finset.card_range,
      smul_eq_mul] at hs
    exact ((Module.finrank_zero_iff (R:=K)).1 <| (hf w).trans <| Nat.eq_zero_of_not_pos
      fun h => Nat.not_succ_le_self _ ((Nat.le_mul_of_pos_right _ h).trans hs)).elim _ _
  refine ⟨h,?_⟩
  rw [(LinearEquiv.ofBijective _ h).finrank_eq,Module.finrank_pi_fintype,
    ← Finset.sum_attach (window n M B) (fun w => f (pattern a b w))]
  exact Finset.sum_congr rfl fun w _ => hf w
end Components

theorem dimension_image [FiniteDimensional k V] (S : Submodule k V) (g : V →ₗ[k] W) :
    finrank k (S.map g) + finrank k ↥(S ⊓ g.ker) = finrank k S := by
  have h := (g.comp S.subtype).finrank_range_add_finrank_ker
  rwa [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    (Submodule.equivMapOfInjective S.subtype S.subtype_injective
      (g.ker.comap S.subtype)).finrank_eq,Submodule.map_comap_subtype] at h

theorem dimension_step [FiniteDimensional k V] [FiniteDimensional k W]
    (P : Step k U V W) (h : boundaries P ≤ cycles P) :
    finrank k (Coh P) = byRanks P := by
  have e := dimension_image P.mid (P.afterRel.mkQ.comp P.leave)
  have f := dimension_image (P.mid.map P.leave) P.afterRel.mkQ
  rw [Submodule.map_comp,LinearMap.ker_comp] at e
  rw [Submodule.ker_mkQ] at e f
  have g := Submodule.finrank_sup_add_finrank_inf_eq (P.mid.map P.leave) P.afterRel
  have q := ((boundaries P).comap (cycles P).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe h).finrank_eq] at q
  unfold byRanks Coh cycles boundaries at *
  omega

theorem finite_calculation [FiniteDimensional k V] [FiniteDimensional k W]
    (a : I → Weight n) (b : I → ℤ) (M B : ℕ) (hm : 0 < M)
    (ha : ∀ i, 2*(∑ j, |a i j|) < M) (hb : ∀ i, |b i| ≤ B)
    (P : (I → Prop) → Step k U V W)
    (hp : ∀ w, boundaries (P (pattern a b w)) ≤ cycles (P (pattern a b w)))
    [FiniteDimensional k (TotalCoh a b P)] :
    Function.Bijective (project k (fun w => Coh (P (pattern a b w))) (window n M B)) ∧
    finrank k (TotalCoh a b P) = ∑ w ∈ window n M B, byRanks (P (pattern a b w)) := by
  exact cutoff k _ a b M B hm ha hb (byRanks ∘ P) fun w => dimension_step _ (hp w)

theorem crossed_sign (k : Type) [Field k] {r : ℕ} (i : Fin (r+2)) (j : Fin (r+1)) :
    (-1:k)^(i.val+j.val) + (-1:k)^((i.succAbove j).val+(j.predAbove i).val) = 0 := by
  rcases le_or_gt i j.castSucc with h|h
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h,
      Fin.val_succ, Fin.coe_castPred]
    ring
  · rw [Fin.succAbove_of_castSucc_lt _ _ h,Fin.predAbove_of_castSucc_lt _ _ h,
      Fin.val_castSucc,Fin.val_pred,show i.val+j.val = j.val+(i.val-1)+1 by omega]
    ring

theorem cech_square (k J V : Type) [Field k] [AddCommGroup V] [Module k V]
    (r : ℕ) (x : Strings J V r) :
    coboundary k J V (r+1) (coboundary k J V r x) = 0 := by
  funext c
  change (∑ i : Fin (r+2), (-1:k)^i.val • (∑ j : Fin (r+1), (-1:k)^j.val •
    x ((c ∘ i.succAbove) ∘ j.succAbove))) = 0
  let term := fun z : Fin (r+2) × Fin (r+1) =>
    (-1:k)^(z.1.val+z.2.val) • x ((c ∘ z.1.succAbove) ∘ z.2.succAbove)
  suffices e : ∑ z, term z = 0 by
    rw [Fintype.sum_prod_type] at e
    simpa only [term,Finset.smul_sum,smul_smul,pow_add] using e
  apply Finset.sum_involution (fun z _ => (z.1.succAbove z.2,z.2.predAbove z.1))
  · rintro ⟨i,j⟩ _
    have e : (c ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove =
        (c ∘ i.succAbove) ∘ j.succAbove :=
      funext fun t => congrArg c (Fin.succAbove_succAbove_succAbove_predAbove i j t)
    simp only [term,e,← add_smul,crossed_sign,zero_smul]
  · rintro ⟨i,j⟩ _ _ e
    exact Fin.succAbove_ne i j (congrArg Prod.fst e)
  · rintro ⟨i,j⟩ _
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
      (Fin.predAbove_predAbove_succAbove i j)
  · simp

theorem cech_complex {J : Type} (σ : J → Set I) (L : I → Submodule k V) (q : ℕ) :
    boundaries (cechStep σ L q) ≤ cycles (cechStep σ L q) := by
  simp only [boundaries,cycles,cechStep,bot_sup_eq]
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨⟨fun h => by omega,?_⟩,?_⟩
  · intro c i h
    change (∑ j : Fin (q+1), (-1:k)^j.val • x (c ∘ j.succAbove)) ∈ L i
    exact (L i).sum_mem fun j _ => (L i).smul_mem _ (hx.2 _ i fun t => h (j.succAbove t))
  · exact cech_square k J V q x

section SurfaceCase
variable {R : Type} [CommRing R] [IsDomain R]

theorem separate_factors (x y a b c : R) (hx : Prime x) (hy : Prime y)
    (hxy : ¬ x ∣ y) (hyx : ¬ y ∣ x) (h : y^2*a+x^2*c = x*y*b) :
    ∃ f g : R, a = x*f ∧ c = y*g ∧ b = y*f+x*g := by
  have hu : x ∣ y^2*a := ⟨y*b-x*c,by linear_combination h⟩
  have hv : y ∣ x^2*c := ⟨x*b-y*a,by linear_combination h⟩
  obtain ⟨f,rfl⟩ := (hx.dvd_or_dvd hu).resolve_left (fun z => hxy (hx.dvd_of_dvd_pow z))
  obtain ⟨g,rfl⟩ := (hy.dvd_or_dvd hv).resolve_left (fun z => hyx (hy.dvd_of_dvd_pow z))
  refine ⟨f,g,rfl,rfl,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hx.ne_zero hy.ne_zero)
  linear_combination -h
end SurfaceCase

end
end OMA.S_mo_100972

open OMA.S_mo_100972 in
theorem OMA.solution : type_of% @OMA.S_mo_100972.main := by
  refine ⟨?_,?_,?_,@cech_square,@large_direction,@finite_calculation,?_⟩
  · intro K _ n I J _ σ a p q M hm ha _
    exact finite_calculation (rayRow a) rayLevel M 1 hm (fun i => ha i.1)
      (by rintro ⟨i,_|_⟩ <;> norm_num [rayLevel]) (polyStep K σ a p q)
      fun _ => cech_complex ..
  · intro K _ n I a p w i
    have h' : -1 ≤ pairing (a i) w ↔ pairing (a i) w = -1 ∨ 0 ≤ pairing (a i) w := by omega
    by_cases h : 0 ≤ pairing (a i) w <;> simp [raySpace,pattern,rayLevel,rayRow,h,h']
  · rintro K _ n p a ⟨j,hj⟩ x
    set v := fun i => (a i : K)
    let f : Module.Dual K (Fin n → K) := (a j:K)⁻¹ • LinearMap.proj j
    have hf : f v = 1 := inv_mul_cancel₀ hj
    change ExteriorAlgebra.ι K v * x.val = 0 ↔ _
    constructor
    · intro h
      have e := CliffordAlgebra.contractLeft_ι_mul f v x.val
      rw [h,map_zero,hf,one_smul] at e
      exact ⟨_,sub_eq_zero.mp e.symm⟩
    · rintro ⟨y,hy⟩
      rw [hy,← mul_assoc, ExteriorAlgebra.ι_sq_zero,zero_mul]
  · intro R _ _ x y hx hy hxy hyx a b c
    unfold tangentEq
    refine ⟨⟨fun h => separate_factors x y a (2*b) c hx hy hxy hyx (by linear_combination h),?_⟩,
      fun h => ?_,?_⟩
    · rintro ⟨f,g,rfl,rfl,h⟩
      linear_combination -x*y*h
    · obtain ⟨f,g,e,r,t⟩ := separate_factors x y c (-b) a hx hy hxy hyx (by linear_combination h)
      exact ⟨g,-f,r,by linear_combination -t,by linear_combination e⟩
    · rintro ⟨u,v,rfl,rfl,rfl⟩
      ring
