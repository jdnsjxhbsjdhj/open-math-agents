import OMAStatements.S_oeis_a128318
import Mathlib
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a096537.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a128318.R2.lean (via LTS Wiki)
namespace S1
open Finset Filter Real PowerSeries
noncomputable def b:ℕ->ℕ->ℝ
 | 0,_ => 1
 | m+1,y =>
  (y:ℝ)*∑ j ∈ (range (m+1)).attach,b j.1 (y+1)*b (m - j.1) (y+1)
termination_by m _ => m
decreasing_by
 all_goals
  have:=Finset.mem_range.mp j.2
  omega
lemma b_zero (y:ℕ):b 0 y=1:=by rw [b]
lemma b_succ (m y:ℕ) :
  b (m+1) y=(y:ℝ)*∑ j ∈ range (m+1),b j (y+1)*b (m - j) (y+1):=by
 rw [b,Finset.sum_attach (range (m+1)) (fun j => b j (y+1)*b (m - j) (y+1))]
lemma b_nonneg (m:ℕ):∀ y:ℕ,0<=b m y:=by
 induction m using Nat.strong_induction_on with
 | h m ih =>
  intro y
  match m with
  | 0 => rw [b_zero];norm_num
  | m+1 =>
   rw [b_succ]
   apply mul_nonneg (Nat.cast_nonneg y)
   apply Finset.sum_nonneg
   intro j hj
   have hj':=Finset.mem_range.mp hj
   exact mul_nonneg (ih j (by omega) (y+1)) (ih (m - j) (by omega) (y+1))
private lemma coeff_zero_trunc (m k:ℕ) :
  PowerSeries.coeff 0 (OMA.S_oeis_a128318.trunc m k)=1:=by
 cases m <;> simp [OMA.S_oeis_a128318.trunc,coeff_zero_eq_constantCoeff_apply]
private lemma coeff_succ_trunc (m k r:ℕ) :
  PowerSeries.coeff (r+1) (OMA.S_oeis_a128318.trunc (m+1) k) =
   (k+1)*∑ j ∈ range (r+1),
    PowerSeries.coeff j (OMA.S_oeis_a128318.trunc m (k+1)) *
     PowerSeries.coeff (r - j) (OMA.S_oeis_a128318.trunc m (k+1)):=by
 rw [OMA.S_oeis_a128318.trunc,map_add,coeff_one,if_neg (Nat.succ_ne_zero r),
  zero_add,mul_assoc,coeff_C_mul,coeff_succ_X_mul,pow_two,coeff_mul,
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
private lemma coeff_trunc_eq_b (r:ℕ) :
  ∀ m k:ℕ,r < m →
   ((PowerSeries.coeff r (OMA.S_oeis_a128318.trunc m k):ℕ):ℝ)=b r (k+1):=by
 induction r using Nat.strong_induction_on with
 | h r ih =>
  intro m k hrm
  match r with
  | 0 =>
   rw [coeff_zero_trunc,b_zero]
   simp
  | r+1 =>
   obtain ⟨m',rfl⟩:∃ m',m=m'+1:=⟨m - 1,by omega⟩
   rw [coeff_succ_trunc,b_succ]
   push_cast
   congr 1
   apply Finset.sum_congr rfl
   intro j hj
   have hj':=Finset.mem_range.mp hj
   rw [ih j (by omega) m' (k+1) (by omega),ih (r - j) (by omega) m' (k+1) (by omega)]
lemma a_eq_b (n:ℕ):(OMA.S_oeis_a128318.a n:ℝ)=b n 1:=by
 unfold OMA.S_oeis_a128318.a
 exact coeff_trunc_eq_b n (n+1) 0 (by omega)
lemma b_split (m y:ℕ) (hm:2<=m) :
  b m y=2*(y:ℝ)*∑ s ∈ Icc 1 (m/2),b (s - 1) (y+1)*b (m - s) (y+1) +
   if Odd m then (y:ℝ)*(b ((m - 1)/2) (y+1))^2 else 0:=by
 obtain ⟨r,rfl⟩:∃ r,m=r+1:=⟨m - 1,by omega⟩
 rw [b_succ]
 have hsum_low:∑ s ∈ Icc 1 ((r+1)/2),b (s - 1) (y+1)*b (r+1 - s) (y+1) =
   ∑ j ∈ range ((r+1)/2),b j (y+1)*b (r - j) (y+1):=by
  refine Finset.sum_nbij (fun s => s - 1) ?_ ?_ ?_ ?_
  ·
   intro s hs;rw [mem_Icc] at hs;rw [mem_range];omega
  ·
   intro s₁ hs₁ s₂ hs₂ h;simp only [Finset.mem_coe,mem_Icc] at hs₁ hs₂;dsimp only at h;omega
  ·
   intro j hj;simp only [Finset.mem_coe,mem_range] at hj
   exact ⟨j+1,Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega,by omega⟩),by dsimp only;omega⟩
  ·
   intro s hs;rw [mem_Icc] at hs;congr 2;omega
 rw [hsum_low]
 set k:=(r+1)/2
 rcases Nat.even_or_odd (r+1) with hev | hodd
 ·
  rw [if_neg (Nat.not_odd_iff_even.mpr hev),add_zero]
  have hr:r+1=2*k:=by obtain ⟨t,ht⟩:=hev;omega
  have hsplit:∑ j ∈ range (r+1),b j (y+1)*b (r - j) (y+1) =
    ∑ j ∈ range k,b j (y+1)*b (r - j) (y+1) +
    ∑ j ∈ range k,b (k+j) (y+1)*b (r - (k+j)) (y+1):=by
   rw [hr,show 2*k=k+k by omega,Finset.sum_range_add]
  have hsym:∑ j ∈ range k,b (k+j) (y+1)*b (r - (k+j)) (y+1) =
    ∑ j ∈ range k,b j (y+1)*b (r - j) (y+1):=by
   refine Finset.sum_nbij (fun j => r - (k+j)) ?_ ?_ ?_ ?_
   ·
    intro j hj;rw [mem_range] at hj ⊢;omega
   ·
    intro j₁ hj₁ j₂ hj₂ h;simp only [Finset.mem_coe,mem_range] at hj₁ hj₂;dsimp only at h;omega
   ·
    intro j hj;simp only [Finset.mem_coe,mem_range] at hj
    exact ⟨r - k - j,Finset.mem_coe.mpr (mem_range.mpr (by omega)),by dsimp only;omega⟩
   ·
    intro j hj;rw [mem_range] at hj
    rw [show r - (r - (k+j))=k+j by omega,mul_comm]
  rw [hsplit,hsym];ring
 ·
  rw [if_pos hodd]
  have hr:r+1=2*k+1:=by obtain ⟨t,ht⟩:=hodd;omega
  have hmid:r/2=k:=by omega
  rw [show r+1 - 1=r by omega,hmid]
  have hsplit:∑ j ∈ range (r+1),b j (y+1)*b (r - j) (y+1) =
    ∑ j ∈ range k,b j (y+1)*b (r - j) (y+1) +
    b k (y+1)*b (r - k) (y+1) +
    ∑ j ∈ range k,b (k+1+j) (y+1)*b (r - (k+1+j)) (y+1):=by
   rw [hr,show 2*k+1=(k+1)+k by omega,Finset.sum_range_add,Finset.sum_range_succ]
  have hsym:∑ j ∈ range k,b (k+1+j) (y+1)*b (r - (k+1+j)) (y+1) =
    ∑ j ∈ range k,b j (y+1)*b (r - j) (y+1):=by
   refine Finset.sum_nbij (fun j => r - (k+1+j)) ?_ ?_ ?_ ?_
   ·
    intro j hj;rw [mem_range] at hj ⊢;omega
   ·
    intro j₁ hj₁ j₂ hj₂ h;simp only [Finset.mem_coe,mem_range] at hj₁ hj₂;dsimp only at h;omega
   ·
    intro j hj;simp only [Finset.mem_coe,mem_range] at hj
    exact ⟨r - (k+1) - j,Finset.mem_coe.mpr (mem_range.mpr (by omega)),by dsimp only;omega⟩
   ·
    intro j hj;rw [mem_range] at hj
    rw [show r - (r - (k+1+j))=k+1+j by omega,mul_comm]
  rw [hsplit,hsym,show r - k=k by omega]
  ring
noncomputable def bPoly:ℕ->Polynomial ℝ
 | 0 => 1
 | m+1 => Polynomial.X*∑ j ∈ (range (m+1)).attach,
   (bPoly j.1).comp (Polynomial.X+1)*(bPoly (m - j.1)).comp (Polynomial.X+1)
termination_by m => m
decreasing_by
 all_goals
  have:=Finset.mem_range.mp j.2
  omega
lemma bPoly_zero:bPoly 0=1:=by rw [bPoly]
lemma bPoly_succ (m:ℕ) :
  bPoly (m+1)=Polynomial.X*∑ j ∈ range (m+1),
   (bPoly j).comp (Polynomial.X+1)*(bPoly (m - j)).comp (Polynomial.X+1):=by
 rw [bPoly,Finset.sum_attach (range (m+1))
  (fun j => (bPoly j).comp (Polynomial.X+1)*(bPoly (m - j)).comp (Polynomial.X+1))]
lemma bPoly_eval (m:ℕ):∀ y:ℕ,(bPoly m).eval (y:ℝ)=b m y:=by
 induction m using Nat.strong_induction_on with
 | h m ih =>
  intro y
  match m with
  | 0 => rw [bPoly_zero,b_zero];simp
  | m+1 =>
   rw [bPoly_succ,b_succ]
   simp only [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_finsetSum,
    Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_one]
   congr 1
   apply Finset.sum_congr rfl
   intro j hj
   have hj':=Finset.mem_range.mp hj
   have hcast:(y:ℝ)+1=((y+1:ℕ):ℝ):=by push_cast;rfl
   rw [hcast,ih j (by omega) (y+1),ih (m - j) (by omega) (y+1)]
lemma bPoly_natDegree_le (m:ℕ):(bPoly m).natDegree<=m:=by
 induction m using Nat.strong_induction_on with
 | h m ih =>
  match m with
  | 0 => rw [bPoly_zero];simp
  | m+1 =>
   rw [bPoly_succ]
   refine le_trans Polynomial.natDegree_mul_le ?_
   rw [Polynomial.natDegree_X]
   have hsum:(∑ j ∈ range (m+1),
     (bPoly j).comp (Polynomial.X+1)*(bPoly (m - j)).comp (Polynomial.X+1)).natDegree<=m:=by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have hj':=Finset.mem_range.mp hj
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hx1:(Polynomial.X+1:Polynomial ℝ).natDegree=1:=by
     rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
    have hd1:((bPoly j).comp (Polynomial.X+1)).natDegree<=j:=by
     refine le_trans Polynomial.natDegree_comp_le ?_
     rw [hx1,mul_one];exact ih j (by omega)
    have hd2:((bPoly (m - j)).comp (Polynomial.X+1)).natDegree<=m - j:=by
     refine le_trans Polynomial.natDegree_comp_le ?_
     rw [hx1,mul_one];exact ih (m - j) (by omega)
    omega
   omega
lemma bPoly_coeff_nonneg (m:ℕ):∀ n:ℕ,0<=(bPoly m).coeff n:=by
 induction m using Nat.strong_induction_on with
 | h m ih =>
  intro n
  match m with
  | 0 =>
   rw [bPoly_zero,Polynomial.coeff_one]
   split_ifs <;> norm_num
  | m+1 =>
   rw [bPoly_succ]
   cases n with
   | zero => rw [Polynomial.coeff_X_mul_zero]
   | succ n =>
    rw [Polynomial.coeff_X_mul,Polynomial.finsetSum_coeff]
    apply Finset.sum_nonneg
    intro j hj
    have hj':=Finset.mem_range.mp hj
    rw [Polynomial.coeff_mul]
    apply Finset.sum_nonneg
    intro kl _
    have hcomp_nn:∀ p:Polynomial ℝ,(∀ i,0<=p.coeff i) →
      ∀ k,0<=(p.comp (Polynomial.X+1)).coeff k:=by
     intro p hp k
     rw [Polynomial.comp_eq_sum_left,Polynomial.sum_def,Polynomial.finsetSum_coeff]
     apply Finset.sum_nonneg
     intro e _
     rw [Polynomial.coeff_C_mul]
     apply mul_nonneg (hp e)
     rw [add_pow]
     simp only [one_pow,mul_one,Polynomial.finsetSum_coeff]
     apply Finset.sum_nonneg
     intro i _
     rw [mul_comm,← Polynomial.C_eq_natCast,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
     split_ifs <;> positivity
    exact mul_nonneg (hcomp_nn _ (ih j (by omega)) _) (hcomp_nn _ (ih (m - j) (by omega)) _)
lemma bPoly_coeff_zero (m:ℕ) (hm:1<=m):(bPoly m).coeff 0=0:=by
 obtain ⟨r,rfl⟩:∃ r,m=r+1:=⟨m - 1,by omega⟩
 rw [bPoly_succ,Polynomial.coeff_X_mul_zero]
noncomputable def U_ps (j:ℕ):PowerSeries ℝ :=
 PowerSeries.mk fun n => (bPoly (n+j)).coeff n
noncomputable def V_ps (j:ℕ):PowerSeries ℝ :=
 PowerSeries.mk fun n => ((bPoly (n+j)).comp (Polynomial.X+1)).coeff n
lemma b_eq_sum_U (m y:ℕ) :
  b m y=∑ j ∈ range (m+1),(y:ℝ)^(m - j)*(U_ps j).coeff (m - j):=by
 rw [← bPoly_eval,Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (bPoly_natDegree_le m) (Nat.lt_succ_self m))]
 refine Finset.sum_nbij (fun n => m - n) ?_ ?_ ?_ ?_
 ·
  intro n hn;rw [mem_range] at hn ⊢;omega
 ·
  intro n₁ hn₁ n₂ hn₂ h;simp only [Finset.mem_coe,mem_range] at hn₁ hn₂;dsimp only at h;omega
 ·
  intro j hj;simp only [Finset.mem_coe,mem_range] at hj
  exact ⟨m - j,Finset.mem_coe.mpr (mem_range.mpr (by omega)),by dsimp only;omega⟩
 ·
  intro n hn;rw [mem_range] at hn
  simp only [U_ps,PowerSeries.coeff_mk]
  rw [show m - (m - n)=n by omega,show n+(m - n)=m by omega,mul_comm]
lemma coeff_comp_X_add_one (p:Polynomial ℝ) (n:ℕ) :
  (p.comp (Polynomial.X+1)).coeff n =
   ∑ r ∈ range (p.natDegree+1 - n),p.coeff (n+r)*((n+r).choose r:ℝ):=by
 rw [Polynomial.comp_eq_sum_left,Polynomial.sum_def,Polynomial.finsetSum_coeff]
 have h1:∀ k ∈ range (p.natDegree+1),
   (Polynomial.C (p.coeff k)*(Polynomial.X+1)^k).coeff n =
    if n<=k then p.coeff k*(k.choose n:ℝ) else 0:=by
  intro k _
  rw [Polynomial.coeff_C_mul,add_pow]
  simp only [one_pow,mul_one,Polynomial.finsetSum_coeff]
  have hterm:∀ i ∈ range (k+1),
    (Polynomial.X^i*(k.choose i:Polynomial ℝ)).coeff n =
     if i=n then (k.choose n:ℝ) else 0:=by
   intro i _
   rw [mul_comm,← Polynomial.C_eq_natCast,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
   by_cases h:i=n
   ·
    subst h;simp
   ·
    rw [if_neg h,if_neg (Ne.symm h),mul_zero]
  rw [Finset.sum_congr rfl hterm,Finset.sum_ite_eq']
  simp only [mem_range,Nat.lt_succ_iff]
  split_ifs <;> ring
 have hsupp:p.support ⊆ range (p.natDegree+1):=fun k hk =>
  mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
 rw [Finset.sum_subset hsupp]
 ·
  rw [Finset.sum_congr rfl h1,← Finset.sum_filter]
  refine Finset.sum_nbij (fun k => k - n) ?_ ?_ ?_ ?_
  ·
   intro k hk;rw [mem_filter,mem_range] at hk;rw [mem_range];omega
  ·
   intro k₁ hk₁ k₂ hk₂ h;simp only [Finset.mem_coe,mem_filter] at hk₁ hk₂;dsimp only at h;omega
  ·
   intro r hr;simp only [Finset.mem_coe,mem_range] at hr
   exact ⟨n+r,Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩),by dsimp only;omega⟩
  ·
   intro k hk;rw [mem_filter] at hk
   rw [show n+(k - n)=k by omega,Nat.choose_symm hk.2]
 ·
  intro k _ hk;simp [Polynomial.notMem_support_iff.mp hk]
lemma iter_deriv_coeff (F:PowerSeries ℝ) (r n:ℕ) :
  ((PowerSeries.derivative ℝ)^[r] F).coeff n =
   ((r.factorial:ℝ)*((n+r).choose r:ℝ))*F.coeff (n+r):=by
 induction r generalizing n with
 | zero => simp
 | succ r ih =>
  rw [Function.iterate_succ_apply',PowerSeries.coeff_derivative,ih (n+1)]
  rw [show n+1+r=n+(r+1) by omega]
  have hcomb:((n+1:ℕ):ℝ)*((r.factorial:ℝ)*((n+(r+1)).choose r:ℝ)) =
    (((r+1).factorial:ℝ)*((n+(r+1)).choose (r+1):ℝ)):=by
   have hnat:(n+1)*(r.factorial*(n+(r+1)).choose r) =
     (r+1).factorial*(n+(r+1)).choose (r+1):=by
    have h1:=Nat.choose_mul_factorial_mul_factorial (show r<=n+(r+1) by omega)
    have h2:=Nat.choose_mul_factorial_mul_factorial (show r+1<=n+(r+1) by omega)
    rw [show n+(r+1) - r=n+1 by omega] at h1
    rw [show n+(r+1) - (r+1)=n by omega] at h2
    have hfac:(n+1).factorial=(n+1)*n.factorial:=Nat.factorial_succ n
    have hfac_pos:0 < n.factorial:=Nat.factorial_pos n
    apply Nat.mul_right_cancel hfac_pos
    calc
     (n+1)*(r.factorial*(n+(r+1)).choose r)*n.factorial
      = (n+(r+1)).choose r*r.factorial*((n+1)*n.factorial):=by ring
     _=(n+(r+1)).choose r*r.factorial*(n+1).factorial:=by rw [← hfac]
     _=(n+(r+1)).factorial:=h1
     _=(n+(r+1)).choose (r+1)*(r+1).factorial*n.factorial:=h2.symm
     _=(r+1).factorial*(n+(r+1)).choose (r+1)*n.factorial:=by ring
   exact_mod_cast hnat
  push_cast at hcomb ⊢
  linear_combination F.coeff (n+(r+1))*hcomb
lemma V_ps_eq_sum_deriv (j:ℕ) :
  V_ps j=∑ r ∈ range (j+1),
   PowerSeries.C ((r.factorial:ℝ)⁻¹)*(PowerSeries.derivative ℝ)^[r] (U_ps (j - r)):=by
 ext n
 simp only [V_ps,PowerSeries.coeff_mk,map_sum,PowerSeries.coeff_C_mul,iter_deriv_coeff,U_ps]
 rw [coeff_comp_X_add_one]
 have hdeg:(bPoly (n+j)).natDegree<=n+j:=bPoly_natDegree_le (n+j)
 have hsub:range ((bPoly (n+j)).natDegree+1 - n) ⊆ range (j+1):=by
  intro r hr;rw [mem_range] at hr ⊢;omega
 rw [← Finset.sum_subset hsub]
 ·
  apply Finset.sum_congr rfl
  intro r hr
  have hr':=Finset.mem_range.mp hr
  rw [show n+r+(j - r)=n+j by omega]
  have hrf:(r.factorial:ℝ)≠0:=by positivity
  field_simp
 ·
  intro r hr hnot
  rw [mem_range] at hr hnot
  rw [show n+r+(j - r)=n+j by omega]
  have hgt:(bPoly (n+j)).natDegree < n+r:=by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt,mul_zero,mul_zero]
lemma V_ps_zero:V_ps 0=U_ps 0:=by
 rw [V_ps_eq_sum_deriv 0]
 simp
lemma U_ps_zero_eq:U_ps 0=1+PowerSeries.X*(U_ps 0)^2:=by
 ext n
 cases n with
 | zero =>
  rw [map_add,PowerSeries.coeff_one,if_pos rfl,PowerSeries.coeff_zero_X_mul,add_zero]
  simp [U_ps,bPoly_zero]
 | succ n =>
  rw [map_add,PowerSeries.coeff_one,if_neg (Nat.succ_ne_zero n),zero_add,
   PowerSeries.coeff_succ_X_mul,pow_two,PowerSeries.coeff_mul,
   Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [U_ps,PowerSeries.coeff_mk,Nat.add_zero]
  rw [bPoly_succ,Polynomial.coeff_X_mul,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  have hj':=Finset.mem_range.mp hj
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have honly:∀ k ∈ range (n+1),
    ((bPoly j).comp (Polynomial.X+1)).coeff k *
     ((bPoly (n - j)).comp (Polynomial.X+1)).coeff (n - k) =
    if k=j then (bPoly j).coeff j*(bPoly (n - j)).coeff (n - j) else 0:=by
   intro k hk
   have hk':=Finset.mem_range.mp hk
   have hx1:(Polynomial.X+1:Polynomial ℝ).natDegree=1:=by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
   have hd1:((bPoly j).comp (Polynomial.X+1)).natDegree<=j:=by
    refine le_trans Polynomial.natDegree_comp_le ?_
    rw [hx1,mul_one];exact bPoly_natDegree_le j
   have hd2:((bPoly (n - j)).comp (Polynomial.X+1)).natDegree<=n - j:=by
    refine le_trans Polynomial.natDegree_comp_le ?_
    rw [hx1,mul_one];exact bPoly_natDegree_le (n - j)
   by_cases hkj:k=j
   ·
    subst hkj;rw [if_pos rfl]
    have hc:∀ m,((bPoly m).comp (Polynomial.X+1)).coeff m=(bPoly m).coeff m:=fun m => by
     rw [coeff_comp_X_add_one]
     by_cases hm:(bPoly m).natDegree < m
     ·
      rw [show (bPoly m).natDegree+1 - m=0 by omega,range_zero,sum_empty,
       Polynomial.coeff_eq_zero_of_natDegree_lt hm]
     ·
      have hdm:(bPoly m).natDegree=m:=le_antisymm (bPoly_natDegree_le m) (by omega)
      rw [hdm,show m+1 - m=1 by omega,range_one,sum_singleton]
      simp
    rw [hc k,hc (n - k)]
   ·
    rw [if_neg hkj]
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    ·
     rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd2 (by omega)),mul_zero]
    ·
     rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd1 hgt),zero_mul]
  rw [Finset.sum_congr rfl honly,Finset.sum_ite_eq']
  simp only [mem_range,Nat.lt_succ_iff,show j<=n by omega,↓reduceIte]
lemma U_ps_succ_eq (j:ℕ) (hj:1<=j) :
  U_ps j=PowerSeries.X*∑ i ∈ range (j+1),V_ps i*V_ps (j - i):=by
 ext n
 cases n with
 | zero =>
  simp only [U_ps,PowerSeries.coeff_mk,zero_add,PowerSeries.coeff_zero_X_mul]
  exact bPoly_coeff_zero j hj
 | succ n =>
  rw [PowerSeries.coeff_succ_X_mul]
  simp only [U_ps,PowerSeries.coeff_mk,map_sum,
   PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,V_ps]
  rw [show n+1+j=(n+j)+1 by omega,bPoly_succ,Polynomial.coeff_X_mul,
   Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_comm]
  have hinner:∀ p ∈ range (n+1),
    ∑ a ∈ range (n+j+1),
     ((bPoly a).comp (Polynomial.X+1)).coeff p *
      ((bPoly (n+j - a)).comp (Polynomial.X+1)).coeff (n - p) =
    ∑ i ∈ range (j+1),
     ((bPoly (p+i)).comp (Polynomial.X+1)).coeff p *
      ((bPoly (n - p+(j - i))).comp (Polynomial.X+1)).coeff (n - p):=by
   intro p hp
   have hp':=Finset.mem_range.mp hp
   have hzero:∀ a ∈ range (n+j+1),
     ¬ (p<=a∧a<=p+j) →
     ((bPoly a).comp (Polynomial.X+1)).coeff p *
      ((bPoly (n+j - a)).comp (Polynomial.X+1)).coeff (n - p)=0:=by
    intro a ha hnot
    have ha':=Finset.mem_range.mp ha
    have hd:∀ m,((bPoly m).comp (Polynomial.X+1)).natDegree<=m:=fun m => by
     refine le_trans Polynomial.natDegree_comp_le ?_
     have hx1:(Polynomial.X+1:Polynomial ℝ).natDegree=1:=by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
     rw [hx1,mul_one];exact bPoly_natDegree_le m
    by_cases hpa:a < p
    ·
     rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hd a) hpa),zero_mul]
    ·
     have hgt:n+j - a < n - p:=by omega
     rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hd _) hgt),mul_zero]
   rw [← Finset.sum_filter_of_ne (fun a ha hne => by by_contra hc;exact hne (hzero a ha hc))]
   refine Finset.sum_nbij (fun a => a - p) ?_ ?_ ?_ ?_
   ·
    intro a ha;rw [mem_filter,mem_range] at ha;rw [mem_range];omega
   ·
    intro a₁ ha₁ a₂ ha₂ h;simp only [Finset.mem_coe,mem_filter] at ha₁ ha₂;dsimp only at h;omega
   ·
    intro i hi;simp only [Finset.mem_coe,mem_range] at hi
    exact ⟨p+i,Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega⟩),by dsimp only;omega⟩
   ·
    intro a ha;rw [mem_filter] at ha
    rw [show p+(a - p)=a by omega,show n - p+(j - (a - p))=n+j - a by omega]
  rw [Finset.sum_congr rfl hinner,Finset.sum_comm]
noncomputable def A:ℕ->ℝ
 | 0 => 0
 | 1 => 1
 | j+2 =>
  (3*(j+2:ℝ) - 4)*A (j+1) +
   (1/2:ℝ)*∑ i ∈ (range (j+1)).attach,A (i.1+1)*A (j+1 - i.1)
termination_by j => j
decreasing_by
 all_goals
  first
  | omega
  | (have:=Finset.mem_range.mp i.2;omega)
lemma A_eq_succ_succ (j:ℕ) :
  A (j+2)=(3*(j+2:ℝ) - 4)*A (j+1) +
   (1/2:ℝ)*∑ i ∈ range (j+1),A (i+1)*A (j+1 - i):=by
 rw [A,Finset.sum_attach (range (j+1)) (fun i => A (i+1)*A (j+1 - i))]
lemma A_nonneg (j:ℕ):0<=A j:=by
 induction j using Nat.strong_induction_on with
 | h j ih =>
  match j with
  | 0 => simp [A]
  | 1 => simp [A]
  | j+2 =>
   rw [A_eq_succ_succ]
   apply add_nonneg
   ·
    apply mul_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (ih (j+1) (by omega))
   ·
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg;intro i hi
    have hi':=Finset.mem_range.mp hi
    exact mul_nonneg (ih (i+1) (by omega)) (ih (j+1 - i) (by omega))
noncomputable def v:ℕ->ℝ
 | 0 => 1
 | n+1 => 3*((n:ℝ)+1/6)*((n:ℝ)+5/6)/((n:ℝ)+1)*v n
lemma v_pos (n:ℕ):0 < v n:=by
 induction n with
 | zero => simp [v]
 | succ n ih => unfold v;positivity
lemma v_nonneg (n:ℕ):0<=v n:=(v_pos n).le
lemma v_eq_Gamma (n:ℕ) :
  v n=(3:ℝ)^n*Real.Gamma (n+1/6)*Real.Gamma (n+5/6) /
   (2*Real.pi*(n.factorial:ℝ)):=by
 have href:Real.Gamma (1/6)*Real.Gamma (5/6)=2*Real.pi:=by
  have h:=Real.Gamma_mul_Gamma_one_sub (1/6:ℝ)
  rw [show (1:ℝ) - 1/6=5/6 by norm_num] at h
  rw [h,show Real.pi*(1/6:ℝ)=Real.pi/6 by ring,Real.sin_pi_div_six]
  ring
 induction n with
 | zero =>
  simp only [v,pow_zero,one_mul,Nat.cast_zero,zero_add,Nat.factorial_zero,Nat.cast_one,
   mul_one]
  rw [href,div_self (by positivity)]
 | succ n ih =>
  rw [v,ih]
  have hg1:Real.Gamma ((n+1:ℕ)+1/6)=(n+1/6)*Real.Gamma (n+1/6):=by
   push_cast;rw [show (n:ℝ)+1+1/6=((n:ℝ)+1/6)+1 by ring]
   exact Real.Gamma_add_one (by positivity)
  have hg2:Real.Gamma ((n+1:ℕ)+5/6)=(n+5/6)*Real.Gamma (n+5/6):=by
   push_cast;rw [show (n:ℝ)+1+5/6=((n:ℝ)+5/6)+1 by ring]
   exact Real.Gamma_add_one (by positivity)
  rw [hg1,hg2,Nat.factorial_succ,Nat.cast_mul]
  push_cast
  have hfact:(n.factorial:ℝ)≠0:=by positivity
  have hpi:(2*Real.pi:ℝ)≠0:=by positivity
  have hn1:(n:ℝ)+1≠0:=by positivity
  field_simp
  ring
lemma Gamma_pair_upper (n:ℕ) (hn:1<=n) :
  Real.Gamma ((n:ℝ)+1/6)*Real.Gamma ((n:ℝ)+5/6) ≤
   ((n - 1).factorial:ℝ)*(n.factorial:ℝ):=by
 have hconv:=Real.convexOn_log_Gamma
 have hn_pos:(0:ℝ) < (n:ℝ):=Nat.cast_pos.mpr hn
 have h1:(n:ℝ) ∈ Set.Ioi (0:ℝ):=Set.mem_Ioi.mpr hn_pos
 have h2:(n:ℝ)+1 ∈ Set.Ioi (0:ℝ):=Set.mem_Ioi.mpr (by linarith)
 have hc1:=hconv.2 h1 h2 (by norm_num:(0:ℝ)<=5/6) (by norm_num:(0:ℝ)<=1/6) (by norm_num)
 have hc2:=hconv.2 h1 h2 (by norm_num:(0:ℝ)<=1/6) (by norm_num:(0:ℝ)<=5/6) (by norm_num)
 simp only [smul_eq_mul,Function.comp_apply] at hc1 hc2
 rw [show (5/6:ℝ)*(n:ℝ)+(1/6:ℝ)*((n:ℝ)+1)=(n:ℝ)+1/6 by ring] at hc1
 rw [show (1/6:ℝ)*(n:ℝ)+(5/6:ℝ)*((n:ℝ)+1)=(n:ℝ)+5/6 by ring] at hc2
 have hsum:Real.log (Real.Gamma ((n:ℝ)+1/6))+Real.log (Real.Gamma ((n:ℝ)+5/6)) ≤
   Real.log (Real.Gamma (n:ℝ))+Real.log (Real.Gamma ((n:ℝ)+1)):=by linarith
 have hexp:=Real.exp_le_exp.mpr hsum
 rw [Real.exp_add,Real.exp_add,
  Real.exp_log (Real.Gamma_pos_of_pos (by linarith)),
  Real.exp_log (Real.Gamma_pos_of_pos (by linarith)),
  Real.exp_log (Real.Gamma_pos_of_pos hn_pos),
  Real.exp_log (Real.Gamma_pos_of_pos (by linarith))] at hexp
 have hg1:Real.Gamma (n:ℝ)=((n - 1).factorial:ℝ):=by
  have:=Real.Gamma_nat_eq_factorial (n - 1)
  rwa [show ((n - 1:ℕ):ℝ)+1=(n:ℝ) by exact_mod_cast (by omega:n - 1+1=n)] at this
 have hg2:Real.Gamma ((n:ℝ)+1)=(n.factorial:ℝ):=Real.Gamma_nat_eq_factorial n
 rwa [hg1,hg2] at hexp
lemma sum_A_mul_v (n:ℕ) (hn:1<=n) :
  ∑ i ∈ range n,A (i+2)*v (n - 1 - i)=6*(n:ℝ)*v n:=by
 let D:PowerSeries ℝ:=PowerSeries.mk fun k => if 2<=k then A k else 0
 let V:PowerSeries ℝ:=PowerSeries.mk v
 have hcoeff_X_mul_d:∀ (F:PowerSeries ℝ) (k:ℕ),
   (PowerSeries.X*PowerSeries.derivative ℝ F).coeff k=(k:ℝ)*F.coeff k:=by
  intro F k
  cases k with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ k =>
   rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative]
   push_cast;ring
 have hcoeff_X2_mul_d:∀ (F:PowerSeries ℝ) (k:ℕ),
   (PowerSeries.X^2*PowerSeries.derivative ℝ F).coeff k =
    if 2<=k then ((k - 1:ℕ):ℝ)*F.coeff (k - 1) else 0:=by
  intro F k
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  ·
   rw [PowerSeries.coeff_derivative,show k - 2+1=k - 1 by omega]
   have:((k - 2:ℕ):ℝ)+1=((k - 1:ℕ):ℝ):=by
    rw [show k - 1=k - 2+1 by omega];push_cast;ring
   rw [this];ring
  ·
   rfl
 have hcoeff_X2_mul_d2:∀ (F:PowerSeries ℝ) (k:ℕ),
   (PowerSeries.X^2*PowerSeries.derivative ℝ (PowerSeries.derivative ℝ F)).coeff k =
    ((k:ℝ)*((k:ℝ) - 1))*F.coeff k:=by
  intro F k
  rw [hcoeff_X2_mul_d]
  split_ifs with h
  ·
   rw [PowerSeries.coeff_derivative,show k - 1+1=k by omega]
   have:((k - 1:ℕ):ℝ)+1=(k:ℝ):=by
    rw [show k=k - 1+1 by omega];push_cast;ring
   have:((k - 1:ℕ):ℝ)=(k:ℝ) - 1:=by linarith
   rw [this];ring
  ·
   rcases k with _ | _ | k
   ·
    simp
   ·
    simp
   ·
    omega
 have hV_deriv:PowerSeries.derivative ℝ V =
   PowerSeries.C (3:ℝ)*(PowerSeries.X^2*PowerSeries.derivative ℝ (PowerSeries.derivative ℝ V)) +
   PowerSeries.C (6:ℝ)*(PowerSeries.X*PowerSeries.derivative ℝ V) +
   PowerSeries.C (5/12:ℝ)*V:=by
  ext k
  simp only [map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_derivative,
   hcoeff_X2_mul_d2,hcoeff_X_mul_d,V,PowerSeries.coeff_mk,v]
  have hk:(k:ℝ)+1≠0:=by positivity
  field_simp
  ring
 have hD_eq:D=PowerSeries.C (3:ℝ)*(PowerSeries.X^2*PowerSeries.derivative ℝ D) +
   PowerSeries.C (1/2:ℝ)*(D*D)+PowerSeries.C (5/2:ℝ)*PowerSeries.X^2:=by
  ext k
  rw [map_add,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,
   hcoeff_X2_mul_d,PowerSeries.coeff_X_pow]
  rcases k with _ | _ | _ | k
  ·
   simp [D,PowerSeries.coeff_mul]
  ·
   simp [D,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  ·
   simp only [D,PowerSeries.coeff_mk,show 2<=2 by omega,↓reduceIte,mul_one,
    show ¬ (2<=1) by omega,mul_zero,zero_add]
   rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
   simp only [PowerSeries.coeff_mk,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
   norm_num [A_eq_succ_succ 0,A]
  ·
   have h2:2<=k+3:=by omega
   have hne:k+3≠2:=by omega
   simp only [D,PowerSeries.coeff_mk,h2,hne,↓reduceIte,mul_zero,add_zero,
    show k+3 - 1=k+2 by omega,show 2<=k+2 by omega]
   rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
   have hlhs:=A_eq_succ_succ (k+1)
   rw [show k+1+2=k+3 by omega,show k+1+1=k+2 by omega] at hlhs
   rw [hlhs]
   have hsumD:∑ i ∈ range (k+4),
     (PowerSeries.mk fun m => if 2<=m then A m else 0).coeff i *
     (PowerSeries.mk fun m => if 2<=m then A m else 0).coeff (k+3 - i) =
     ∑ i ∈ range k,A (i+2)*A (k+1 - i):=by
    simp_rw [PowerSeries.coeff_mk]
    rw [Finset.sum_range_succ',Finset.sum_range_succ']
    simp only [show ¬ (2<=0) by omega,show ¬ (2<=1) by omega,↓reduceIte,zero_mul,add_zero]
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    simp only [show ¬ (2<=k+3 - (k+2)) by omega,
     show ¬ (2<=k+3 - (k+3)) by omega,↓reduceIte,mul_zero,add_zero]
    apply Finset.sum_congr rfl;intro i hi
    have hi':=Finset.mem_range.mp hi
    have h1:2<=i+1+1:=by omega
    have h2:2<=k+3 - (i+1+1):=by omega
    simp only [h1,h2,↓reduceIte]
    rw [show i+1+1=i+2 by omega,show k+3 - (i+2)=k+1 - i by omega]
   have hsumA:∑ i ∈ range (k+2),A (i+1)*A (k+2 - i) =
     2*A (k+2)+∑ i ∈ range k,A (i+2)*A (k+1 - i):=by
    rw [Finset.sum_range_succ',Finset.sum_range_succ]
    simp [show k+2 - 0=k+2 by omega,show k+2 - (k+1)=1 by omega,
     show ∀ i,i+1+1=i+2 by omega,
     show ∀ i,k+2 - (i+1)=k+1 - i by omega,A]
    ring
   rw [hsumD,hsumA]
   push_cast
   ring
 let W:PowerSeries ℝ:=D*V - PowerSeries.C (6:ℝ)*(PowerSeries.X^2*PowerSeries.derivative ℝ V)
 have hW_eq:W=PowerSeries.C (3:ℝ)*(PowerSeries.X^2*PowerSeries.derivative ℝ W) +
   PowerSeries.C (1/2:ℝ)*(D*W):=by
  have hC2:(PowerSeries.C (2:ℝ):PowerSeries ℝ)=2:=by exact map_ofNat _ 2
  have hdX2:PowerSeries.derivative ℝ (PowerSeries.X^2:PowerSeries ℝ) =
    PowerSeries.C (2:ℝ)*PowerSeries.X:=by
   rw [show (PowerSeries.X^2:PowerSeries ℝ)=PowerSeries.X*PowerSeries.X by ring,
    Derivation.leibniz,PowerSeries.derivative_X,hC2]
   ring
  have hdW:PowerSeries.derivative ℝ W =
    PowerSeries.derivative ℝ D*V+D*PowerSeries.derivative ℝ V -
    PowerSeries.C (6:ℝ)*(PowerSeries.C (2:ℝ)*(PowerSeries.X*PowerSeries.derivative ℝ V) +
     PowerSeries.X^2*PowerSeries.derivative ℝ (PowerSeries.derivative ℝ V)):=by
   dsimp only [W]
   rw [map_sub,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz]
   simp [hdX2]
   ring
  have hC6_512:PowerSeries.C (6:ℝ)*PowerSeries.C (5/12:ℝ)=PowerSeries.C (5/2:ℝ):=by
   rw [← map_mul];norm_num
  have hC3_6:PowerSeries.C (3:ℝ)*PowerSeries.C (6:ℝ)=PowerSeries.C (18:ℝ):=by
   rw [← map_mul];norm_num
  have hC6_6:PowerSeries.C (6:ℝ)*PowerSeries.C (6:ℝ)=PowerSeries.C (36:ℝ):=by
   rw [← map_mul];norm_num
  have hC6_3:PowerSeries.C (6:ℝ)*PowerSeries.C (3:ℝ)=PowerSeries.C (18:ℝ):=by
   rw [← map_mul];norm_num
  have hC18_2:PowerSeries.C (18:ℝ)*PowerSeries.C (2:ℝ)=PowerSeries.C (36:ℝ):=by
   rw [← map_mul];norm_num
  have hC3_12:PowerSeries.C (3:ℝ) - PowerSeries.C (1/2:ℝ)*PowerSeries.C (6:ℝ)=0:=by
   rw [← map_mul,← map_sub];norm_num
  have h6:PowerSeries.C (6:ℝ)*(PowerSeries.X^2*PowerSeries.derivative ℝ V) =
    PowerSeries.C (18:ℝ)*(PowerSeries.X^4*PowerSeries.derivative ℝ (PowerSeries.derivative ℝ V)) +
    PowerSeries.C (36:ℝ)*(PowerSeries.X^3*PowerSeries.derivative ℝ V) +
    PowerSeries.C (5/2:ℝ)*(PowerSeries.X^2*V):=by
   conv_lhs => rw [hV_deriv]
   linear_combination
    (PowerSeries.X^4*PowerSeries.derivative ℝ (PowerSeries.derivative ℝ V))*hC6_3 +
    (PowerSeries.X^3*PowerSeries.derivative ℝ V)*hC6_6 +
    (PowerSeries.X^2*V)*hC6_512
  have hD_sub:PowerSeries.C (3:ℝ)*(PowerSeries.X^2*PowerSeries.derivative ℝ D) +
    PowerSeries.C (1/2:ℝ)*(D*D)=D - PowerSeries.C (5/2:ℝ)*PowerSeries.X^2:=by
   linear_combination -hD_eq
  dsimp only [W] at hdW ⊢
  rw [hdW]
  calc
   D*V - PowerSeries.C (6:ℝ)*(PowerSeries.X^2*PowerSeries.derivative ℝ V)
    = (D - PowerSeries.C (5/2:ℝ)*PowerSeries.X^2)*V -
     (PowerSeries.C (18:ℝ)*(PowerSeries.X^4*PowerSeries.derivative ℝ (PowerSeries.derivative ℝ V)) +
      PowerSeries.C (36:ℝ)*(PowerSeries.X^3*PowerSeries.derivative ℝ V)):=by
      linear_combination -h6
   _=(PowerSeries.C (3:ℝ)*(PowerSeries.X^2*PowerSeries.derivative ℝ D) +
      PowerSeries.C (1/2:ℝ)*(D*D))*V -
     (PowerSeries.C (3:ℝ)*PowerSeries.C (6:ℝ) *
       (PowerSeries.X^4*PowerSeries.derivative ℝ (PowerSeries.derivative ℝ V)) +
      PowerSeries.C (3:ℝ)*PowerSeries.C (6:ℝ)*PowerSeries.C (2:ℝ) *
       (PowerSeries.X^3*PowerSeries.derivative ℝ V)) +
     (PowerSeries.C (3:ℝ) - PowerSeries.C (1/2:ℝ)*PowerSeries.C (6:ℝ)) *
      (PowerSeries.X^2*D*PowerSeries.derivative ℝ V):=by
      rw [← hD_sub,hC3_6,hC18_2,hC3_12];ring
   _=PowerSeries.C (3:ℝ)*(PowerSeries.X^2 *
      (PowerSeries.derivative ℝ D*V+D*PowerSeries.derivative ℝ V -
       PowerSeries.C (6:ℝ)*(PowerSeries.C (2:ℝ)*(PowerSeries.X*PowerSeries.derivative ℝ V) +
        PowerSeries.X^2*PowerSeries.derivative ℝ (PowerSeries.derivative ℝ V)))) +
     PowerSeries.C (1/2:ℝ) *
      (D*(D*V - PowerSeries.C (6:ℝ)*(PowerSeries.X^2*PowerSeries.derivative ℝ V))):=by
      ring
 have hW_zero:∀ k:ℕ,W.coeff k=0:=by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
   rw [hW_eq,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,
    hcoeff_X2_mul_d,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
   have ht1:(if 2<=k then ((k - 1:ℕ):ℝ)*W.coeff (k - 1) else 0)=0:=by
    split_ifs with h
    ·
     rw [ih (k - 1) (by omega),mul_zero]
    ·
     rfl
   have ht2:∑ i ∈ range (k+1),D.coeff i*W.coeff (k - i)=0:=by
    apply Finset.sum_eq_zero;intro i hi
    by_cases hi2:2<=i
    ·
     rw [ih (k - i) (by have:=Finset.mem_range.mp hi;omega),mul_zero]
    ·
     simp [D,hi2]
   rw [ht1,ht2];ring
 have hcoeff:=hW_zero (n+1)
 rw [show W.coeff (n+1)=(D*V).coeff (n+1) -
   (PowerSeries.C (6:ℝ)*(PowerSeries.X^2*PowerSeries.derivative ℝ V)).coeff (n+1) from
  map_sub _ _ _] at hcoeff
 rw [sub_eq_zero,PowerSeries.coeff_C_mul,hcoeff_X2_mul_d] at hcoeff
 simp only [show 2<=n+1 by omega,↓reduceIte,show n+1 - 1=n by omega] at hcoeff
 rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
 have hsum_eq:∑ i ∈ range (n+2),D.coeff i*V.coeff (n+1 - i) =
   ∑ i ∈ range n,A (i+2)*v (n - 1 - i):=by
  rw [Finset.sum_range_succ',Finset.sum_range_succ']
  simp [D,V,show ∀ i,i+1+1=i+2 by omega,
   show ∀ i,n+1 - (i+2)=n - 1 - i by omega]
 rw [hsum_eq] at hcoeff
 rw [hcoeff]
 simp only [V,PowerSeries.coeff_mk]
 ring
lemma A_le_six_v (n:ℕ) (hn:1<=n):A (n+1)<=6*(n:ℝ)*v n:=by
 have h:=sum_A_mul_v n hn
 rw [← h]
 calc
  A (n+1)=A ((n - 1)+2)*v (n - 1 - (n - 1)):=by
    simp [show n - 1+2=n+1 by omega,v]
  _<=∑ i ∈ range n,A (i+2)*v (n - 1 - i) :=
    Finset.single_le_sum (f:=fun i => A (i+2)*v (n - 1 - i))
     (fun i _ => mul_nonneg (A_nonneg _) (v_nonneg _))
     (Finset.mem_range.mpr (by omega))
lemma A_le_sharp (j:ℕ) (hj:2<=j) :
  A j<=(3:ℝ)^j*((j - 1).factorial:ℝ)/Real.pi:=by
 obtain ⟨n,rfl⟩:∃ n,j=n+1:=⟨j - 1,by omega⟩
 have hn:1<=n:=by omega
 have h1:=A_le_six_v n hn
 rw [v_eq_Gamma] at h1
 have hgam:=Gamma_pair_upper n hn
 have hfact_eq:(n.factorial:ℝ)=(n:ℝ)*((n - 1).factorial:ℝ):=by
  have:n.factorial=n*(n - 1).factorial:=by
   cases n with
   | zero => omega
   | succ k => simp [Nat.factorial_succ]
  exact_mod_cast this
 have hstep:6*(n:ℝ)*((3:ℝ)^n*Real.Gamma ((n:ℝ)+1/6)*Real.Gamma ((n:ℝ)+5/6) /
   (2*Real.pi*(n.factorial:ℝ))) ≤
   6*(n:ℝ)*((3:ℝ)^n*(((n - 1).factorial:ℝ)*(n.factorial:ℝ)) /
   (2*Real.pi*(n.factorial:ℝ))):=by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_assoc ((3:ℝ)^n)]
  exact mul_le_mul_of_nonneg_left hgam (by positivity)
 refine h1.trans (hstep.trans (le_of_eq ?_))
 simp only [Nat.add_sub_cancel]
 have hfn:(n.factorial:ℝ)≠0:=by positivity
 have hpi:Real.pi≠0:=Real.pi_pos.ne'
 rw [pow_succ,hfact_eq]
 field_simp [hfn,hpi]
 ring
lemma A_le_crude (j:ℕ) (hj:1<=j) :
  A j<=(3:ℝ)^j*((j - 1).factorial:ℝ):=by
 rcases eq_or_lt_of_le hj with rfl | hj2
 ·
  simp [A]
 ·
  refine (A_le_sharp j hj2).trans ?_
  exact div_le_self (by positivity) (by linarith [Real.pi_gt_three])
def CoeffNonneg (F:PowerSeries ℝ):Prop:=∀ n,0<=F.coeff n
def CoeffLE (F G:PowerSeries ℝ):Prop:=∀ n,F.coeff n<=G.coeff n
lemma CoeffLE.refl (F:PowerSeries ℝ):CoeffLE F F:=fun _ => le_rfl
lemma CoeffLE.of_eq {F G:PowerSeries ℝ} (h:F=G):CoeffLE F G:=h ▸ CoeffLE.refl F
lemma CoeffLE.trans {F G H:PowerSeries ℝ} (h1:CoeffLE F G) (h2:CoeffLE G H) :
  CoeffLE F H:=fun n => (h1 n).trans (h2 n)
lemma CoeffLE.add {F₁ G₁ F₂ G₂:PowerSeries ℝ} (h1:CoeffLE F₁ G₁) (h2:CoeffLE F₂ G₂) :
  CoeffLE (F₁+F₂) (G₁+G₂):=fun n => by
 simp only [map_add];exact add_le_add (h1 n) (h2 n)
lemma CoeffNonneg.add {F G:PowerSeries ℝ} (hF:CoeffNonneg F) (hG:CoeffNonneg G) :
  CoeffNonneg (F+G):=fun n => by simp only [map_add];exact add_nonneg (hF n) (hG n)
lemma CoeffNonneg.sum {ι:Type*} (s:Finset ι) (f:ι->PowerSeries ℝ)
  (hf:∀ i ∈ s,CoeffNonneg (f i)):CoeffNonneg (∑ i ∈ s,f i):=fun n => by
 rw [map_sum];exact Finset.sum_nonneg fun i hi => hf i hi n
lemma CoeffNonneg.mul {F G:PowerSeries ℝ} (hF:CoeffNonneg F) (hG:CoeffNonneg G) :
  CoeffNonneg (F*G):=fun n => by
 rw [PowerSeries.coeff_mul];exact Finset.sum_nonneg fun ij _ => mul_nonneg (hF ij.1) (hG ij.2)
lemma CoeffNonneg.C {c:ℝ} (hc:0<=c):CoeffNonneg (PowerSeries.C c):=fun n => by
 cases n with
 | zero => simp [hc]
 | succ n => simp
lemma CoeffNonneg.X:CoeffNonneg (PowerSeries.X:PowerSeries ℝ):=fun n => by
 rw [PowerSeries.coeff_X];split_ifs <;> norm_num
lemma CoeffNonneg.derivative {F:PowerSeries ℝ} (hF:CoeffNonneg F) :
  CoeffNonneg (PowerSeries.derivative ℝ F):=fun n => by
 rw [PowerSeries.coeff_derivative];exact mul_nonneg (hF (n+1)) (by positivity)
lemma CoeffNonneg.iter_derivative {F:PowerSeries ℝ} (hF:CoeffNonneg F) (r:ℕ) :
  CoeffNonneg ((PowerSeries.derivative ℝ)^[r] F):=by
 induction r with
 | zero => exact hF
 | succ r ih => rw [Function.iterate_succ_apply'];exact ih.derivative
lemma CoeffLE.derivative {F G:PowerSeries ℝ} (h:CoeffLE F G) :
  CoeffLE (PowerSeries.derivative ℝ F) (PowerSeries.derivative ℝ G):=fun n => by
 rw [PowerSeries.coeff_derivative,PowerSeries.coeff_derivative]
 exact mul_le_mul_of_nonneg_right (h (n+1)) (by positivity)
lemma CoeffLE.iter_derivative {F G:PowerSeries ℝ} (h:CoeffLE F G) (r:ℕ) :
  CoeffLE ((PowerSeries.derivative ℝ)^[r] F) ((PowerSeries.derivative ℝ)^[r] G):=by
 induction r with
 | zero => exact h
 | succ r ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply'];exact ih.derivative
lemma CoeffLE.mul_left {F G H:PowerSeries ℝ} (hF:CoeffNonneg F) (h:CoeffLE G H) :
  CoeffLE (F*G) (F*H):=fun n => by
 rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
 exact Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_left (h ij.2) (hF ij.1)
lemma CoeffLE.mul_right {F G H:PowerSeries ℝ} (hH:CoeffNonneg H) (h:CoeffLE F G) :
  CoeffLE (F*H) (G*H):=fun n => by
 rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
 exact Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_right (h ij.1) (hH ij.2)
lemma CoeffLE.mul {F₁ G₁ F₂ G₂:PowerSeries ℝ} (h1:CoeffLE F₁ G₁) (h2:CoeffLE F₂ G₂)
  (hF₁:CoeffNonneg F₁) (hG₂:CoeffNonneg G₂):CoeffLE (F₁*F₂) (G₁*G₂) :=
 (CoeffLE.mul_left hF₁ h2).trans (CoeffLE.mul_right hG₂ h1)
lemma CoeffLE.C_mul (c:ℝ) (hc:0<=c) {F G:PowerSeries ℝ} (h:CoeffLE F G) :
  CoeffLE (PowerSeries.C c*F) (PowerSeries.C c*G) :=
 CoeffLE.mul_left (CoeffNonneg.C hc) h
lemma CoeffLE.C_mono {a b:ℝ} (hab:a<=b) {F:PowerSeries ℝ} (hF:CoeffNonneg F) :
  CoeffLE (PowerSeries.C a*F) (PowerSeries.C b*F):=fun n => by
 rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul]
 exact mul_le_mul_of_nonneg_right hab (hF n)
lemma CoeffLE.sum {ι:Type*} (s:Finset ι) (f g:ι->PowerSeries ℝ)
  (h:∀ i ∈ s,CoeffLE (f i) (g i)):CoeffLE (∑ i ∈ s,f i) (∑ i ∈ s,g i):=fun n => by
 rw [map_sum,map_sum];exact Finset.sum_le_sum fun i hi => h i hi n
lemma deriv_C_mul (c:ℝ) (F:PowerSeries ℝ) :
  PowerSeries.derivative ℝ (PowerSeries.C c*F)=PowerSeries.C c*PowerSeries.derivative ℝ F:=by
 rw [Derivation.leibniz,PowerSeries.derivative_C,smul_zero,add_zero,smul_eq_mul]
lemma iter_deriv_add (F G:PowerSeries ℝ) (m:ℕ) :
  (PowerSeries.derivative ℝ)^[m] (F+G) =
   (PowerSeries.derivative ℝ)^[m] F+(PowerSeries.derivative ℝ)^[m] G:=by
 induction m with
 | zero => rfl
 | succ m ihm =>
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
   Function.iterate_succ_apply',ihm,map_add]
lemma iter_deriv_C_mul (c:ℝ) (F:PowerSeries ℝ) (m:ℕ) :
  (PowerSeries.derivative ℝ)^[m] (PowerSeries.C c*F) =
   PowerSeries.C c*(PowerSeries.derivative ℝ)^[m] F:=by
 induction m with
 | zero => rfl
 | succ m ihm =>
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ihm,deriv_C_mul]
noncomputable def rf (s:ℝ) (n:ℕ):ℝ:=∏ i ∈ range n,(s+(i:ℝ))
lemma rf_zero (s:ℝ):rf s 0=1:=by simp [rf]
lemma rf_succ (s:ℝ) (n:ℕ):rf s (n+1)=rf s n*(s+(n:ℝ)):=by
 rw [rf,Finset.prod_range_succ,rf]
lemma rf_succ' (s:ℝ) (n:ℕ):rf s (n+1)=s*rf (s+1) n:=by
 rw [rf,Finset.prod_range_succ',rf]
 simp only [Nat.cast_zero,add_zero,mul_comm s]
 congr 1
 apply Finset.prod_congr rfl;intro i _;push_cast;ring
lemma rf_nonneg {s:ℝ} (hs:0<=s) (n:ℕ):0<=rf s n :=
 Finset.prod_nonneg fun i _ => by linarith [Nat.cast_nonneg (α:=ℝ) i]
noncomputable def P (s:ℝ):PowerSeries ℝ :=
 PowerSeries.mk fun n => (4:ℝ)^n*rf s n/(n.factorial:ℝ)
lemma P_coeff (s:ℝ) (n:ℕ):(P s).coeff n=(4:ℝ)^n*rf s n/(n.factorial:ℝ) :=
 PowerSeries.coeff_mk _ _
lemma P_coeff_zero (s:ℝ):(P s).coeff 0=1:=by simp [P_coeff,rf_zero]
lemma P_nonneg {s:ℝ} (hs:0<=s):CoeffNonneg (P s):=fun n => by
 rw [P_coeff];exact div_nonneg (mul_nonneg (by positivity) (rf_nonneg hs n)) (by positivity)
lemma P_deriv (s:ℝ):PowerSeries.derivative ℝ (P s)=PowerSeries.C (4*s)*P (s+1):=by
 ext n
 rw [PowerSeries.coeff_derivative,PowerSeries.coeff_C_mul,P_coeff,P_coeff,rf_succ',
  Nat.factorial_succ,Nat.cast_mul,pow_succ]
 push_cast
 have h1:((n:ℝ)+1)≠0:=by positivity
 have h2:(n.factorial:ℝ)≠0:=by positivity
 field_simp [h1,h2]
lemma P_iter_deriv (s:ℝ) (r:ℕ) :
  (PowerSeries.derivative ℝ)^[r] (P s)=PowerSeries.C ((4:ℝ)^r*rf s r)*P (s+r):=by
 induction r generalizing s with
 | zero => simp [rf_zero]
 | succ r ih =>
  rw [Function.iterate_succ_apply,P_deriv,iter_deriv_C_mul,ih (s+1),← mul_assoc,← map_mul,
   rf_succ',pow_succ']
  congr 2
  ·
   ring
  ·
   push_cast;ring
lemma P_ode (s:ℝ) :
  (1 - PowerSeries.C 4*PowerSeries.X)*PowerSeries.derivative ℝ (P s) =
   PowerSeries.C (4*s)*P s:=by
 ext n
 rw [sub_mul,one_mul,map_sub,PowerSeries.coeff_C_mul]
 rw [mul_assoc,PowerSeries.coeff_C_mul]
 cases n with
 | zero =>
  rw [PowerSeries.coeff_zero_X_mul,mul_zero,sub_zero,PowerSeries.coeff_derivative,P_coeff,
   P_coeff_zero,rf_succ',rf_zero]
  simp
 | succ n =>
  rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,PowerSeries.coeff_derivative,
   P_coeff,P_coeff,rf_succ s (n+1),pow_succ,Nat.factorial_succ,Nat.cast_mul]
  push_cast
  have h1:((n:ℝ)+1)≠0:=by positivity
  have h2:((n:ℝ)+2)≠0:=by positivity
  have h3:(n.factorial:ℝ)≠0:=by positivity
  field_simp [h1,h2,h3]
  ring
lemma P_mul (a b:ℝ):P a*P b=P (a+b):=by
 have hode_prod:(1 - PowerSeries.C 4*PowerSeries.X)*PowerSeries.derivative ℝ (P a*P b) =
   PowerSeries.C (4*(a+b))*(P a*P b):=by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_add]
  have h1:(1 - PowerSeries.C 4*PowerSeries.X)*(P a*PowerSeries.derivative ℝ (P b)) =
    PowerSeries.C (4*b)*(P a*P b):=by
   calc
    (1 - PowerSeries.C 4*PowerSeries.X)*(P a*PowerSeries.derivative ℝ (P b))
     = P a*((1 - PowerSeries.C 4*PowerSeries.X)*PowerSeries.derivative ℝ (P b)):=by ring
    _=P a*(PowerSeries.C (4*b)*P b):=by rw [P_ode b]
    _=PowerSeries.C (4*b)*(P a*P b):=by ring
  have h2:(1 - PowerSeries.C 4*PowerSeries.X)*(P b*PowerSeries.derivative ℝ (P a)) =
    PowerSeries.C (4*a)*(P a*P b):=by
   calc
    (1 - PowerSeries.C 4*PowerSeries.X)*(P b*PowerSeries.derivative ℝ (P a))
     = P b*((1 - PowerSeries.C 4*PowerSeries.X)*PowerSeries.derivative ℝ (P a)):=by ring
    _=P b*(PowerSeries.C (4*a)*P a):=by rw [P_ode a]
    _=PowerSeries.C (4*a)*(P a*P b):=by ring
  rw [h1,h2,← add_mul,← map_add]
  congr 2;ring
 have hrec:∀ F:PowerSeries ℝ,
   (1 - PowerSeries.C 4*PowerSeries.X)*PowerSeries.derivative ℝ F =
    PowerSeries.C (4*(a+b))*F →
   ∀ n:ℕ,((n:ℝ)+1)*F.coeff (n+1)=4*(a+b+(n:ℝ))*F.coeff n:=by
  intro F hF n
  have hn:=congrArg (PowerSeries.coeff n) hF
  rw [sub_mul,one_mul,map_sub,mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul] at hn
  cases n with
  | zero =>
   rw [PowerSeries.coeff_zero_X_mul,mul_zero,sub_zero,PowerSeries.coeff_derivative] at hn
   simpa using hn
  | succ n =>
   rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,PowerSeries.coeff_derivative] at hn
   push_cast at hn ⊢
   linarith
 have hrec1:=hrec (P a*P b) hode_prod
 have hrec2:=hrec (P (a+b)) (P_ode (a+b))
 ext n
 induction n with
 | zero =>
  rw [PowerSeries.coeff_zero_eq_constantCoeff,map_mul,← PowerSeries.coeff_zero_eq_constantCoeff,
   P_coeff_zero,P_coeff_zero,P_coeff_zero,mul_one]
 | succ n ih =>
  have e1:=hrec1 n
  have e2:=hrec2 n
  rw [ih] at e1
  have hne:((n:ℝ)+1)≠0:=by positivity
  exact mul_left_cancel₀ hne (e1.trans e2.symm)
lemma P_one_mul:(1 - PowerSeries.C 4*PowerSeries.X)*P 1=1:=by
 have hp1:∀ n,(P 1).coeff n=(4:ℝ)^n:=fun n => by
  rw [P_coeff]
  have hrf:rf 1 n=(n.factorial:ℝ):=by
   induction n with
   | zero => simp [rf_zero]
   | succ n ih => rw [rf_succ,ih,Nat.factorial_succ,Nat.cast_mul];push_cast;ring
  rw [hrf,mul_div_cancel_right₀ _ (by positivity)]
 ext n
 rw [sub_mul,one_mul,map_sub,mul_assoc,PowerSeries.coeff_C_mul]
 cases n with
 | zero => rw [PowerSeries.coeff_zero_X_mul,mul_zero,sub_zero,hp1 0];simp
 | succ n =>
  rw [PowerSeries.coeff_succ_X_mul,hp1 (n+1),hp1 n,PowerSeries.coeff_one,
   if_neg (Nat.succ_ne_zero n),pow_succ']
  ring
lemma P_mono {a b:ℝ} (ha:0<=a) (hab:a<=b):CoeffLE (P a) (P b):=by
 have hmul:P b=P a*P (b - a):=by rw [P_mul];congr 1;ring
 rw [hmul]
 intro n
 rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
  Finset.sum_range_succ]
 simp only [Nat.sub_self,P_coeff_zero,mul_one]
 have hnn:0<=∑ i ∈ range n,(P a).coeff i*(P (b - a)).coeff (n - i) :=
  Finset.sum_nonneg fun i _ => mul_nonneg (P_nonneg ha i) (P_nonneg (by linarith) (n - i))
 linarith
lemma X_mul_P_le {s:ℝ} (hs:1<=s) :
  CoeffLE (PowerSeries.X*P s) (PowerSeries.C (1/4:ℝ)*P s):=by
 intro n
 rw [PowerSeries.coeff_C_mul]
 cases n with
 | zero =>
  rw [PowerSeries.coeff_zero_X_mul,P_coeff_zero];norm_num
 | succ n =>
  rw [PowerSeries.coeff_succ_X_mul,P_coeff,P_coeff,rf_succ,pow_succ,Nat.factorial_succ,
   Nat.cast_mul]
  push_cast
  have hrf_nn:0<=rf s n:=rf_nonneg (by linarith) n
  have h1:(n.factorial:ℝ) > 0:=by positivity
  have h2:((n:ℝ)+1) > 0:=by positivity
  have hle:(n:ℝ)+1<=s+(n:ℝ):=by linarith
  have hstep:(4:ℝ)^n*rf s n/(n.factorial:ℝ) =
    (1/4:ℝ)*((4:ℝ)^n*4*(rf s n*((n:ℝ)+1))/(((n:ℝ)+1)*(n.factorial:ℝ))):=by
   field_simp [h1.ne',h2.ne']
  rw [hstep]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hrf_nn) (by positivity)
lemma one_sub_two_X_U0_mul_P_half :
  (1 - PowerSeries.C 2*PowerSeries.X*U_ps 0)*P (1/2)=1:=by
 let Q:PowerSeries ℝ:=(1 - PowerSeries.C 2*PowerSeries.X*U_ps 0)*P (1/2)
 have hsq_lin:(1 - PowerSeries.C 2*PowerSeries.X*U_ps 0)^2 =
   1 - PowerSeries.C 4*PowerSeries.X:=by
  have hu:=U_ps_zero_eq
  have hc4:(PowerSeries.C 2:PowerSeries ℝ)^2=PowerSeries.C 4:=by
   rw [pow_two,← map_mul];norm_num
  have h22:(PowerSeries.C 2:PowerSeries ℝ)+PowerSeries.C 2=PowerSeries.C 4:=by
   rw [← map_add];norm_num
  have hsub:U_ps 0 - PowerSeries.X*(U_ps 0)^2=1:=by linear_combination hu
  calc
   (1 - PowerSeries.C 2*PowerSeries.X*U_ps 0)^2
    = 1 - PowerSeries.C 4*PowerSeries.X*(U_ps 0 - PowerSeries.X*(U_ps 0)^2):=by
     linear_combination PowerSeries.X^2*(U_ps 0)^2*hc4 - PowerSeries.X*U_ps 0*h22
   _=1 - PowerSeries.C 4*PowerSeries.X:=by rw [hsub,mul_one]
 have hQ2:Q*Q=1:=by
  dsimp only [Q]
  calc
   (1 - PowerSeries.C 2*PowerSeries.X*U_ps 0)*P (1/2) *
     ((1 - PowerSeries.C 2*PowerSeries.X*U_ps 0)*P (1/2))
    = (1 - PowerSeries.C 2*PowerSeries.X*U_ps 0)^2*(P (1/2)*P (1/2)):=by ring
   _=(1 - PowerSeries.C 4*PowerSeries.X)*P 1:=by
     rw [hsq_lin,P_mul];congr 2;norm_num
   _=1:=P_one_mul
 have hQ0:Q.coeff 0=1:=by
  dsimp only [Q]
  rw [PowerSeries.coeff_zero_eq_constantCoeff,map_mul,map_sub,map_one,map_mul,map_mul,
   PowerSeries.constantCoeff_X,mul_zero,zero_mul,sub_zero,one_mul,
   ← PowerSeries.coeff_zero_eq_constantCoeff,P_coeff_zero]
 have hQn:∀ n,1<=n->Q.coeff n=0:=by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
   intro hn
   have h0:(Q*Q).coeff n=0:=by rw [hQ2,PowerSeries.coeff_one,if_neg (by omega)]
   rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h0
   obtain ⟨k,rfl⟩:∃ k,n=k+1:=⟨n - 1,by omega⟩
   rw [Finset.sum_range_succ,Finset.sum_range_succ'] at h0
   simp only [Nat.sub_self,Nat.sub_zero,hQ0,mul_one,one_mul] at h0
   have hmid:∑ i ∈ range k,Q.coeff (i+1)*Q.coeff (k+1 - (i+1))=0:=by
    apply Finset.sum_eq_zero;intro i hi
    have hi':=Finset.mem_range.mp hi
    rw [ih (i+1) (by omega) (by omega),zero_mul]
   rw [hmid,zero_add] at h0
   linarith
 ext n
 cases n with
 | zero => rw [hQ0,PowerSeries.coeff_one,if_pos rfl]
 | succ n => rw [hQn (n+1) (by omega),PowerSeries.coeff_one,if_neg (Nat.succ_ne_zero n)]
lemma U_ps_zero_coeff_eq_P_half (n:ℕ) :
  (U_ps 0).coeff n=(P (1/2)).coeff n/((n:ℝ)+1):=by
 have h1:(1 - PowerSeries.C 2*PowerSeries.X*U_ps 0) =
   (1 - PowerSeries.C 4*PowerSeries.X)*P (1/2):=by
  have h:=one_sub_two_X_U0_mul_P_half
  calc
   1 - PowerSeries.C 2*PowerSeries.X*U_ps 0
    = (1 - PowerSeries.C 2*PowerSeries.X*U_ps 0)*((1 - PowerSeries.C 4*PowerSeries.X)*P 1):=by
     rw [P_one_mul,mul_one]
   _=(1 - PowerSeries.C 4*PowerSeries.X) *
      ((1 - PowerSeries.C 2*PowerSeries.X*U_ps 0)*P (1/2))*P (1/2):=by
     rw [show P (1:ℝ)=P (1/2)*P (1/2) by rw [P_mul];congr 1;norm_num];ring
   _=(1 - PowerSeries.C 4*PowerSeries.X)*P (1/2):=by rw [h,mul_one]
 have hn:=congrArg (PowerSeries.coeff (n+1)) h1
 rw [map_sub,PowerSeries.coeff_one,if_neg (Nat.succ_ne_zero n),zero_sub,
  mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul] at hn
 rw [sub_mul,one_mul,map_sub,mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul] at hn
 have hstep:(P (1/2)).coeff (n+1) =
   4*((1/2:ℝ)+(n:ℝ))/((n:ℝ)+1)*(P (1/2)).coeff n:=by
  rw [P_coeff,P_coeff,rf_succ,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  push_cast
  have h1:((n:ℝ)+1)≠0:=by positivity
  have h2:(n.factorial:ℝ)≠0:=by positivity
  field_simp [h1,h2]
 rw [hstep] at hn
 have hne:((n:ℝ)+1)≠0:=by positivity
 field_simp [hne] at hn ⊢
 linarith
lemma U_ps_zero_deriv_le :
  CoeffLE (PowerSeries.derivative ℝ (U_ps 0)) (PowerSeries.C 4*P (1/2)):=by
 intro n
 rw [PowerSeries.coeff_derivative,PowerSeries.coeff_C_mul,U_ps_zero_coeff_eq_P_half (n+1)]
 have hstep:(P (1/2)).coeff (n+1) =
   4*((1/2:ℝ)+(n:ℝ))/((n:ℝ)+1)*(P (1/2)).coeff n:=by
  rw [P_coeff,P_coeff,rf_succ,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  push_cast
  have h1:((n:ℝ)+1)≠0:=by positivity
  have h2:(n.factorial:ℝ)≠0:=by positivity
  field_simp [h1,h2]
 rw [hstep]
 have hnn:0<=(P (1/2)).coeff n:=P_nonneg (by norm_num) n
 have h1:((n:ℝ)+1) > 0:=by positivity
 have h2:((n:ℝ)+2) > 0:=by positivity
 have hsimp:(4*(1/2+(n:ℝ))/((n:ℝ)+1)*(P (1/2)).coeff n/((n+1:ℕ)+1)) *
   ((n:ℝ)+1)=(4*(1/2+(n:ℝ))/((n:ℝ)+2))*(P (1/2)).coeff n:=by
  push_cast;field_simp [h1.ne',h2.ne'];ring
 rw [hsimp]
 apply mul_le_mul_of_nonneg_right _ hnn
 rw [div_le_iff₀ h2]
 linarith
lemma U_ps_zero_iter_deriv_le (r:ℕ) (hr:1<=r) :
  CoeffLE ((PowerSeries.derivative ℝ)^[r] (U_ps 0))
   (PowerSeries.C ((4:ℝ)^r*rf (1/2) (r - 1))*P ((r:ℝ) - 1/2)):=by
 obtain ⟨k,rfl⟩:∃ k,r=k+1:=⟨r - 1,by omega⟩
 rw [Function.iterate_succ_apply]
 have h1:=CoeffLE.iter_derivative U_ps_zero_deriv_le k
 rw [iter_deriv_C_mul,P_iter_deriv,← mul_assoc,← map_mul] at h1
 refine h1.trans (CoeffLE.of_eq ?_)
 simp only [Nat.add_sub_cancel]
 congr 2
 ·
  rw [pow_succ'];ring
 ·
  push_cast;ring
lemma U_ps_nonneg (j:ℕ):CoeffNonneg (U_ps j):=fun n => by
 simp only [U_ps,PowerSeries.coeff_mk];exact bPoly_coeff_nonneg (n+j) n
lemma V_ps_nonneg (j:ℕ):CoeffNonneg (V_ps j):=by
 rw [V_ps_eq_sum_deriv]
 exact CoeffNonneg.sum _ _ fun r _ =>
  CoeffNonneg.mul (CoeffNonneg.C (by positivity)) ((U_ps_nonneg _).iter_derivative r)
lemma P_half_sub_one_nonneg:CoeffNonneg (P (1/2) - 1):=fun n => by
 rw [map_sub]
 cases n with
 | zero => rw [P_coeff_zero,PowerSeries.coeff_one,if_pos rfl,sub_self]
 | succ n => rw [PowerSeries.coeff_one,if_neg (Nat.succ_ne_zero n),sub_zero];exact P_nonneg (by norm_num) _
lemma P_half_sub_one_le:CoeffLE (P (1/2) - 1) (P (1/2)):=fun n => by
 rw [map_sub,PowerSeries.coeff_one]
 split_ifs <;> linarith
lemma U_ps_functional (j:ℕ) (hj:1<=j) :
  U_ps j =
   (P (1/2) - 1) *
    (∑ r ∈ Icc 1 j,PowerSeries.C ((r.factorial:ℝ)⁻¹) *
     (PowerSeries.derivative ℝ)^[r] (U_ps (j - r))) +
   PowerSeries.X*P (1/2) *
    (∑ i ∈ Icc 1 (j - 1),V_ps i*V_ps (j - i)):=by
 have hsplit_V:V_ps j=U_ps j +
   ∑ r ∈ Icc 1 j,PowerSeries.C ((r.factorial:ℝ)⁻¹) *
    (PowerSeries.derivative ℝ)^[r] (U_ps (j - r)):=by
  rw [V_ps_eq_sum_deriv,Finset.sum_range_succ']
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,map_one,one_mul,
   Function.iterate_zero_apply,Nat.sub_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_nbij (fun r => r+1) ?_ ?_ ?_ ?_
  ·
   intro r hr;rw [mem_range] at hr;rw [mem_Icc];omega
  ·
   intro r₁ _ r₂ _ h;dsimp only at h;omega
  ·
   intro r hr;simp only [Finset.mem_coe,mem_Icc] at hr
   exact ⟨r - 1,Finset.mem_coe.mpr (mem_range.mpr (by omega)),by dsimp only;omega⟩
  ·
   intro r _;rfl
 have hsplit_U:U_ps j=PowerSeries.C 2*PowerSeries.X*U_ps 0*V_ps j +
   PowerSeries.X*∑ i ∈ Icc 1 (j - 1),V_ps i*V_ps (j - i):=by
  rw [U_ps_succ_eq j hj]
  have hsum:∑ i ∈ range (j+1),V_ps i*V_ps (j - i) =
    PowerSeries.C 2*(U_ps 0*V_ps j)+∑ i ∈ Icc 1 (j - 1),V_ps i*V_ps (j - i):=by
   obtain ⟨k,rfl⟩:∃ k,j=k+1:=⟨j - 1,by omega⟩
   rw [Finset.sum_range_succ,Finset.sum_range_succ']
   simp only [Nat.sub_self,Nat.sub_zero,V_ps_zero,Nat.add_sub_cancel]
   have hmid:∑ i ∈ range k,V_ps (i+1)*V_ps (k+1 - (i+1)) =
     ∑ i ∈ Icc 1 k,V_ps i*V_ps (k+1 - i):=by
    refine Finset.sum_nbij (fun i => i+1) ?_ ?_ ?_ ?_
    ·
     intro i hi;rw [mem_range] at hi;rw [mem_Icc];omega
    ·
     intro i₁ _ i₂ _ h;dsimp only at h;omega
    ·
     intro i hi;simp only [Finset.mem_coe,mem_Icc] at hi
     exact ⟨i - 1,Finset.mem_coe.mpr (mem_range.mpr (by omega)),by dsimp only;omega⟩
    ·
     intro i _;rfl
   rw [hmid]
   have hc2:(PowerSeries.C 2:PowerSeries ℝ)=1+1:=by
    rw [show (2:ℝ)=1+1 by norm_num,map_add,map_one]
   rw [hc2];ring
  rw [hsum];ring
 rw [hsplit_V] at hsplit_U
 have hlin:(1 - PowerSeries.C 2*PowerSeries.X*U_ps 0)*U_ps j =
   (PowerSeries.C 2*PowerSeries.X*U_ps 0) *
    (∑ r ∈ Icc 1 j,PowerSeries.C ((r.factorial:ℝ)⁻¹) *
     (PowerSeries.derivative ℝ)^[r] (U_ps (j - r))) +
   PowerSeries.X*∑ i ∈ Icc 1 (j - 1),V_ps i*V_ps (j - i):=by
  linear_combination hsplit_U
 have hmulP:=congrArg (fun F => P (1/2)*F) hlin
 have hleft:P (1/2)*((1 - PowerSeries.C 2*PowerSeries.X*U_ps 0)*U_ps j)=U_ps j:=by
  rw [← mul_assoc,mul_comm (P (1/2)),one_sub_two_X_U0_mul_P_half,one_mul]
 have h2XU:P (1/2)*(PowerSeries.C 2*PowerSeries.X*U_ps 0)=P (1/2) - 1:=by
  linear_combination -one_sub_two_X_U0_mul_P_half
 rw [hleft,mul_add,← mul_assoc,h2XU,← mul_assoc,mul_comm (P (1/2)) PowerSeries.X] at hmulP
 exact hmulP
private lemma rf_mono_left {a b:ℝ} (ha:0<=a) (hab:a<=b) (n:ℕ):rf a n<=rf b n:=by
 unfold rf
 exact Finset.prod_le_prod (fun i _ => by linarith [Nat.cast_nonneg (α:=ℝ) i])
  (fun i _ => by linarith)
private lemma rf_half_le_fact (n:ℕ):rf (1/2) n<=(n.factorial:ℝ):=by
 induction n with
 | zero => simp [rf_zero]
 | succ n ih =>
  rw [rf_succ,Nat.factorial_succ,Nat.cast_mul]
  have h1:(1/2:ℝ)+(n:ℝ)<=((n+1:ℕ):ℝ):=by push_cast;linarith
  have h2:0<=(1/2:ℝ)+(n:ℝ):=by positivity
  calc
   rf (1/2) n*(1/2+(n:ℝ))
    ≤ (n.factorial:ℝ)*((n+1:ℕ):ℝ):=mul_le_mul ih h1 h2 (by positivity)
   _=((n+1:ℕ):ℝ)*(n.factorial:ℝ):=by ring
private lemma rf_three_half_mul_fact (k r:ℕ) (hk:1<=k) :
  rf ((3*(k:ℝ) - 1)/2) r*((k - 1).factorial:ℝ) ≤
   (2:ℝ)^r*((k+r - 1).factorial:ℝ):=by
 induction r with
 | zero => simp [rf_zero]
 | succ r ih =>
  rw [rf_succ,pow_succ]
  have hlin:(3*(k:ℝ) - 1)/2+(r:ℝ)<=2*((k+r:ℕ):ℝ):=by
   push_cast;linarith [show (1:ℝ)<=(k:ℝ) by exact_mod_cast hk]
  have hfac:((k+(r+1) - 1).factorial:ℝ)=((k+r:ℕ):ℝ)*((k+r - 1).factorial:ℝ):=by
   have:(k+(r+1) - 1).factorial=(k+r)*(k+r - 1).factorial:=by
    rw [show k+(r+1) - 1=(k+r - 1)+1 by omega,Nat.factorial_succ,
     show k+r - 1+1=k+r by omega]
   exact_mod_cast this
  rw [hfac]
  have hnn1:0<=(3*(k:ℝ) - 1)/2+(r:ℝ):=by
   linarith [show (1:ℝ)<=(k:ℝ) by exact_mod_cast hk,Nat.cast_nonneg (α:=ℝ) r]
  calc
   rf ((3*(k:ℝ) - 1)/2) r*((3*(k:ℝ) - 1)/2+(r:ℝ))*((k - 1).factorial:ℝ)
    = (rf ((3*(k:ℝ) - 1)/2) r*((k - 1).factorial:ℝ))*((3*(k:ℝ) - 1)/2+(r:ℝ)):=by ring
   _<=((2:ℝ)^r*((k+r - 1).factorial:ℝ))*(2*((k+r:ℕ):ℝ)) :=
     mul_le_mul ih hlin hnn1 (by positivity)
   _=(2:ℝ)^r*2*(((k+r:ℕ):ℝ)*((k+r - 1).factorial:ℝ)):=by ring
private lemma sum_fact_prod_le (j:ℕ) (hj:2<=j) :
  ∑ i ∈ Icc 1 (j - 1),((i - 1).factorial:ℝ)*((j - i - 1).factorial:ℝ) ≤
   ((j - 1).factorial:ℝ):=by
 suffices hnat:∑ i ∈ Icc 1 (j - 1),(i - 1).factorial*(j - i - 1).factorial<=(j - 1).factorial by
  exact_mod_cast hnat
 match j with
 | 2 => decide
 | 3 => decide
 | m+4 =>
  have hsplit:∑ i ∈ Icc 1 (m+3),(i - 1).factorial*(m+4 - i - 1).factorial =
    (m+2).factorial+(m+2).factorial +
     ∑ i ∈ Icc 2 (m+2),(i - 1).factorial*(m+3 - i).factorial:=by
   have h1:Icc 1 (m+3)=insert 1 (insert (m+3) (Icc 2 (m+2))):=by
    ext x;simp only [mem_Icc,mem_insert];omega
   rw [h1,Finset.sum_insert (by simp),Finset.sum_insert (by simp)]
   simp only [Nat.sub_self,Nat.factorial_zero,one_mul,mul_one,
    show m+4 - 1 - 1=m+2 by omega,show m+3 - 1=m+2 by omega,
    show m+4 - (m+3) - 1=0 by omega]
   have hcongr:∑ i ∈ Icc 2 (m+2),(i - 1).factorial*(m+4 - i - 1).factorial =
     ∑ i ∈ Icc 2 (m+2),(i - 1).factorial*(m+3 - i).factorial:=by
    apply Finset.sum_congr rfl;intro i _;congr 2;omega
   rw [hcongr];ring
  have hmid_le:∀ i ∈ Icc 2 (m+2),
    (i - 1).factorial*(m+3 - i).factorial<=(m+1).factorial:=by
   intro i hi
   rw [mem_Icc] at hi
   have hfac_prod:∀ a b:ℕ,1<=a->1<=b->a.factorial*b.factorial<=(a+b - 1).factorial:=by
    intro a b ha hb
    obtain ⟨a',rfl⟩:∃ a',a=a'+1:=⟨a - 1,by omega⟩
    induction a' with
    | zero => simp
    | succ a' ih =>
     rw [Nat.factorial_succ (a'+1),mul_assoc]
     have h1:(a'+1).factorial*b.factorial<=(a'+1+b - 1).factorial:=ih (by omega)
     have h2:a'+1+1<=a'+1+b:=by omega
     have h3:(a'+1+1+b - 1).factorial=(a'+1+b)*(a'+1+b - 1).factorial:=by
      rw [show a'+1+1+b - 1=(a'+1+b - 1)+1 by omega,Nat.factorial_succ,
       show a'+1+b - 1+1=a'+1+b by omega]
     rw [h3]
     exact Nat.mul_le_mul h2 h1
   have:=hfac_prod (i - 1) (m+3 - i) (by omega) (by omega)
   rwa [show i - 1+(m+3 - i) - 1=m+1 by omega] at this
  have hsum_mid:∑ i ∈ Icc 2 (m+2),(i - 1).factorial*(m+3 - i).factorial ≤
    (m+2).factorial:=by
   calc
    ∑ i ∈ Icc 2 (m+2),(i - 1).factorial*(m+3 - i).factorial
     ≤ ∑ _i ∈ Icc 2 (m+2),(m+1).factorial:=Finset.sum_le_sum hmid_le
    _=(m+1)*(m+1).factorial:=by
      rw [Finset.sum_const,Nat.card_Icc,show m+2+1 - 2=m+1 by omega];rfl
    _<=(m+2)*(m+1).factorial:=Nat.mul_le_mul_right _ (by omega)
    _=(m+2).factorial:=(Nat.factorial_succ (m+1)).symm
  have hfac3:(m+3).factorial=(m+3)*(m+2).factorial:=Nat.factorial_succ (m+2)
  rw [show m+4 - 1=m+3 by omega,hsplit,hfac3]
  nlinarith
private lemma sum_pow_eight_div_hundred_ge2 (k:ℕ) :
  ∑ r ∈ Icc 2 k,((8/100:ℝ)^r/(r.factorial:ℝ))<=1/100:=by
 have h1:∑ r ∈ Icc 2 k,((8/100:ℝ)^r/(r.factorial:ℝ)) ≤
   ∑ r ∈ Icc 2 k,(8/100:ℝ)^r:=by
  apply Finset.sum_le_sum;intro r _
  exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos r)
 refine h1.trans ?_
 by_cases hk:k < 2
 ·
  rw [Finset.Icc_eq_empty (by omega),Finset.sum_empty];norm_num
 ·
  have hgeom:∑ r ∈ Icc 2 k,(8/100:ℝ)^r =
    (8/100:ℝ)^2*∑ j ∈ range (k - 1),(8/100:ℝ)^j:=by
   rw [Finset.mul_sum]
   refine Finset.sum_nbij (fun r => r - 2) ?_ ?_ ?_ ?_
   ·
    intro r hr;rw [mem_Icc] at hr;rw [mem_range];omega
   ·
    intro r₁ hr₁ r₂ hr₂ h;simp only [Finset.mem_coe,mem_Icc] at hr₁ hr₂;dsimp only at h;omega
   ·
    intro j hj;simp only [Finset.mem_coe,mem_range] at hj
    exact ⟨j+2,Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega,by omega⟩),by dsimp only;omega⟩
   ·
    intro r hr;rw [mem_Icc] at hr;rw [← pow_add,show 2+(r - 2)=r by omega]
  rw [hgeom,geom_sum_eq (by norm_num:(8/100:ℝ)≠1)]
  have hnn:0<=(8/100:ℝ)^(k - 1):=by positivity
  have hden:(8/100:ℝ) - 1 = -(92/100):=by norm_num
  rw [hden]
  linarith
private lemma sum_pow_eight_div_hundred_ge1 (k:ℕ) :
  ∑ r ∈ Icc 1 k,((8/100:ℝ)^r/(r.factorial:ℝ))<=1/10:=by
 have h1:∑ r ∈ Icc 1 k,((8/100:ℝ)^r/(r.factorial:ℝ)) ≤
   ∑ r ∈ Icc 1 k,(8/100:ℝ)^r:=by
  apply Finset.sum_le_sum;intro r _
  exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos r)
 refine h1.trans ?_
 by_cases hk:k < 1
 ·
  rw [Finset.Icc_eq_empty (by omega),Finset.sum_empty];norm_num
 ·
  have hgeom:∑ r ∈ Icc 1 k,(8/100:ℝ)^r =
    (8/100:ℝ)*∑ j ∈ range k,(8/100:ℝ)^j:=by
   rw [Finset.mul_sum]
   refine Finset.sum_nbij (fun r => r - 1) ?_ ?_ ?_ ?_
   ·
    intro r hr;rw [mem_Icc] at hr;rw [mem_range];omega
   ·
    intro r₁ hr₁ r₂ hr₂ h;simp only [Finset.mem_coe,mem_Icc] at hr₁ hr₂;dsimp only at h;omega
   ·
    intro j hj;simp only [Finset.mem_coe,mem_range] at hj
    exact ⟨j+1,Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega,by omega⟩),by dsimp only;omega⟩
   ·
    intro r hr;rw [mem_Icc] at hr;rw [← pow_succ',show r - 1+1=r by omega]
  rw [hgeom,geom_sum_eq (by norm_num:(8/100:ℝ)≠1)]
  have hnn:0<=(8/100:ℝ)^k:=by positivity
  have hden:(8/100:ℝ) - 1 = -(92/100):=by norm_num
  rw [hden]
  linarith
private lemma coeff_A_le_three_twentyfifth (m:ℕ) (hm:1<=m) :
  (2:ℝ)^(m+1)*A m<=(3/25:ℝ)*(100:ℝ)^m*((m - 1).factorial:ℝ):=by
 have hcr:=A_le_crude m hm
 have h6:(2:ℝ)^(m+1)*(3:ℝ)^m=2*(6:ℝ)^m:=by
  rw [pow_succ',mul_assoc,← mul_pow];norm_num
 have h6100:(6:ℝ)^m<=(6/100:ℝ)*(100:ℝ)^m:=by
  have hm_eq:m=(m - 1)+1:=by omega
  rw [hm_eq,pow_succ',pow_succ']
  have hle:(6:ℝ)^(m - 1)<=(100:ℝ)^(m - 1):=pow_le_pow_left₀ (by norm_num) (by norm_num) _
  nlinarith
 calc
  (2:ℝ)^(m+1)*A m
   ≤ (2:ℝ)^(m+1)*((3:ℝ)^m*((m - 1).factorial:ℝ)) :=
    mul_le_mul_of_nonneg_left hcr (by positivity)
  _=2*(6:ℝ)^m*((m - 1).factorial:ℝ):=by rw [← mul_assoc,h6]
  _<=2*((6/100:ℝ)*(100:ℝ)^m)*((m - 1).factorial:ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6100 (by norm_num)) (by positivity)
  _=(3/25:ℝ)*(100:ℝ)^m*((m - 1).factorial:ℝ):=by ring
private lemma four_pow_div_fact_le (j:ℕ) (hj:2<=j) :
  (4:ℝ)^j/(j.factorial:ℝ)<=(8/10000:ℝ)*(100:ℝ)^j:=by
 have hj_eq:j=(j - 2)+2:=by omega
 have hfj:(2:ℝ)<=(j.factorial:ℝ):=by
  have hnat:2<=j.factorial:=by
   rw [hj_eq,Nat.factorial_succ,Nat.factorial_succ]
   have h1:1<=(j - 2).factorial:=Nat.factorial_pos (j - 2)
   calc
    2=2*(1*1):=by norm_num
    _<=(j - 2+1+1)*((j - 2+1)*(j - 2).factorial) :=
     Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) h1)
  exact_mod_cast hnat
 have hle1:(4:ℝ)^j/(j.factorial:ℝ)<=(4:ℝ)^j/2 :=
  div_le_div_of_nonneg_left (by positivity) (by norm_num) hfj
 refine hle1.trans ?_
 rw [hj_eq,pow_add,pow_add]
 have hle2:(4:ℝ)^(j - 2)<=(100:ℝ)^(j - 2):=pow_le_pow_left₀ (by norm_num) (by norm_num) _
 nlinarith
set_option maxHeartbeats 800000 in
theorem U_V_ps_le (j:ℕ) (hj:1<=j) :
  CoeffLE (U_ps j)
   (PowerSeries.C ((2:ℝ)^(j+1)*A j)*P ((3*(j:ℝ) - 1)/2) +
    PowerSeries.C ((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ))*P ((3*(j:ℝ) - 2)/2)) ∧
  CoeffLE (V_ps j)
   (PowerSeries.C ((2:ℝ)^(j+1)*A j)*P ((3*(j:ℝ) - 1)/2) +
    PowerSeries.C ((2/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ))*P ((3*(j:ℝ) - 2)/2)):=by
 induction j using Nat.strong_induction_on with
 | h j ih =>
  have hV_from_U :
    CoeffLE (U_ps j)
     (PowerSeries.C ((2:ℝ)^(j+1)*A j)*P ((3*(j:ℝ) - 1)/2) +
      PowerSeries.C ((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ))*P ((3*(j:ℝ) - 2)/2)) →
    CoeffLE (V_ps j)
     (PowerSeries.C ((2:ℝ)^(j+1)*A j)*P ((3*(j:ℝ) - 1)/2) +
      PowerSeries.C ((2/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ))*P ((3*(j:ℝ) - 2)/2)):=by
   intro hU
   have hVeq:V_ps j=U_ps j +
     ∑ r ∈ Icc 1 j,PowerSeries.C ((r.factorial:ℝ)⁻¹) *
      (PowerSeries.derivative ℝ)^[r] (U_ps (j - r)):=by
    rw [V_ps_eq_sum_deriv,Finset.sum_range_succ']
    simp only [Nat.factorial_zero,Nat.cast_one,inv_one,map_one,one_mul,
     Function.iterate_zero_apply,Nat.sub_zero]
    rw [add_comm];congr 1
    refine Finset.sum_nbij (fun r => r+1) ?_ ?_ ?_ ?_
    ·
     intro r hr;rw [mem_range] at hr;rw [mem_Icc];omega
    ·
     intro r₁ _ r₂ _ h;dsimp only at h;omega
    ·
     intro r hr;simp only [Finset.mem_coe,mem_Icc] at hr
     exact ⟨r - 1,Finset.mem_coe.mpr (mem_range.mpr (by omega)),by dsimp only;omega⟩
    ·
     intro r _;rfl
   rw [hVeq]
   have htail:CoeffLE (∑ r ∈ Icc 1 j,PowerSeries.C ((r.factorial:ℝ)⁻¹) *
      (PowerSeries.derivative ℝ)^[r] (U_ps (j - r)))
     (PowerSeries.C ((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ))*P ((3*(j:ℝ) - 2)/2)):=by
    have hsplit:∑ r ∈ Icc 1 j,PowerSeries.C ((r.factorial:ℝ)⁻¹) *
       (PowerSeries.derivative ℝ)^[r] (U_ps (j - r)) =
      PowerSeries.C ((j.factorial:ℝ)⁻¹)*(PowerSeries.derivative ℝ)^[j] (U_ps 0) +
      ∑ r ∈ Icc 1 (j - 1),PowerSeries.C ((r.factorial:ℝ)⁻¹) *
       (PowerSeries.derivative ℝ)^[r] (U_ps (j - r)):=by
     have h1:Icc 1 j=insert j (Icc 1 (j - 1)):=by
      ext x;simp only [mem_Icc,mem_insert];omega
     rw [h1,Finset.sum_insert (by simp;omega),Nat.sub_self]
    rw [hsplit]
    have h0_bd:CoeffLE (PowerSeries.C ((j.factorial:ℝ)⁻¹)*(PowerSeries.derivative ℝ)^[j] (U_ps 0))
      (PowerSeries.C ((4:ℝ)^j*((j - 1).factorial:ℝ)/(j.factorial:ℝ)) *
       P ((3*(j:ℝ) - 2)/2)):=by
     refine (CoeffLE.C_mul _ (by positivity) (U_ps_zero_iter_deriv_le j hj)).trans ?_
     rw [← mul_assoc,← map_mul]
     have hpm:CoeffLE (P ((j:ℝ) - 1/2)) (P ((3*(j:ℝ) - 2)/2)) :=
      P_mono (by linarith [show (1:ℝ)<=(j:ℝ) by exact_mod_cast hj])
       (by linarith [show (1:ℝ)<=(j:ℝ) by exact_mod_cast hj])
     have hrf0:0<=rf (1/2) (j - 1):=rf_nonneg (by norm_num) (j - 1)
     refine (CoeffLE.C_mul _ (by positivity) hpm).trans ?_
     apply CoeffLE.C_mono _ (P_nonneg (by linarith [show (1:ℝ)<=(j:ℝ) by exact_mod_cast hj]))
     rw [div_eq_mul_inv,mul_comm ((j.factorial:ℝ)⁻¹)]
     have hrf:=rf_half_le_fact (j - 1)
     have h1:(4:ℝ)^j*rf (1/2) (j - 1)<=(4:ℝ)^j*((j - 1).factorial:ℝ) :=
      mul_le_mul_of_nonneg_left hrf (by positivity)
     exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hrest_bd:CoeffLE (∑ r ∈ Icc 1 (j - 1),PowerSeries.C ((r.factorial:ℝ)⁻¹) *
       (PowerSeries.derivative ℝ)^[r] (U_ps (j - r)))
      (PowerSeries.C ((4/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ) *
       ∑ r ∈ Icc 1 (j - 1),((8/100:ℝ)^r/(r.factorial:ℝ))) *
       P ((3*(j:ℝ) - 2)/2)):=by
     rw [Finset.mul_sum,map_sum,Finset.sum_mul]
     apply CoeffLE.sum;intro r hr
     rw [mem_Icc] at hr
     set k:=j - r
     have hk1:1<=k:=by omega
     have hkj:k < j:=by omega
     have hUk:=(ih k hkj hk1).1
     have hd:=CoeffLE.iter_derivative hUk r
     rw [iter_deriv_add,iter_deriv_C_mul,iter_deriv_C_mul,P_iter_deriv,P_iter_deriv] at hd
     refine (CoeffLE.C_mul _ (by positivity) hd).trans ?_
     have hkr:(k:ℝ)+(r:ℝ)=(j:ℝ):=by exact_mod_cast (by omega:k+r=j)
     have hr1:(1:ℝ)<=(r:ℝ):=by exact_mod_cast hr.1
     have hk1r:(1:ℝ)<=(k:ℝ):=by exact_mod_cast hk1
     have hpm1:CoeffLE (P ((3*(k:ℝ) - 1)/2+(r:ℝ))) (P ((3*(j:ℝ) - 2)/2)) :=
      P_mono (by linarith) (by linarith)
     have hpm2:CoeffLE (P ((3*(k:ℝ) - 2)/2+(r:ℝ))) (P ((3*(j:ℝ) - 2)/2)) :=
      P_mono (by linarith) (by linarith)
     have hrf1_nn:0<=rf ((3*(k:ℝ) - 1)/2) r:=rf_nonneg (by linarith) r
     have hrf2_nn:0<=rf ((3*(k:ℝ) - 2)/2) r:=rf_nonneg (by linarith) r
     have hAk_nn:0<=A k:=A_nonneg k
     have hcombine:CoeffLE
       (PowerSeries.C ((r.factorial:ℝ)⁻¹) *
        (PowerSeries.C ((2:ℝ)^(k+1)*A k) *
         (PowerSeries.C ((4:ℝ)^r*rf ((3*(k:ℝ) - 1)/2) r) *
          P ((3*(k:ℝ) - 1)/2+(r:ℝ))) +
         PowerSeries.C ((1/25:ℝ)*(100:ℝ)^k*((k - 1).factorial:ℝ)) *
         (PowerSeries.C ((4:ℝ)^r*rf ((3*(k:ℝ) - 2)/2) r) *
          P ((3*(k:ℝ) - 2)/2+(r:ℝ)))))
       (PowerSeries.C ((r.factorial:ℝ)⁻¹ *
        ((2:ℝ)^(k+1)*A k*((4:ℝ)^r*rf ((3*(k:ℝ) - 1)/2) r) +
         (1/25:ℝ)*(100:ℝ)^k*((k - 1).factorial:ℝ) *
          ((4:ℝ)^r*rf ((3*(k:ℝ) - 2)/2) r))) *
        P ((3*(j:ℝ) - 2)/2)):=by
      have h1:=CoeffLE.C_mul ((2:ℝ)^(k+1)*A k*((4:ℝ)^r*rf ((3*(k:ℝ) - 1)/2) r))
       (by positivity) hpm1
      have h2:=CoeffLE.C_mul ((1/25:ℝ)*(100:ℝ)^k*((k - 1).factorial:ℝ) *
       ((4:ℝ)^r*rf ((3*(k:ℝ) - 2)/2) r)) (by positivity) hpm2
      have h1':CoeffLE (PowerSeries.C ((2:ℝ)^(k+1)*A k) *
        (PowerSeries.C ((4:ℝ)^r*rf ((3*(k:ℝ) - 1)/2) r) *
         P ((3*(k:ℝ) - 1)/2+(r:ℝ))))
        (PowerSeries.C ((2:ℝ)^(k+1)*A k*((4:ℝ)^r*rf ((3*(k:ℝ) - 1)/2) r)) *
         P ((3*(j:ℝ) - 2)/2)):=by
       rw [← mul_assoc,← map_mul];exact h1
      have h2':CoeffLE (PowerSeries.C ((1/25:ℝ)*(100:ℝ)^k*((k - 1).factorial:ℝ)) *
        (PowerSeries.C ((4:ℝ)^r*rf ((3*(k:ℝ) - 2)/2) r) *
         P ((3*(k:ℝ) - 2)/2+(r:ℝ))))
        (PowerSeries.C ((1/25:ℝ)*(100:ℝ)^k*((k - 1).factorial:ℝ) *
         ((4:ℝ)^r*rf ((3*(k:ℝ) - 2)/2) r))*P ((3*(j:ℝ) - 2)/2)):=by
       rw [← mul_assoc,← map_mul];exact h2
      refine (CoeffLE.C_mul _ (by positivity) (h1'.add h2')).trans (CoeffLE.of_eq ?_)
      rw [← add_mul,← map_add,← mul_assoc,← map_mul]
     refine hcombine.trans ?_
     apply CoeffLE.C_mono _ (P_nonneg (by linarith [show (1:ℝ)<=(j:ℝ) by exact_mod_cast hj]))
     have hAk:=coeff_A_le_three_twentyfifth k hk1
     have hrf_le:rf ((3*(k:ℝ) - 2)/2) r<=rf ((3*(k:ℝ) - 1)/2) r :=
      rf_mono_left (by linarith) (by linarith) r
     have hrf_fac:=rf_three_half_mul_fact k r hk1
     rw [show k+r=j by omega] at hrf_fac
     have hpowj:(100:ℝ)^k*(100:ℝ)^r=(100:ℝ)^j:=by
      rw [← pow_add,show k+r=j by omega]
     have hcomb1:(2:ℝ)^(k+1)*A k*((4:ℝ)^r*rf ((3*(k:ℝ) - 1)/2) r) +
       (1/25:ℝ)*(100:ℝ)^k*((k - 1).factorial:ℝ) *
        ((4:ℝ)^r*rf ((3*(k:ℝ) - 2)/2) r) ≤
       (4/25:ℝ)*(100:ℝ)^k*(4:ℝ)^r *
        (rf ((3*(k:ℝ) - 1)/2) r*((k - 1).factorial:ℝ)):=by
      have ha:=mul_le_mul_of_nonneg_right hAk (mul_nonneg (by positivity:(0:ℝ)<=(4:ℝ)^r) hrf1_nn)
      have hb:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrf_le (by positivity:(0:ℝ)<=(4:ℝ)^r))
       (by positivity:(0:ℝ)<=(1/25:ℝ)*(100:ℝ)^k*((k - 1).factorial:ℝ))
      linarith
     have hcomb2:(4/25:ℝ)*(100:ℝ)^k*(4:ℝ)^r *
       (rf ((3*(k:ℝ) - 1)/2) r*((k - 1).factorial:ℝ)) ≤
       (4/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ)*(8/100:ℝ)^r:=by
      calc
       (4/25:ℝ)*(100:ℝ)^k*(4:ℝ)^r *
         (rf ((3*(k:ℝ) - 1)/2) r*((k - 1).factorial:ℝ))
        ≤ (4/25:ℝ)*(100:ℝ)^k*(4:ℝ)^r *
         ((2:ℝ)^r*((j - 1).factorial:ℝ)) :=
         mul_le_mul_of_nonneg_left hrf_fac (by positivity)
       _=(4/25:ℝ)*((100:ℝ)^k*(100:ℝ)^r)*((j - 1).factorial:ℝ) *
         ((4:ℝ)^r*(2:ℝ)^r/(100:ℝ)^r):=by
         have:(100:ℝ)^r≠0:=by positivity
         field_simp [this]
       _=(4/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ)*(8/100:ℝ)^r:=by
         rw [hpowj,← mul_pow,← div_pow];norm_num
     have htot:=hcomb1.trans hcomb2
     have hdiv:=mul_le_mul_of_nonneg_left htot (by positivity:(0:ℝ)<=(r.factorial:ℝ)⁻¹)
     refine hdiv.trans (le_of_eq ?_);ring
    refine (h0_bd.add hrest_bd).trans ?_
    rw [← add_mul,← map_add]
    apply CoeffLE.C_mono _ (P_nonneg (by linarith [show (1:ℝ)<=(j:ℝ) by exact_mod_cast hj]))
    rcases eq_or_lt_of_le hj with rfl | hj2
    ·
     simp;norm_num
    ·
     have hterm0':(4:ℝ)^j*((j - 1).factorial:ℝ)/(j.factorial:ℝ) ≤
       (8/10000:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ):=by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (four_pow_div_fact_le j hj2) (by positivity)
     have hterm1:(4/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ) *
       ∑ r ∈ Icc 1 (j - 1),((8/100:ℝ)^r/(r.factorial:ℝ)) ≤
       (4/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ)*(1/10:ℝ) :=
      mul_le_mul_of_nonneg_left (sum_pow_eight_div_hundred_ge1 (j - 1)) (by positivity)
     have hpos:0<=(100:ℝ)^j*((j - 1).factorial:ℝ):=by positivity
     linarith
   refine (hU.add htail).trans (CoeffLE.of_eq ?_)
   rw [add_assoc,← add_mul,← map_add]
   congr 3;ring
  suffices hU:CoeffLE (U_ps j)
    (PowerSeries.C ((2:ℝ)^(j+1)*A j)*P ((3*(j:ℝ) - 1)/2) +
     PowerSeries.C ((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ))*P ((3*(j:ℝ) - 2)/2)) from
   ⟨hU,hV_from_U hU⟩
  rcases eq_or_lt_of_le hj with rfl | hj2
  ·
   rw [U_ps_functional 1 le_rfl]
   simp only [Nat.sub_self,Finset.Icc_eq_empty (show ¬(1<=0) by omega),Finset.sum_empty,
    mul_zero,add_zero,Finset.Icc_self,Finset.sum_singleton,Nat.factorial_one,Nat.cast_one,
    inv_one,map_one,one_mul,Function.iterate_one]
   have h1:CoeffLE ((P (1/2) - 1)*PowerSeries.derivative ℝ (U_ps 0))
     (P (1/2)*(PowerSeries.C 4*P (1/2))) :=
    CoeffLE.mul P_half_sub_one_le U_ps_zero_deriv_le P_half_sub_one_nonneg
     (CoeffNonneg.mul (CoeffNonneg.C (by norm_num)) (P_nonneg (by norm_num)))
   refine h1.trans ?_
   rw [mul_left_comm,P_mul,show (1/2:ℝ)+1/2=1 by norm_num]
   intro n
   simp only [map_add,PowerSeries.coeff_C_mul,Nat.cast_one,Nat.factorial_zero,
    pow_one,A]
   have hnn:0<=(P ((3*1 - 2)/2)).coeff n:=P_nonneg (by norm_num) n
   norm_num at hnn ⊢
   linarith
  ·
   rw [U_ps_functional j hj]
   have hsplit_r:∑ r ∈ Icc 1 j,PowerSeries.C ((r.factorial:ℝ)⁻¹) *
      (PowerSeries.derivative ℝ)^[r] (U_ps (j - r)) =
     PowerSeries.derivative ℝ (U_ps (j - 1)) +
     (∑ r ∈ Icc 2 (j - 1),PowerSeries.C ((r.factorial:ℝ)⁻¹) *
      (PowerSeries.derivative ℝ)^[r] (U_ps (j - r))) +
     PowerSeries.C ((j.factorial:ℝ)⁻¹)*(PowerSeries.derivative ℝ)^[j] (U_ps 0):=by
    have h1:Icc 1 j=insert 1 (insert j (Icc 2 (j - 1))):=by
     ext x;simp only [mem_Icc,mem_insert];omega
    rw [h1,Finset.sum_insert (by simp only [mem_insert,mem_Icc];omega),
     Finset.sum_insert (by simp only [mem_Icc];omega)]
    simp only [Nat.factorial_one,Nat.cast_one,inv_one,map_one,one_mul,
     Function.iterate_one,Nat.sub_self]
    ring
   rw [hsplit_r]
   have hnn_s1:CoeffNonneg (PowerSeries.derivative ℝ (U_ps (j - 1)) +
     (∑ r ∈ Icc 2 (j - 1),PowerSeries.C ((r.factorial:ℝ)⁻¹) *
      (PowerSeries.derivative ℝ)^[r] (U_ps (j - r))) +
     PowerSeries.C ((j.factorial:ℝ)⁻¹)*(PowerSeries.derivative ℝ)^[j] (U_ps 0)):=by
    refine ((U_ps_nonneg _).derivative.add ?_).add
     (CoeffNonneg.mul (CoeffNonneg.C (by positivity)) ((U_ps_nonneg 0).iter_derivative j))
    exact CoeffNonneg.sum _ _ fun r _ =>
     CoeffNonneg.mul (CoeffNonneg.C (by positivity)) ((U_ps_nonneg _).iter_derivative r)
   have hdrop_one:CoeffLE ((P (1/2) - 1) *
     (PowerSeries.derivative ℝ (U_ps (j - 1)) +
      (∑ r ∈ Icc 2 (j - 1),PowerSeries.C ((r.factorial:ℝ)⁻¹) *
       (PowerSeries.derivative ℝ)^[r] (U_ps (j - r))) +
      PowerSeries.C ((j.factorial:ℝ)⁻¹)*(PowerSeries.derivative ℝ)^[j] (U_ps 0)))
     (P (1/2)*PowerSeries.derivative ℝ (U_ps (j - 1)) +
      P (1/2)*(∑ r ∈ Icc 2 (j - 1),PowerSeries.C ((r.factorial:ℝ)⁻¹) *
       (PowerSeries.derivative ℝ)^[r] (U_ps (j - r))) +
      P (1/2)*(PowerSeries.C ((j.factorial:ℝ)⁻¹)*(PowerSeries.derivative ℝ)^[j] (U_ps 0))):=by
    have:=CoeffLE.mul_right hnn_s1 P_half_sub_one_le
    refine this.trans (CoeffLE.of_eq ?_);ring
   have hP1:CoeffLE (P (1/2)*PowerSeries.derivative ℝ (U_ps (j - 1)))
     (PowerSeries.C ((2:ℝ)^(j+1)*((3*(j:ℝ) - 4)*A (j - 1))) *
      P ((3*(j:ℝ) - 1)/2) +
      PowerSeries.C ((6/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ))) *
      P ((3*(j:ℝ) - 2)/2)):=by
    have hd:=CoeffLE.derivative (ih (j - 1) (by omega) (by omega)).1
    rw [map_add,deriv_C_mul,deriv_C_mul,P_deriv,P_deriv] at hd
    refine (CoeffLE.mul_left (P_nonneg (by norm_num)) hd).trans ?_
    rw [mul_add]
    have hj1:((j - 1:ℕ):ℝ)=(j:ℝ) - 1:=by
     rw [Nat.cast_sub (by omega:1<=j)];simp
    have ha:P (1/2)*(PowerSeries.C ((2:ℝ)^(j - 1+1)*A (j - 1)) *
      (PowerSeries.C (4*((3*((j - 1:ℕ):ℝ) - 1)/2)) *
       P ((3*((j - 1:ℕ):ℝ) - 1)/2+1))) =
      PowerSeries.C ((2:ℝ)^(j+1)*((3*(j:ℝ) - 4)*A (j - 1))) *
       P ((3*(j:ℝ) - 1)/2):=by
     have hmulP:P (1/2)*P ((3*((j - 1:ℕ):ℝ) - 1)/2+1) =
       P ((3*(j:ℝ) - 1)/2):=by
      rw [P_mul,hj1];congr 1;ring
     have hpow:(2:ℝ)^(j - 1+1)=(2:ℝ)^j:=by congr 1;omega
     calc
      P (1/2)*(PowerSeries.C ((2:ℝ)^(j - 1+1)*A (j - 1)) *
        (PowerSeries.C (4*((3*((j - 1:ℕ):ℝ) - 1)/2)) *
         P ((3*((j - 1:ℕ):ℝ) - 1)/2+1)))
       = PowerSeries.C (((2:ℝ)^(j - 1+1)*A (j - 1)) *
         (4*((3*((j - 1:ℕ):ℝ) - 1)/2))) *
        (P (1/2)*P ((3*((j - 1:ℕ):ℝ) - 1)/2+1)):=by
        simp only [map_mul];ring
      _=PowerSeries.C ((2:ℝ)^(j+1)*((3*(j:ℝ) - 4)*A (j - 1))) *
        P ((3*(j:ℝ) - 1)/2):=by
        rw [hmulP,hpow,hj1,pow_succ];congr 2;ring
    have hb:CoeffLE (P (1/2) *
      (PowerSeries.C ((1/25:ℝ)*(100:ℝ)^(j - 1)*((j - 1 - 1).factorial:ℝ)) *
       (PowerSeries.C (4*((3*((j - 1:ℕ):ℝ) - 2)/2)) *
        P ((3*((j - 1:ℕ):ℝ) - 2)/2+1))))
      (PowerSeries.C ((6/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ))) *
       P ((3*(j:ℝ) - 2)/2)):=by
     have hmulP:P (1/2)*P ((3*((j - 1:ℕ):ℝ) - 2)/2+1) =
       P ((3*(j:ℝ) - 2)/2):=by
      rw [P_mul,hj1];congr 1;ring
     have heq:P (1/2) *
       (PowerSeries.C ((1/25:ℝ)*(100:ℝ)^(j - 1)*((j - 1 - 1).factorial:ℝ)) *
        (PowerSeries.C (4*((3*((j - 1:ℕ):ℝ) - 2)/2)) *
         P ((3*((j - 1:ℕ):ℝ) - 2)/2+1))) =
       PowerSeries.C ((1/25:ℝ)*(100:ℝ)^(j - 1)*((j - 2).factorial:ℝ) *
        (2*(3*(j:ℝ) - 5)))*P ((3*(j:ℝ) - 2)/2):=by
      calc
       _=PowerSeries.C (((1/25:ℝ)*(100:ℝ)^(j - 1)*((j - 1 - 1).factorial:ℝ)) *
          (4*((3*((j - 1:ℕ):ℝ) - 2)/2))) *
          (P (1/2)*P ((3*((j - 1:ℕ):ℝ) - 2)/2+1)):=by
          simp only [map_mul];ring
       _=_:=by rw [hmulP,hj1,show j - 1 - 1=j - 2 by omega];congr 2;ring
     rw [heq]
     apply CoeffLE.C_mono _ (P_nonneg (by linarith [show (2:ℝ)<=(j:ℝ) by exact_mod_cast hj2]))
     have hpow100:(100:ℝ)^j=100*(100:ℝ)^(j - 1):=by
      rw [show j=(j - 1)+1 by omega,pow_succ'];simp
     have hfac1:((j - 1).factorial:ℝ)=((j:ℝ) - 1)*((j - 2).factorial:ℝ):=by
      have:(j - 1).factorial=(j - 1)*(j - 2).factorial:=by
       rw [show j - 1=(j - 2)+1 by omega,Nat.factorial_succ,show j - 2+1=j - 1 by omega]
      rw [← hj1];exact_mod_cast this
     rw [hpow100,hfac1]
     have hnn:0<=(1/25:ℝ)*(100:ℝ)^(j - 1)*((j - 2).factorial:ℝ):=by positivity
     nlinarith [show (2:ℝ)<=(j:ℝ) by exact_mod_cast hj2]
    rw [ha];exact (CoeffLE.refl _).add hb
   have hP2:CoeffLE (P (1/2)*∑ r ∈ Icc 2 (j - 1),PowerSeries.C ((r.factorial:ℝ)⁻¹) *
      (PowerSeries.derivative ℝ)^[r] (U_ps (j - r)))
     (PowerSeries.C ((4/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ))) *
      P ((3*(j:ℝ) - 2)/2)):=by
    rw [Finset.mul_sum]
    have hstep:CoeffLE (∑ r ∈ Icc 2 (j - 1),P (1/2) *
       (PowerSeries.C ((r.factorial:ℝ)⁻¹)*(PowerSeries.derivative ℝ)^[r] (U_ps (j - r))))
      (PowerSeries.C ((4/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ) *
       ∑ r ∈ Icc 2 (j - 1),((8/100:ℝ)^r/(r.factorial:ℝ))) *
       P ((3*(j:ℝ) - 2)/2)):=by
     rw [Finset.mul_sum,map_sum,Finset.sum_mul]
     apply CoeffLE.sum;intro r hr
     rw [mem_Icc] at hr
     set k:=j - r
     have hk1:1<=k:=by omega
     have hkj:k < j:=by omega
     have hd:=CoeffLE.iter_derivative (ih k hkj hk1).1 r
     rw [iter_deriv_add,iter_deriv_C_mul,iter_deriv_C_mul,P_iter_deriv,P_iter_deriv] at hd
     refine (CoeffLE.mul_left (P_nonneg (by norm_num)) (CoeffLE.C_mul _ (by positivity) hd)).trans ?_
     have hkr:(k:ℝ)+(r:ℝ)=(j:ℝ):=by exact_mod_cast (by omega:k+r=j)
     have hr2:(2:ℝ)<=(r:ℝ):=by exact_mod_cast hr.1
     have hk1r:(1:ℝ)<=(k:ℝ):=by exact_mod_cast hk1
     have hpm1:CoeffLE (P (1/2+((3*(k:ℝ) - 1)/2+(r:ℝ)))) (P ((3*(j:ℝ) - 2)/2)) :=
      P_mono (by linarith) (by linarith)
     have hpm2:CoeffLE (P (1/2+((3*(k:ℝ) - 2)/2+(r:ℝ)))) (P ((3*(j:ℝ) - 2)/2)) :=
      P_mono (by linarith) (by linarith)
     have hrearr:P (1/2)*(PowerSeries.C ((r.factorial:ℝ)⁻¹) *
       (PowerSeries.C ((2:ℝ)^(k+1)*A k) *
        (PowerSeries.C ((4:ℝ)^r*rf ((3*(k:ℝ) - 1)/2) r) *
         P ((3*(k:ℝ) - 1)/2+(r:ℝ))) +
        PowerSeries.C ((1/25:ℝ)*(100:ℝ)^k*((k - 1).factorial:ℝ)) *
        (PowerSeries.C ((4:ℝ)^r*rf ((3*(k:ℝ) - 2)/2) r) *
         P ((3*(k:ℝ) - 2)/2+(r:ℝ))))) =
       PowerSeries.C ((r.factorial:ℝ)⁻¹*((2:ℝ)^(k+1)*A k*((4:ℝ)^r*rf ((3*(k:ℝ) - 1)/2) r))) *
        P (1/2+((3*(k:ℝ) - 1)/2+(r:ℝ))) +
       PowerSeries.C ((r.factorial:ℝ)⁻¹*((1/25:ℝ)*(100:ℝ)^k*((k - 1).factorial:ℝ) *
        ((4:ℝ)^r*rf ((3*(k:ℝ) - 2)/2) r))) *
        P (1/2+((3*(k:ℝ) - 2)/2+(r:ℝ))):=by
      have hpa:P (1/2)*P ((3*(k:ℝ) - 1)/2+(r:ℝ)) =
        P (1/2+((3*(k:ℝ) - 1)/2+(r:ℝ))):=P_mul _ _
      have hpb:P (1/2)*P ((3*(k:ℝ) - 2)/2+(r:ℝ)) =
        P (1/2+((3*(k:ℝ) - 2)/2+(r:ℝ))):=P_mul _ _
      rw [← hpa,← hpb]
      simp only [map_mul]
      ring
     rw [hrearr]
     have hrf1_nn:0<=rf ((3*(k:ℝ) - 1)/2) r:=rf_nonneg (by linarith) r
     have hrf2_nn:0<=rf ((3*(k:ℝ) - 2)/2) r:=rf_nonneg (by linarith) r
     have hAk_nn:0<=A k:=A_nonneg k
     have h1:=CoeffLE.C_mul ((r.factorial:ℝ)⁻¹*((2:ℝ)^(k+1)*A k*((4:ℝ)^r*rf ((3*(k:ℝ) - 1)/2) r)))
      (by positivity) hpm1
     have h2:=CoeffLE.C_mul ((r.factorial:ℝ)⁻¹*((1/25:ℝ)*(100:ℝ)^k*((k - 1).factorial:ℝ) *
      ((4:ℝ)^r*rf ((3*(k:ℝ) - 2)/2) r))) (by positivity) hpm2
     refine (h1.add h2).trans ?_
     rw [← add_mul,← map_add]
     apply CoeffLE.C_mono _ (P_nonneg (by linarith [show (2:ℝ)<=(j:ℝ) by exact_mod_cast hj2]))
     have hAk:=coeff_A_le_three_twentyfifth k hk1
     have hrf_le:rf ((3*(k:ℝ) - 2)/2) r<=rf ((3*(k:ℝ) - 1)/2) r :=
      rf_mono_left (by linarith) (by linarith) r
     have hrf_fac:=rf_three_half_mul_fact k r hk1
     rw [show k+r=j by omega] at hrf_fac
     have hpowj:(100:ℝ)^k*(100:ℝ)^r=(100:ℝ)^j:=by
      rw [← pow_add,show k+r=j by omega]
     have hcomb:(2:ℝ)^(k+1)*A k*((4:ℝ)^r*rf ((3*(k:ℝ) - 1)/2) r) +
       (1/25:ℝ)*(100:ℝ)^k*((k - 1).factorial:ℝ) *
        ((4:ℝ)^r*rf ((3*(k:ℝ) - 2)/2) r) ≤
       (4/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ)*(8/100:ℝ)^r:=by
      have ha:=mul_le_mul_of_nonneg_right hAk (mul_nonneg (by positivity:(0:ℝ)<=(4:ℝ)^r) hrf1_nn)
      have hb:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrf_le (by positivity:(0:ℝ)<=(4:ℝ)^r))
       (by positivity:(0:ℝ)<=(1/25:ℝ)*(100:ℝ)^k*((k - 1).factorial:ℝ))
      have hc1:(2:ℝ)^(k+1)*A k*((4:ℝ)^r*rf ((3*(k:ℝ) - 1)/2) r) +
        (1/25:ℝ)*(100:ℝ)^k*((k - 1).factorial:ℝ) *
         ((4:ℝ)^r*rf ((3*(k:ℝ) - 2)/2) r) ≤
        (4/25:ℝ)*(100:ℝ)^k*(4:ℝ)^r *
         (rf ((3*(k:ℝ) - 1)/2) r*((k - 1).factorial:ℝ)):=by linarith
      refine hc1.trans ?_
      calc
       (4/25:ℝ)*(100:ℝ)^k*(4:ℝ)^r *
         (rf ((3*(k:ℝ) - 1)/2) r*((k - 1).factorial:ℝ))
        ≤ (4/25:ℝ)*(100:ℝ)^k*(4:ℝ)^r *
         ((2:ℝ)^r*((j - 1).factorial:ℝ)) :=
         mul_le_mul_of_nonneg_left hrf_fac (by positivity)
       _=(4/25:ℝ)*((100:ℝ)^k*(100:ℝ)^r)*((j - 1).factorial:ℝ) *
         ((4:ℝ)^r*(2:ℝ)^r/(100:ℝ)^r):=by
         have:(100:ℝ)^r≠0:=by positivity
         field_simp [this]
       _=(4/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ)*(8/100:ℝ)^r:=by
         rw [hpowj,← mul_pow,← div_pow];norm_num
     have hdiv:=mul_le_mul_of_nonneg_left hcomb (by positivity:(0:ℝ)<=(r.factorial:ℝ)⁻¹)
     linarith [show (r.factorial:ℝ)⁻¹*((4/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ) *
      (8/100:ℝ)^r)=(4/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ) *
      ((8/100:ℝ)^r/(r.factorial:ℝ)) by ring]
    refine hstep.trans ?_
    apply CoeffLE.C_mono _ (P_nonneg (by linarith [show (2:ℝ)<=(j:ℝ) by exact_mod_cast hj2]))
    have hsum_le:=sum_pow_eight_div_hundred_ge2 (j - 1)
    have h1:=mul_le_mul_of_nonneg_left hsum_le
     (by positivity:(0:ℝ)<=(4/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ))
    linarith
   have hP3:CoeffLE (P (1/2)*(PowerSeries.C ((j.factorial:ℝ)⁻¹) *
      (PowerSeries.derivative ℝ)^[j] (U_ps 0)))
     (PowerSeries.C ((2/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ))) *
      P ((3*(j:ℝ) - 2)/2)):=by
    refine (CoeffLE.mul_left (P_nonneg (by norm_num))
     (CoeffLE.C_mul _ (by positivity) (U_ps_zero_iter_deriv_le j hj))).trans ?_
    have hrearr:P (1/2)*(PowerSeries.C ((j.factorial:ℝ)⁻¹) *
      (PowerSeries.C ((4:ℝ)^j*rf (1/2) (j - 1))*P ((j:ℝ) - 1/2))) =
      PowerSeries.C ((j.factorial:ℝ)⁻¹*((4:ℝ)^j*rf (1/2) (j - 1)))*P (j:ℝ):=by
     have hpm:P (1/2)*P ((j:ℝ) - 1/2)=P (j:ℝ):=by rw [P_mul];congr 1;ring
     rw [← hpm];simp only [map_mul];ring
    rw [hrearr]
    have hpm:CoeffLE (P (j:ℝ)) (P ((3*(j:ℝ) - 2)/2)) :=
     P_mono (by positivity) (by linarith [show (2:ℝ)<=(j:ℝ) by exact_mod_cast hj2])
    have hrf0:0<=rf (1/2) (j - 1):=rf_nonneg (by norm_num) (j - 1)
    refine (CoeffLE.C_mul _ (by positivity) hpm).trans ?_
    apply CoeffLE.C_mono _ (P_nonneg (by linarith [show (2:ℝ)<=(j:ℝ) by exact_mod_cast hj2]))
    have hrf:=rf_half_le_fact (j - 1)
    calc
     (j.factorial:ℝ)⁻¹*((4:ℝ)^j*rf (1/2) (j - 1))
      ≤ (j.factorial:ℝ)⁻¹*((4:ℝ)^j*((j - 1).factorial:ℝ)) :=
       mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrf (by positivity)) (by positivity)
     _=((4:ℝ)^j/(j.factorial:ℝ))*((j - 1).factorial:ℝ):=by ring
     _<=((8/10000:ℝ)*(100:ℝ)^j)*((j - 1).factorial:ℝ) :=
       mul_le_mul_of_nonneg_right (four_pow_div_fact_le j hj2) (by positivity)
     _=(2/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ)):=by ring
   have hP4:CoeffLE (PowerSeries.X*P (1/2)*∑ i ∈ Icc 1 (j - 1),V_ps i*V_ps (j - i))
     (PowerSeries.C ((2:ℝ)^(j+1)*((1/2:ℝ)*∑ i ∈ Icc 1 (j - 1),A i*A (j - i))) *
      P ((3*(j:ℝ) - 1)/2) +
      PowerSeries.C ((16/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ))) *
      P ((3*(j:ℝ) - 2)/2)):=by
    rw [Finset.mul_sum]
    have hterm:∀ i ∈ Icc 1 (j - 1),
      CoeffLE (PowerSeries.X*P (1/2)*(V_ps i*V_ps (j - i)))
       (PowerSeries.C ((2:ℝ)^(j+1)*((1/2:ℝ)*(A i*A (j - i)))) *
        P ((3*(j:ℝ) - 1)/2) +
        PowerSeries.C ((16/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j *
         (((i - 1).factorial:ℝ)*((j - i - 1).factorial:ℝ)))) *
        P ((3*(j:ℝ) - 2)/2)):=by
     intro i hi
     rw [mem_Icc] at hi
     set k:=j - i
     have hi1:1<=i:=hi.1
     have hk1:1<=k:=by omega
     have hVi:=(ih i (by omega) hi1).2
     have hVk:=(ih k (by omega) hk1).2
     have hnn_rhs_k:CoeffNonneg (PowerSeries.C ((2:ℝ)^(k+1)*A k)*P ((3*(k:ℝ) - 1)/2) +
       PowerSeries.C ((2/25:ℝ)*(100:ℝ)^k*((k - 1).factorial:ℝ)) *
        P ((3*(k:ℝ) - 2)/2)) :=
      (CoeffNonneg.mul (CoeffNonneg.C (mul_nonneg (by positivity) (A_nonneg k)))
       (P_nonneg (by linarith [show (1:ℝ)<=(k:ℝ) by exact_mod_cast hk1]))).add
      (CoeffNonneg.mul (CoeffNonneg.C (by positivity))
       (P_nonneg (by linarith [show (1:ℝ)<=(k:ℝ) by exact_mod_cast hk1])))
     have hprod:=CoeffLE.mul hVi hVk (V_ps_nonneg i) hnn_rhs_k
     have hmul:=CoeffLE.mul_left (CoeffNonneg.mul CoeffNonneg.X (P_nonneg (s:=1/2) (by norm_num))) hprod
     refine hmul.trans ?_
     have hik:(i:ℝ)+(k:ℝ)=(j:ℝ):=by exact_mod_cast (by omega:i+k=j)
     set c_i:ℝ:=(2:ℝ)^(i+1)*A i
     set c_k:ℝ:=(2:ℝ)^(k+1)*A k
     set v_i:ℝ:=(2/25:ℝ)*(100:ℝ)^i*((i - 1).factorial:ℝ)
     set v_k:ℝ:=(2/25:ℝ)*(100:ℝ)^k*((k - 1).factorial:ℝ)
     have hci_nn:0<=c_i:=mul_nonneg (by positivity) (A_nonneg i)
     have hck_nn:0<=c_k:=mul_nonneg (by positivity) (A_nonneg k)
     have hexp:PowerSeries.X*P (1/2) *
       ((PowerSeries.C c_i*P ((3*(i:ℝ) - 1)/2) +
        PowerSeries.C v_i*P ((3*(i:ℝ) - 2)/2)) *
        (PowerSeries.C c_k*P ((3*(k:ℝ) - 1)/2) +
        PowerSeries.C v_k*P ((3*(k:ℝ) - 2)/2))) =
       PowerSeries.C (c_i*c_k)*(PowerSeries.X*P ((3*(j:ℝ) - 1)/2)) +
       (PowerSeries.C (c_i*v_k+v_i*c_k)*(PowerSeries.X*P ((3*(j:ℝ) - 2)/2)) +
        PowerSeries.C (v_i*v_k)*(PowerSeries.X*P ((3*(j:ℝ) - 3)/2))):=by
      have hp1:P (1/2)*(P ((3*(i:ℝ) - 1)/2)*P ((3*(k:ℝ) - 1)/2)) =
        P ((3*(j:ℝ) - 1)/2):=by rw [P_mul,P_mul];congr 1;linarith
      have hp2:P (1/2)*(P ((3*(i:ℝ) - 1)/2)*P ((3*(k:ℝ) - 2)/2)) =
        P ((3*(j:ℝ) - 2)/2):=by rw [P_mul,P_mul];congr 1;linarith
      have hp3:P (1/2)*(P ((3*(i:ℝ) - 2)/2)*P ((3*(k:ℝ) - 1)/2)) =
        P ((3*(j:ℝ) - 2)/2):=by rw [P_mul,P_mul];congr 1;linarith
      have hp4:P (1/2)*(P ((3*(i:ℝ) - 2)/2)*P ((3*(k:ℝ) - 2)/2)) =
        P ((3*(j:ℝ) - 3)/2):=by rw [P_mul,P_mul];congr 1;linarith
      rw [← hp1,← hp4]
      simp only [map_add,map_mul]
      calc
       _=PowerSeries.C c_i*PowerSeries.C c_k*(PowerSeries.X*(P (1/2)*(P ((3*(i:ℝ) - 1)/2)*P ((3*(k:ℝ) - 1)/2)))) +
         (PowerSeries.C c_i*PowerSeries.C v_k*(PowerSeries.X*(P (1/2)*(P ((3*(i:ℝ) - 1)/2)*P ((3*(k:ℝ) - 2)/2)))) +
          PowerSeries.C v_i*PowerSeries.C c_k*(PowerSeries.X*(P (1/2)*(P ((3*(i:ℝ) - 2)/2)*P ((3*(k:ℝ) - 1)/2))))) +
         PowerSeries.C v_i*PowerSeries.C v_k*(PowerSeries.X*(P (1/2)*(P ((3*(i:ℝ) - 2)/2)*P ((3*(k:ℝ) - 2)/2)))):=by ring
       _=_:=by rw [hp2,hp3];ring
     rw [hexp]
     have hX1:=CoeffLE.C_mul (c_i*c_k) (mul_nonneg hci_nn hck_nn)
      (X_mul_P_le (by linarith [show (2:ℝ)<=(j:ℝ) by exact_mod_cast hj2]:(1:ℝ)<=(3*(j:ℝ) - 1)/2))
     have hX2:=CoeffLE.C_mul (c_i*v_k+v_i*c_k) (by positivity)
      (X_mul_P_le (by linarith [show (2:ℝ)<=(j:ℝ) by exact_mod_cast hj2]:(1:ℝ)<=(3*(j:ℝ) - 2)/2))
     have hX3:=CoeffLE.C_mul (v_i*v_k) (by positivity)
      ((X_mul_P_le (by linarith [show (2:ℝ)<=(j:ℝ) by exact_mod_cast hj2]:(1:ℝ)<=(3*(j:ℝ) - 3)/2)).trans
       (CoeffLE.C_mul (1/4:ℝ) (by norm_num)
        (P_mono (a:=(3*(j:ℝ) - 3)/2) (b:=(3*(j:ℝ) - 2)/2)
         (by linarith [show (2:ℝ)<=(j:ℝ) by exact_mod_cast hj2]) (by linarith))))
     refine (hX1.add (hX2.add hX3)).trans ?_
     have hlead:PowerSeries.C (c_i*c_k)*(PowerSeries.C (1/4:ℝ)*P ((3*(j:ℝ) - 1)/2)) =
       PowerSeries.C ((2:ℝ)^(j+1)*((1/2:ℝ)*(A i*A k)))*P ((3*(j:ℝ) - 1)/2):=by
      rw [← mul_assoc,← map_mul]
      congr 2
      dsimp only [c_i,c_k]
      have hpow2:(2:ℝ)^(i+1)*(2:ℝ)^(k+1)=2*(2:ℝ)^(j+1):=by
       rw [← pow_add,show i+1+(k+1)=(j+1)+1 by omega,pow_succ']
      linear_combination (1/4:ℝ)*(A i*A k)*hpow2
     rw [hlead]
     apply (CoeffLE.refl _).add
     have hcomb2:PowerSeries.C (c_i*v_k+v_i*c_k)*(PowerSeries.C (1/4:ℝ)*P ((3*(j:ℝ) - 2)/2)) +
       PowerSeries.C (v_i*v_k)*(PowerSeries.C (1/4:ℝ)*P ((3*(j:ℝ) - 2)/2)) =
       PowerSeries.C ((c_i*v_k+v_i*c_k)*(1/4:ℝ)+v_i*v_k*(1/4:ℝ)) *
        P ((3*(j:ℝ) - 2)/2):=by
      simp only [map_add,map_mul];ring
     rw [hcomb2]
     apply CoeffLE.C_mono _ (P_nonneg (by linarith [show (2:ℝ)<=(j:ℝ) by exact_mod_cast hj2]))
     have hci:=coeff_A_le_three_twentyfifth i hi1
     have hck:=coeff_A_le_three_twentyfifth k hk1
     have hpow100:(100:ℝ)^i*(100:ℝ)^k=(100:ℝ)^j:=by
      rw [← pow_add,show i+k=j by omega]
     have h1:c_i*v_k<=(6/625:ℝ)*(100:ℝ)^j*(((i - 1).factorial:ℝ)*((k - 1).factorial:ℝ)):=by
      calc
       c_i*v_k<=((3/25:ℝ)*(100:ℝ)^i*((i - 1).factorial:ℝ))*v_k :=
         mul_le_mul_of_nonneg_right hci (by positivity)
       _=(6/625:ℝ)*((100:ℝ)^i*(100:ℝ)^k)*(((i - 1).factorial:ℝ)*((k - 1).factorial:ℝ)):=by
         dsimp only [v_k];ring
       _=_:=by rw [hpow100]
     have h2:v_i*c_k<=(6/625:ℝ)*(100:ℝ)^j*(((i - 1).factorial:ℝ)*((k - 1).factorial:ℝ)):=by
      calc
       v_i*c_k<=v_i*((3/25:ℝ)*(100:ℝ)^k*((k - 1).factorial:ℝ)) :=
         mul_le_mul_of_nonneg_left hck (by positivity)
       _=(6/625:ℝ)*((100:ℝ)^i*(100:ℝ)^k)*(((i - 1).factorial:ℝ)*((k - 1).factorial:ℝ)):=by
         dsimp only [v_i];ring
       _=_:=by rw [hpow100]
     have h3:v_i*v_k=(4/625:ℝ)*(100:ℝ)^j*(((i - 1).factorial:ℝ)*((k - 1).factorial:ℝ)):=by
      dsimp only [v_i,v_k]
      calc
       _=(4/625:ℝ)*((100:ℝ)^i*(100:ℝ)^k)*(((i - 1).factorial:ℝ)*((k - 1).factorial:ℝ)):=by ring
       _=_:=by rw [hpow100]
     linarith
    refine (CoeffLE.sum _ _ _ hterm).trans ?_
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,← map_sum,← map_sum]
    have hsum1:∑ i ∈ Icc 1 (j - 1),(2:ℝ)^(j+1)*((1/2:ℝ)*(A i*A (j - i))) =
      (2:ℝ)^(j+1)*((1/2:ℝ)*∑ i ∈ Icc 1 (j - 1),A i*A (j - i)):=by
     rw [Finset.mul_sum,Finset.mul_sum]
    rw [hsum1]
    apply (CoeffLE.refl _).add
    apply CoeffLE.C_mono _ (P_nonneg (by linarith [show (2:ℝ)<=(j:ℝ) by exact_mod_cast hj2]))
    have hfact_pull:∑ i ∈ Icc 1 (j - 1),
      (16/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j *
       (((i - 1).factorial:ℝ)*((j - i - 1).factorial:ℝ))) =
      (16/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j *
       ∑ i ∈ Icc 1 (j - 1),((i - 1).factorial:ℝ)*((j - i - 1).factorial:ℝ)):=by
     rw [Finset.mul_sum,Finset.mul_sum]
    rw [hfact_pull]
    exact mul_le_mul_of_nonneg_left
     (mul_le_mul_of_nonneg_left (sum_fact_prod_le j hj2) (by positivity)) (by positivity)
   refine ((hdrop_one.trans ((hP1.add hP2).add hP3)).add hP4).trans ?_
   have hA_rec:(3*(j:ℝ) - 4)*A (j - 1)+(1/2:ℝ)*∑ i ∈ Icc 1 (j - 1),A i*A (j - i)=A j:=by
    obtain ⟨k,rfl⟩:∃ k,j=k+2:=⟨j - 2,by omega⟩
    rw [A_eq_succ_succ k]
    simp only [show k+2 - 1=k+1 by omega]
    push_cast
    have hsumA:∑ i ∈ Icc 1 (k+1),A i*A (k+2 - i) =
      ∑ i ∈ range (k+1),A (i+1)*A (k+1 - i):=by
     refine Finset.sum_nbij (fun i => i - 1) ?_ ?_ ?_ ?_
     ·
      intro i hi;rw [mem_Icc] at hi;rw [mem_range];omega
     ·
      intro i₁ hi₁ i₂ hi₂ h;simp only [Finset.mem_coe,mem_Icc] at hi₁ hi₂;dsimp only at h;omega
     ·
      intro i hi;simp only [Finset.mem_coe,mem_range] at hi
      exact ⟨i+1,Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega,by omega⟩),by dsimp only;omega⟩
     ·
      intro i hi;rw [mem_Icc] at hi
      rw [show i - 1+1=i by omega,show k+1 - (i - 1)=k+2 - i by omega]
    rw [hsumA]
   have hrearr :
     PowerSeries.C ((2:ℝ)^(j+1)*((3*(j:ℝ) - 4)*A (j - 1)))*P ((3*(j:ℝ) - 1)/2) +
     PowerSeries.C ((6/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ)))*P ((3*(j:ℝ) - 2)/2) +
     PowerSeries.C ((4/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ)))*P ((3*(j:ℝ) - 2)/2) +
     PowerSeries.C ((2/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ)))*P ((3*(j:ℝ) - 2)/2) +
     (PowerSeries.C ((2:ℝ)^(j+1)*((1/2:ℝ)*∑ i ∈ Icc 1 (j - 1),A i*A (j - i)))*P ((3*(j:ℝ) - 1)/2) +
      PowerSeries.C ((16/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ)))*P ((3*(j:ℝ) - 2)/2)) =
     PowerSeries.C ((2:ℝ)^(j+1)*A j)*P ((3*(j:ℝ) - 1)/2) +
     PowerSeries.C ((28/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ)))*P ((3*(j:ℝ) - 2)/2):=by
    have h1:PowerSeries.C ((2:ℝ)^(j+1)*((3*(j:ℝ) - 4)*A (j - 1))) +
      PowerSeries.C ((2:ℝ)^(j+1)*((1/2:ℝ)*∑ i ∈ Icc 1 (j - 1),A i*A (j - i))) =
      PowerSeries.C ((2:ℝ)^(j+1)*A j):=by
     rw [← map_add,← mul_add,hA_rec]
    have h2:PowerSeries.C ((6/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ))) +
      PowerSeries.C ((4/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ))) +
      PowerSeries.C ((2/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ))) +
      PowerSeries.C ((16/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ))) =
      PowerSeries.C ((28/100:ℝ)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ))):=by
     rw [← map_add,← map_add,← map_add];congr 1;ring
    linear_combination P ((3*(j:ℝ) - 1)/2)*h1+P ((3*(j:ℝ) - 2)/2)*h2
   rw [hrearr]
   apply (CoeffLE.refl _).add
   apply CoeffLE.C_mono _ (P_nonneg (by linarith [show (2:ℝ)<=(j:ℝ) by exact_mod_cast hj2]))
   have hpos:0<=(1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ):=by positivity
   linarith
end S1
namespace S2
open Finset Filter Real
noncomputable def rf (s:ℝ) (n:ℕ):ℝ :=
 ∏ i ∈ range n,(s+(i:ℝ))
lemma rf_zero (s:ℝ):rf s 0=1:=by simp [rf]
lemma rf_succ (s:ℝ) (n:ℕ):rf s (n+1)=rf s n*(s+(n:ℝ)):=by
 simp [rf,Finset.prod_range_succ]
lemma rf_nonneg {s:ℝ} (hs:0<=s) (n:ℕ):0<=rf s n :=
 Finset.prod_nonneg fun i _ => by linarith [Nat.cast_nonneg (α:=ℝ) i]
lemma rf_eq_Gamma_div {s:ℝ} (hs:0 < s) (n:ℕ) :
  rf s n=Real.Gamma ((n:ℝ)+s)/Real.Gamma s:=by
 induction n with
 | zero => simp [rf_zero,(Real.Gamma_pos_of_pos hs).ne']
 | succ n ih =>
  rw [rf_succ,ih,Nat.cast_succ,show (n:ℝ)+1+s=((n:ℝ)+s)+1 by ring,
   Real.Gamma_add_one (by positivity:(n:ℝ)+s≠0)]
  ring
lemma wendel_upper {x a:ℝ} (hx:0 < x) (ha0:0<=a) (ha1:a<=1) :
  Real.Gamma (x+a)<=x^a*Real.Gamma x:=by
 have hconv:=Real.convexOn_log_Gamma
 have h1:x ∈ Set.Ioi (0:ℝ):=Set.mem_Ioi.mpr hx
 have h2:x+1 ∈ Set.Ioi (0:ℝ):=Set.mem_Ioi.mpr (by linarith)
 have hcomb:(1 - a)*x+a*(x+1)=x+a:=by ring
 have hle:=hconv.2 h1 h2 (by linarith:0<=1 - a) ha0 (by ring)
 simp only [smul_eq_mul,hcomb,Function.comp_apply] at hle
 have hg1:Real.Gamma (x+1)=x*Real.Gamma x:=Real.Gamma_add_one hx.ne'
 rw [hg1,Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne'] at hle
 have hlog:Real.log (Real.Gamma (x+a))<=a*Real.log x+Real.log (Real.Gamma x):=by
  linarith
 have hexp:=Real.exp_le_exp.mpr hlog
 rw [Real.exp_log (Real.Gamma_pos_of_pos (by linarith)),Real.exp_add,
  Real.exp_log (Real.Gamma_pos_of_pos hx),show a*Real.log x=Real.log x*a by ring,
  ← Real.rpow_def_of_pos hx] at hexp
 exact hexp
lemma catalan_upper (m:ℕ) (hm:1<=m) :
  rf (1/2) m/(m.factorial:ℝ)/((m:ℝ)+1) ≤
   1/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ)):=by
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr hm
 rw [rf_eq_Gamma_div (by norm_num),Real.Gamma_one_half_eq]
 have hwu:Real.Gamma ((m:ℝ)+1/2)<=(m:ℝ)^(1/2:ℝ)*Real.Gamma (m:ℝ) :=
  wendel_upper hm_pos (by norm_num) (by norm_num)
 have hGm:Real.Gamma (m:ℝ)=((m - 1).factorial:ℝ):=by
  obtain ⟨k,rfl⟩:∃ k,m=k+1:=⟨m - 1,by omega⟩
  simp [Real.Gamma_nat_eq_factorial]
 have hfm:(m.factorial:ℝ)=(m:ℝ)*((m - 1).factorial:ℝ):=by
  obtain ⟨k,rfl⟩:∃ k,m=k+1:=⟨m - 1,by omega⟩
  simp [Nat.factorial_succ]
 have hfac_pos:(0:ℝ) < ((m - 1).factorial:ℝ):=by positivity
 have hm32:(m:ℝ)^(3/2:ℝ)=(m:ℝ)*(m:ℝ)^(1/2:ℝ):=by
  rw [← Real.rpow_one_add' hm_pos.le (by norm_num)];norm_num
 have hstep1:Real.Gamma ((m:ℝ)+1/2)/Real.sqrt Real.pi/(m.factorial:ℝ) ≤
   1/(Real.sqrt Real.pi*(m:ℝ)^(1/2:ℝ)):=by
  rw [hfm]
  have h1:Real.Gamma ((m:ℝ)+1/2)<=(m:ℝ)^(1/2:ℝ)*((m - 1).factorial:ℝ):=by
   rwa [hGm] at hwu
  have hdiv:=div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 (Real.sqrt_pos.mpr Real.pi_pos).le)
   (by positivity:0<=(m:ℝ)*((m - 1).factorial:ℝ))
  refine hdiv.trans (le_of_eq ?_)
  have hsq:(m:ℝ)^(1/2:ℝ)*(m:ℝ)^(1/2:ℝ)=(m:ℝ):=by
   rw [← Real.rpow_add hm_pos];norm_num
  have hne1:Real.sqrt Real.pi≠0:=(Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hne2:(m:ℝ)^(1/2:ℝ)≠0:=(Real.rpow_pos_of_pos hm_pos _).ne'
  field_simp [hne1,hne2,hm_pos.ne',hfac_pos.ne']
  rw [sq,hsq]
 have hstep2:(Real.Gamma ((m:ℝ)+1/2)/Real.sqrt Real.pi/(m.factorial:ℝ))/((m:ℝ)+1) ≤
   (1/(Real.sqrt Real.pi*(m:ℝ)^(1/2:ℝ)))/(m:ℝ):=by
  calc
   (Real.Gamma ((m:ℝ)+1/2)/Real.sqrt Real.pi/(m.factorial:ℝ))/((m:ℝ)+1)
    ≤ (1/(Real.sqrt Real.pi*(m:ℝ)^(1/2:ℝ)))/((m:ℝ)+1) :=
     div_le_div_of_nonneg_right hstep1 (by positivity)
   _<=(1/(Real.sqrt Real.pi*(m:ℝ)^(1/2:ℝ)))/(m:ℝ) :=
     div_le_div_of_nonneg_left (by positivity) hm_pos (by linarith)
 refine hstep2.trans (le_of_eq ?_)
 rw [hm32,div_div];ring
lemma catalan_lower (m:ℕ) :
  (1/2:ℝ)/((m:ℝ)+1)^(3/2:ℝ) ≤
   rf (1/2) m/(m.factorial:ℝ)/((m:ℝ)+1):=by
 have hm1_pos:(0:ℝ) < (m:ℝ)+1:=by positivity
 have hm_half_pos:(0:ℝ) < (m:ℝ)+1/2:=by positivity
 rw [rf_eq_Gamma_div (by norm_num),Real.Gamma_one_half_eq]
 have hwu:Real.Gamma ((m:ℝ)+1)<=((m:ℝ)+1/2)^(1/2:ℝ)*Real.Gamma ((m:ℝ)+1/2):=by
  have:=wendel_upper hm_half_pos (a:=(1/2:ℝ)) (by norm_num) (by norm_num)
  rwa [show (m:ℝ)+1/2+1/2=(m:ℝ)+1 by ring] at this
 have hGm1:Real.Gamma ((m:ℝ)+1)=(m.factorial:ℝ):=Real.Gamma_nat_eq_factorial m
 rw [hGm1] at hwu
 have hle_half:((m:ℝ)+1/2)^(1/2:ℝ)<=((m:ℝ)+1)^(1/2:ℝ) :=
  Real.rpow_le_rpow hm_half_pos.le (by linarith) (by norm_num)
 have hpi2:Real.sqrt Real.pi<=2:=by
  calc
   Real.sqrt Real.pi<=Real.sqrt 4:=Real.sqrt_le_sqrt Real.pi_lt_four.le
   _=2:=by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
 have hm32:((m:ℝ)+1)^(3/2:ℝ)=((m:ℝ)+1)*((m:ℝ)+1)^(1/2:ℝ):=by
  rw [← Real.rpow_one_add' hm1_pos.le (by norm_num)];norm_num
 have hG_pos:0 < Real.Gamma ((m:ℝ)+1/2):=Real.Gamma_pos_of_pos hm_half_pos
 have hstep:(1/2:ℝ)/((m:ℝ)+1)^(1/2:ℝ) ≤
   Real.Gamma ((m:ℝ)+1/2)/Real.sqrt Real.pi/(m.factorial:ℝ):=by
  conv_rhs => rw [div_div]
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hm1_pos _) (by positivity)]
  have h1:(m.factorial:ℝ)<=((m:ℝ)+1)^(1/2:ℝ)*Real.Gamma ((m:ℝ)+1/2) :=
   hwu.trans (mul_le_mul_of_nonneg_right hle_half hG_pos.le)
  calc
   (1/2:ℝ)*(Real.sqrt Real.pi*(m.factorial:ℝ))
    ≤ (1/2:ℝ)*(2*(((m:ℝ)+1)^(1/2:ℝ)*Real.Gamma ((m:ℝ)+1/2))) :=
     mul_le_mul_of_nonneg_left (mul_le_mul hpi2 h1 (by positivity) (by norm_num)) (by norm_num)
   _=Real.Gamma ((m:ℝ)+1/2)*((m:ℝ)+1)^(1/2:ℝ):=by ring
 have hdiv:=div_le_div_of_nonneg_right hstep hm1_pos.le
 refine le_trans (le_of_eq ?_) hdiv
 rw [hm32,div_div,mul_comm ((m:ℝ)+1),div_div,div_div]
private lemma prod_pair_le_pow {n k:ℕ} {B:ℝ} (hB:0<=B)
  (havg:(2*(n:ℝ)+(k:ℝ)+1)<=2*B) :
  (∏ i ∈ range k,((n:ℝ)+1+(i:ℝ)))<=B^k:=by
 have hprod_nn:0<=∏ i ∈ range k,((n:ℝ)+1+(i:ℝ)) :=
  Finset.prod_nonneg fun i _ => by positivity
 suffices hsq:(∏ i ∈ range k,((n:ℝ)+1+(i:ℝ)))^2<=(B^k)^2 by
  nlinarith [pow_nonneg hB k]
 have hrev:∏ i ∈ range k,((n:ℝ)+1+(i:ℝ)) =
   ∏ i ∈ range k,((n:ℝ)+(k:ℝ) - (i:ℝ)):=by
  refine Finset.prod_nbij (fun i => k - 1 - i) ?_ ?_ ?_ ?_
  ·
   intro i hi;rw [mem_range] at hi ⊢;omega
  ·
   intro i1 hi1 i2 hi2 h;simp only [Finset.mem_coe,mem_range] at hi1 hi2;dsimp only at h;omega
  ·
   intro j hj;simp only [Finset.mem_coe,mem_range] at hj
   exact ⟨k - 1 - j,Finset.mem_coe.mpr (mem_range.mpr (by omega)),by dsimp only;omega⟩
  ·
   intro i hi;rw [mem_range] at hi
   have hcast:((k - 1 - i:ℕ):ℝ)=(k:ℝ) - 1 - (i:ℝ):=by
    rw [Nat.cast_sub (by omega:i<=k - 1),Nat.cast_sub (by omega:1<=k)];simp
   rw [hcast];ring
 have hsq_eq:(∏ i ∈ range k,((n:ℝ)+1+(i:ℝ)))*(∏ i ∈ range k,((n:ℝ)+1+(i:ℝ))) =
   ∏ i ∈ range k,(((n:ℝ)+1+(i:ℝ))*((n:ℝ)+(k:ℝ) - (i:ℝ))):=by
  conv_lhs => arg 2;rw [hrev]
  rw [← Finset.prod_mul_distrib]
 rw [sq]
 have hterm:∀ i ∈ range k,((n:ℝ)+1+(i:ℝ))*((n:ℝ)+(k:ℝ) - (i:ℝ))<=B^2:=by
  intro i hi;rw [mem_range] at hi
  have hdiff:B^2 - ((n:ℝ)+1+(i:ℝ))*((n:ℝ)+(k:ℝ) - (i:ℝ)) =
    (B - (2*(n:ℝ)+(k:ℝ)+1)/2)*(B+(2*(n:ℝ)+(k:ℝ)+1)/2) +
    ((k:ℝ) - 1 - 2*(i:ℝ))^2/4:=by ring
  have h1:0<=B - (2*(n:ℝ)+(k:ℝ)+1)/2:=by linarith
  have h2:0<=B+(2*(n:ℝ)+(k:ℝ)+1)/2:=by positivity
  nlinarith [sq_nonneg ((k:ℝ) - 1 - 2*(i:ℝ))]
 calc
  (∏ i ∈ range k,((n:ℝ)+1+(i:ℝ)))*(∏ i ∈ range k,((n:ℝ)+1+(i:ℝ)))
   = ∏ i ∈ range k,(((n:ℝ)+1+(i:ℝ))*((n:ℝ)+(k:ℝ) - (i:ℝ))):=hsq_eq
  _<=∏ _i ∈ range k,B^2 :=
    Finset.prod_le_prod (fun i hi => by
     rw [mem_range] at hi
     have:(i:ℝ)<=(k:ℝ):=by exact_mod_cast hi.le
     exact mul_nonneg (by positivity) (by linarith)) hterm
  _=(B^2)^k:=by rw [Finset.prod_const,card_range]
  _=(B^k)^2:=by rw [← pow_mul,← pow_mul,mul_comm]
private lemma Gamma_add_nat_div_fact (n k:ℕ) :
  Real.Gamma ((n:ℝ)+(k:ℝ)+1)/(n.factorial:ℝ) =
   ∏ i ∈ range k,((n:ℝ)+1+(i:ℝ)):=by
 induction k with
 | zero =>
  simp only [Nat.cast_zero,add_zero,range_zero,prod_empty,Real.Gamma_nat_eq_factorial]
  exact div_self (by positivity)
 | succ k ih =>
  rw [Nat.cast_succ,show (n:ℝ)+((k:ℝ)+1)+1=((n:ℝ)+(k:ℝ)+1)+1 by ring,
   Real.Gamma_add_one (by positivity),mul_div_assoc,ih,Finset.prod_range_succ,mul_comm]
  congr 1;ring
lemma Gamma_div_fact_le_main {m j:ℕ} (hj:1<=j) (hjm:j<=m) :
  Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 1)/2)/((m - j).factorial:ℝ) ≤
   (m:ℝ)^((3*(j:ℝ) - 3)/2):=by
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
 set n:=m - j
 have hn_cast:(n:ℝ)=(m:ℝ) - (j:ℝ):=Nat.cast_sub hjm
 rcases Nat.even_or_odd j with ⟨d,hd⟩ | ⟨d,hd⟩
 ·
  obtain ⟨k,rfl⟩:∃ k,d=k+1:=⟨d - 1,by omega⟩
  have hj_eq:j=2*k+2:=by omega
  have harg:(n:ℝ)+(3*(j:ℝ) - 1)/2=((n:ℝ)+((3*k+1:ℕ):ℝ)+1)+(1/2:ℝ):=by
   rw [hj_eq];push_cast;ring
  have hwu:=wendel_upper (x:=(n:ℝ)+((3*k+1:ℕ):ℝ)+1) (a:=(1/2:ℝ))
   (by positivity) (by norm_num) (by norm_num)
  rw [harg]
  have hdiv:=div_le_div_of_nonneg_right hwu (by positivity:(0:ℝ)<=(n.factorial:ℝ))
  rw [mul_div_assoc,Gamma_add_nat_div_fact n (3*k+1)] at hdiv
  refine hdiv.trans ?_
  have hmd_eq:(n:ℝ)+((3*k+1:ℕ):ℝ)+1=(m:ℝ)+(k:ℝ):=by
   rw [hn_cast,hj_eq];push_cast;ring
  rw [hmd_eq]
  have hB_nn:0<=(m:ℝ) - (k:ℝ)/2:=by
   have:(2*k+2:ℝ)<=(m:ℝ):=by exact_mod_cast (by omega:2*k+2<=m)
   linarith
  have hprod_le:(∏ i ∈ range (3*k+1),((n:ℝ)+1+(i:ℝ))) ≤
    ((m:ℝ) - (k:ℝ)/2)^(3*k+1):=by
   apply prod_pair_le_pow hB_nn
   rw [hn_cast,hj_eq];push_cast;linarith
  have hprod_nn:0<=∏ i ∈ range (3*k+1),((n:ℝ)+1+(i:ℝ)) :=
   Finset.prod_nonneg fun i _ => by positivity
  have hstep1:((m:ℝ)+(k:ℝ))^(1/2:ℝ)*(∏ i ∈ range (3*k+1),((n:ℝ)+1+(i:ℝ))) ≤
    ((m:ℝ)+(k:ℝ))^(1/2:ℝ)*((m:ℝ) - (k:ℝ)/2)^(3*k+1) :=
   mul_le_mul_of_nonneg_left hprod_le (by positivity)
  refine hstep1.trans ?_
  have hexp_eq:(3*(j:ℝ) - 3)/2=((3*k+1:ℕ):ℝ)+1/2:=by
   rw [hj_eq];push_cast;ring
  rw [hexp_eq,Real.rpow_add hm_pos,Real.rpow_natCast]
  suffices hsq:(((m:ℝ)+(k:ℝ))^(1/2:ℝ)*((m:ℝ) - (k:ℝ)/2)^(3*k+1))^2 ≤
    ((m:ℝ)^(3*k+1)*(m:ℝ)^(1/2:ℝ))^2 by
   nlinarith [show 0<=((m:ℝ)+(k:ℝ))^(1/2:ℝ)*((m:ℝ) - (k:ℝ)/2)^(3*k+1) by positivity,
    show 0<=(m:ℝ)^(3*k+1)*(m:ℝ)^(1/2:ℝ) by positivity]
  have hsq1:(((m:ℝ)+(k:ℝ))^(1/2:ℝ))^2=(m:ℝ)+(k:ℝ):=by
   rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)];norm_num
  have hsq2:((m:ℝ)^(1/2:ℝ))^2=(m:ℝ):=by
   rw [← Real.rpow_natCast,← Real.rpow_mul hm_pos.le];norm_num
  have hp1:(((m:ℝ) - (k:ℝ)/2)^(3*k+1))^2 =
    ((m:ℝ) - (k:ℝ)/2)^2*(((m:ℝ) - (k:ℝ)/2)^(3*k))^2:=by
   rw [pow_succ ((m:ℝ) - (k:ℝ)/2) (3*k),mul_pow];ring
  have hp2:((m:ℝ)^(3*k+1))^2=(m:ℝ)^2*((m:ℝ)^(3*k))^2:=by
   rw [pow_succ (m:ℝ) (3*k),mul_pow];ring
  rw [mul_pow,mul_pow,hsq1,hsq2,hp1,hp2]
  have hcubic:((m:ℝ)+(k:ℝ))*((m:ℝ) - (k:ℝ)/2)^2<=(m:ℝ)^3:=by
   have hkm:(k:ℝ)<=(m:ℝ):=by exact_mod_cast (by omega:k<=m)
   have hdiff:(m:ℝ)^3 - ((m:ℝ)+(k:ℝ))*((m:ℝ) - (k:ℝ)/2)^2 =
     (k:ℝ)^2*(3*(m:ℝ) - (k:ℝ))/4:=by ring
   have:0<=(k:ℝ)^2*(3*(m:ℝ) - (k:ℝ))/4:=by
    apply div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
   linarith
  have hbase:(((m:ℝ) - (k:ℝ)/2)^(3*k))^2<=((m:ℝ)^(3*k))^2:=by
   apply pow_le_pow_left₀ (by positivity)
   exact pow_le_pow_left₀ hB_nn (by linarith [Nat.cast_nonneg (α:=ℝ) k]) _
  calc
   ((m:ℝ)+(k:ℝ))*(((m:ℝ) - (k:ℝ)/2)^2*(((m:ℝ) - (k:ℝ)/2)^(3*k))^2)
    = (((m:ℝ)+(k:ℝ))*((m:ℝ) - (k:ℝ)/2)^2)*(((m:ℝ) - (k:ℝ)/2)^(3*k))^2:=by ring
   _<=(m:ℝ)^3*((m:ℝ)^(3*k))^2 :=
     mul_le_mul hcubic hbase (by positivity) (by positivity)
   _=((m:ℝ)^2*((m:ℝ)^(3*k))^2)*(m:ℝ):=by ring
 ·
  have hj_eq:j=2*d+1:=hd
  have harg:(n:ℝ)+(3*(j:ℝ) - 1)/2=(n:ℝ)+((3*d:ℕ):ℝ)+1:=by
   rw [hj_eq];push_cast;ring
  have hexp:(3*(j:ℝ) - 3)/2=((3*d:ℕ):ℝ):=by rw [hj_eq];push_cast;ring
  rw [harg,hexp,Real.rpow_natCast,Gamma_add_nat_div_fact n (3*d)]
  apply prod_pair_le_pow hm_pos.le
  rw [hn_cast,hj_eq];push_cast;linarith
lemma Gamma_div_fact_le_err {m j:ℕ} (hj:1<=j) (hjm:j<=m) :
  Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 2)/2)/((m - j).factorial:ℝ) ≤
   2*(m:ℝ)^((3*(j:ℝ) - 4)/2):=by
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
 set n:=m - j
 have hn_cast:(n:ℝ)=(m:ℝ) - (j:ℝ):=Nat.cast_sub hjm
 rcases eq_or_lt_of_le hj with rfl | hj2
 ·
  have harg:(((m - 1:ℕ):ℝ)+(3*((1:ℕ):ℝ) - 2)/2)=(m:ℝ) - 1/2:=by
   rw [hn_cast];push_cast;ring
  have hexp:(3*((1:ℕ):ℝ) - 4)/2 = -(1/2:ℝ):=by push_cast;ring
  rw [harg,hexp]
  have hm12_pos:(0:ℝ) < (m:ℝ) - 1/2:=by
   have:(1:ℝ)<=(m:ℝ):=by exact_mod_cast hjm
   linarith
  have hG_rec:Real.Gamma ((m:ℝ)+1/2)=((m:ℝ) - 1/2)*Real.Gamma ((m:ℝ) - 1/2):=by
   have:=Real.Gamma_add_one hm12_pos.ne'
   rwa [show (m:ℝ) - 1/2+1=(m:ℝ)+1/2 by ring] at this
  have hwu:=wendel_upper hm_pos (a:=(1/2:ℝ)) (by norm_num) (by norm_num)
  have hGm:Real.Gamma (m:ℝ)=((m - 1).factorial:ℝ):=by
   obtain ⟨k,rfl⟩:∃ k,m=k+1:=⟨m - 1,by omega⟩
   simp [Real.Gamma_nat_eq_factorial]
  rw [hG_rec,hGm] at hwu
  have hle1:Real.Gamma ((m:ℝ) - 1/2)/((m - 1).factorial:ℝ) ≤
    (m:ℝ)^(1/2:ℝ)/((m:ℝ) - 1/2):=by
   rw [div_le_div_iff₀ (by positivity) hm12_pos];linarith
  have hm_half_ge:(m:ℝ)/2<=(m:ℝ) - 1/2:=by
   have:(1:ℝ)<=(m:ℝ):=by exact_mod_cast hjm
   linarith
  refine hle1.trans ?_
  calc
   (m:ℝ)^(1/2:ℝ)/((m:ℝ) - 1/2)
    ≤ (m:ℝ)^(1/2:ℝ)/((m:ℝ)/2) :=
     div_le_div_of_nonneg_left (by positivity) (by positivity) hm_half_ge
   _=2*((m:ℝ)^(1/2:ℝ)/(m:ℝ)):=by ring
   _=2*(m:ℝ)^(-(1/2:ℝ)):=by
     congr 1
     rw [Real.rpow_neg hm_pos.le,div_eq_mul_inv]
     have hsq:(m:ℝ)^(1/2:ℝ)*(m:ℝ)^(1/2:ℝ)=(m:ℝ):=by
      rw [← Real.rpow_add hm_pos];norm_num
     have hne:(m:ℝ)^(1/2:ℝ)≠0:=(Real.rpow_pos_of_pos hm_pos _).ne'
     field_simp [hne,hm_pos.ne']
     rw [sq,hsq]
 ·
  suffices h1:Real.Gamma ((n:ℝ)+(3*(j:ℝ) - 2)/2)/(n.factorial:ℝ) ≤
    (m:ℝ)^((3*(j:ℝ) - 4)/2) by
   have:0<=(m:ℝ)^((3*(j:ℝ) - 4)/2):=by positivity
   linarith
  rcases Nat.even_or_odd j with ⟨d,hd⟩ | ⟨d,hd⟩
  ·
   obtain ⟨k,rfl⟩:∃ k,d=k+1:=⟨d - 1,by omega⟩
   have hj_eq:j=2*k+2:=by omega
   have harg:(n:ℝ)+(3*(j:ℝ) - 2)/2=(n:ℝ)+((3*k+1:ℕ):ℝ)+1:=by
    rw [hj_eq];push_cast;ring
   have hexp:(3*(j:ℝ) - 4)/2=((3*k+1:ℕ):ℝ):=by rw [hj_eq];push_cast;ring
   rw [harg,hexp,Real.rpow_natCast,Gamma_add_nat_div_fact n (3*k+1)]
   apply prod_pair_le_pow hm_pos.le
   rw [hn_cast,hj_eq];push_cast;linarith
  ·
   obtain ⟨k,rfl⟩:∃ k,d=k+1:=⟨d - 1,by omega⟩
   have hj_eq:j=2*k+3:=by omega
   have harg:(n:ℝ)+(3*(j:ℝ) - 2)/2=((n:ℝ)+((3*k+2:ℕ):ℝ)+1)+(1/2:ℝ):=by
    rw [hj_eq];push_cast;ring
   have hwu:=wendel_upper (x:=(n:ℝ)+((3*k+2:ℕ):ℝ)+1) (a:=(1/2:ℝ))
    (by positivity) (by norm_num) (by norm_num)
   rw [harg]
   have hdiv:=div_le_div_of_nonneg_right hwu (by positivity:(0:ℝ)<=(n.factorial:ℝ))
   rw [mul_div_assoc,Gamma_add_nat_div_fact n (3*k+2)] at hdiv
   refine hdiv.trans ?_
   have hmd_eq:(n:ℝ)+((3*k+2:ℕ):ℝ)+1=(m:ℝ)+(k:ℝ):=by
    rw [hn_cast,hj_eq];push_cast;ring
   rw [hmd_eq]
   have hB_nn:0<=(m:ℝ) - (k:ℝ)/2:=by
    have:(2*k+3:ℝ)<=(m:ℝ):=by exact_mod_cast (by omega:2*k+3<=m)
    linarith
   have hprod_le:(∏ i ∈ range (3*k+2),((n:ℝ)+1+(i:ℝ))) ≤
     ((m:ℝ) - (k:ℝ)/2)^(3*k+2):=by
    apply prod_pair_le_pow hB_nn
    rw [hn_cast,hj_eq];push_cast;linarith
   refine (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans ?_
   have hexp_eq:(3*(j:ℝ) - 4)/2=((3*k+2:ℕ):ℝ)+1/2:=by
    rw [hj_eq];push_cast;ring
   rw [hexp_eq,Real.rpow_add hm_pos,Real.rpow_natCast]
   suffices hsq:(((m:ℝ)+(k:ℝ))^(1/2:ℝ)*((m:ℝ) - (k:ℝ)/2)^(3*k+2))^2 ≤
     ((m:ℝ)^(3*k+2)*(m:ℝ)^(1/2:ℝ))^2 by
    nlinarith [show 0<=((m:ℝ)+(k:ℝ))^(1/2:ℝ)*((m:ℝ) - (k:ℝ)/2)^(3*k+2) by positivity,
     show 0<=(m:ℝ)^(3*k+2)*(m:ℝ)^(1/2:ℝ) by positivity]
   have hsq1:(((m:ℝ)+(k:ℝ))^(1/2:ℝ))^2=(m:ℝ)+(k:ℝ):=by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)];norm_num
   have hsq2:((m:ℝ)^(1/2:ℝ))^2=(m:ℝ):=by
    rw [← Real.rpow_natCast,← Real.rpow_mul hm_pos.le];norm_num
   have hp1:(((m:ℝ) - (k:ℝ)/2)^(3*k+2))^2 =
     ((m:ℝ) - (k:ℝ)/2)^2*(((m:ℝ) - (k:ℝ)/2)^(3*k+1))^2:=by
    rw [pow_succ ((m:ℝ) - (k:ℝ)/2) (3*k+1),mul_pow];ring
   have hp2:((m:ℝ)^(3*k+2))^2=(m:ℝ)^2*((m:ℝ)^(3*k+1))^2:=by
    rw [pow_succ (m:ℝ) (3*k+1),mul_pow];ring
   rw [mul_pow,mul_pow,hsq1,hsq2,hp1,hp2]
   have hcubic:((m:ℝ)+(k:ℝ))*((m:ℝ) - (k:ℝ)/2)^2<=(m:ℝ)^3:=by
    have hkm:(k:ℝ)<=(m:ℝ):=by exact_mod_cast (by omega:k<=m)
    have hdiff:(m:ℝ)^3 - ((m:ℝ)+(k:ℝ))*((m:ℝ) - (k:ℝ)/2)^2 =
      (k:ℝ)^2*(3*(m:ℝ) - (k:ℝ))/4:=by ring
    have:0<=(k:ℝ)^2*(3*(m:ℝ) - (k:ℝ))/4:=by
     apply div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
    linarith
   have hbase:(((m:ℝ) - (k:ℝ)/2)^(3*k+1))^2<=((m:ℝ)^(3*k+1))^2:=by
    apply pow_le_pow_left₀ (by positivity)
    exact pow_le_pow_left₀ hB_nn (by linarith [Nat.cast_nonneg (α:=ℝ) k]) _
   calc
    ((m:ℝ)+(k:ℝ))*(((m:ℝ) - (k:ℝ)/2)^2*(((m:ℝ) - (k:ℝ)/2)^(3*k+1))^2)
     = (((m:ℝ)+(k:ℝ))*((m:ℝ) - (k:ℝ)/2)^2)*(((m:ℝ) - (k:ℝ)/2)^(3*k+1))^2:=by ring
    _<=(m:ℝ)^3*((m:ℝ)^(3*k+1))^2 :=
      mul_le_mul hcubic hbase (by positivity) (by positivity)
    _=((m:ℝ)^2*((m:ℝ)^(3*k+1))^2)*(m:ℝ):=by ring
noncomputable def M_coeff (j:ℕ):ℝ :=
 (2/Real.sqrt Real.pi)*(3/2:ℝ)^j*((j - 1).factorial:ℝ) /
  Real.Gamma ((3*(j:ℝ) - 1)/2)
lemma M_coeff_nonneg (j:ℕ) (hj:1<=j):0<=M_coeff j:=by
 unfold M_coeff
 have h1:(0:ℝ) < (3*(j:ℝ) - 1)/2:=by
  have:(1:ℝ)<=(j:ℝ):=by exact_mod_cast hj
  linarith
 have:=Real.Gamma_pos_of_pos h1
 positivity
private lemma Gamma_add_three {x:ℝ} (hx:0 < x) :
  Real.Gamma (x+3)=(x+2)*(x+1)*x*Real.Gamma x:=by
 rw [show x+3=(x+2)+1 by ring,Real.Gamma_add_one (by linarith),
  show x+2=(x+1)+1 by ring,Real.Gamma_add_one (by linarith),
  Real.Gamma_add_one hx.ne']
 ring
lemma M_even_le (k:ℕ) (hk:2<=k) :
  M_coeff (2*k+2)<=(101/100:ℝ)*(1 - 1/(36*(k:ℝ)))*2*(1/3:ℝ)^k/(k.factorial:ℝ):=by
 induction k,hk using Nat.le_induction with
 | base =>
  unfold M_coeff
  have hG17:Real.Gamma ((3*((2*2+2:ℕ):ℝ) - 1)/2)=(2027025/256:ℝ)*Real.sqrt Real.pi:=by
   have harg:(3*((2*2+2:ℕ):ℝ) - 1)/2=(17/2:ℝ):=by norm_num
   rw [harg]
   have hstep:∀ x:ℝ,x≠0->Real.Gamma (x+1)=x*Real.Gamma x:=fun x hx => Real.Gamma_add_one hx
   rw [show (17/2:ℝ)=15/2+1 by norm_num,hstep _ (by norm_num),
    show (15/2:ℝ)=13/2+1 by norm_num,hstep _ (by norm_num),
    show (13/2:ℝ)=11/2+1 by norm_num,hstep _ (by norm_num),
    show (11/2:ℝ)=9/2+1 by norm_num,hstep _ (by norm_num),
    show (9/2:ℝ)=7/2+1 by norm_num,hstep _ (by norm_num),
    show (7/2:ℝ)=5/2+1 by norm_num,hstep _ (by norm_num),
    show (5/2:ℝ)=3/2+1 by norm_num,hstep _ (by norm_num),
    show (3/2:ℝ)=1/2+1 by norm_num,hstep _ (by norm_num),
    Real.Gamma_one_half_eq]
   ring
  rw [hG17]
  have hsqpi:Real.sqrt Real.pi*Real.sqrt Real.pi=Real.pi:=Real.mul_self_sqrt Real.pi_pos.le
  have hpi:(3.14:ℝ) < Real.pi:=Real.pi_gt_d2
  have hfact5:((2*2+2 - 1).factorial:ℝ)=120:=by norm_num
  have hfact2:((2:ℕ).factorial:ℝ)=2:=by norm_num
  rw [hfact5,hfact2]
  have hsp_ne:Real.sqrt Real.pi≠0:=(Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hlhs:2/Real.sqrt Real.pi*(3/2:ℝ)^(2*2+2)*120/((2027025/256:ℝ)*Real.sqrt Real.pi) =
    699840/(2027025*Real.pi):=by
   field_simp [hsp_ne,Real.pi_pos.ne']
   rw [Real.sq_sqrt Real.pi_pos.le]
   ring
  rw [hlhs,div_le_iff₀ (by positivity)]
  norm_num
  linarith
 | succ k hk ih =>
  have hstep:M_coeff (2*(k+1)+2) =
    M_coeff (2*k+2)*((1/3:ℝ)/((k:ℝ)+1)) *
     (36*((k:ℝ)+1)^2/(36*(k:ℝ)^2+72*(k:ℝ)+35)):=by
   unfold M_coeff
   set x:ℝ:=(3*((2*k+2:ℕ):ℝ) - 1)/2
   have hx:x=3*(k:ℝ)+5/2:=by dsimp only [x];push_cast;ring
   have hpos:(0:ℝ) < x:=by rw [hx];positivity
   have harg:(3*((2*(k+1)+2:ℕ):ℝ) - 1)/2=x+3:=by rw [hx];push_cast;ring
   rw [harg,Gamma_add_three hpos]
   have hfac:(((2*(k+1)+2 - 1).factorial:ℝ)) =
     ((2*k+3:ℕ):ℝ)*((2*k+2:ℕ):ℝ)*((2*k+1).factorial:ℝ):=by
    have:(2*(k+1)+2 - 1).factorial=(2*k+3)*(2*k+2)*(2*k+1).factorial:=by
     rw [show 2*(k+1)+2 - 1=(2*k+2)+1 by omega,Nat.factorial_succ,
      show 2*k+2=(2*k+1)+1 by omega,Nat.factorial_succ];ring
    exact_mod_cast this
   rw [hfac,show 2*k+2 - 1=2*k+1 by omega,
    show 2*(k+1)+2=(2*k+2)+2 by omega,pow_add]
   have hGne:Real.Gamma x≠0:=(Real.Gamma_pos_of_pos hpos).ne'
   have hspne:Real.sqrt Real.pi≠0:=(Real.sqrt_pos.mpr Real.pi_pos).ne'
   have hden1:x+2≠0:=by linarith
   have hden2:x+1≠0:=by linarith
   have hden3:x≠0:=hpos.ne'
   have hden4:(k:ℝ)+1≠0:=by positivity
   have hden5:36*(k:ℝ)^2+72*(k:ℝ)+35≠0:=by positivity
   field_simp [hGne,hspne,hden1,hden2,hden3,hden4,hden5]
   rw [hx];push_cast;ring
  rw [hstep,mul_assoc]
  have hmul:=mul_le_mul_of_nonneg_right ih
   (by positivity:0<=((1/3:ℝ)/((k:ℝ)+1))*(36*((k:ℝ)+1)^2/(36*(k:ℝ)^2+72*(k:ℝ)+35)))
  refine hmul.trans ?_
  rw [← mul_assoc]
  have hk_ge:(2:ℝ)<=(k:ℝ):=by exact_mod_cast hk
  have hrat:(1 - 1/(36*(k:ℝ)))*(36*((k:ℝ)+1)^2/(36*(k:ℝ)^2+72*(k:ℝ)+35)) ≤
    1 - 1/(36*((k:ℝ)+1)):=by
   have h1:0 < 36*(k:ℝ):=by positivity
   have h2:0 < 36*((k:ℝ)+1):=by positivity
   have h3:0 < 36*(k:ℝ)^2+72*(k:ℝ)+35:=by positivity
   rw [show (1 - 1/(36*(k:ℝ)))*(36*((k:ℝ)+1)^2/(36*(k:ℝ)^2+72*(k:ℝ)+35)) =
    (36*(k:ℝ) - 1)*(36*((k:ℝ)+1)^2)/(36*(k:ℝ)*(36*(k:ℝ)^2+72*(k:ℝ)+35)) by
    field_simp [h1.ne',h3.ne'],
    show 1 - 1/(36*((k:ℝ)+1))=(36*((k:ℝ)+1) - 1)/(36*((k:ℝ)+1)) by
    field_simp [h2.ne'],
    div_le_div_iff₀ (by positivity) h2]
   nlinarith
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ (1/3:ℝ) k]
  have hrearr:(101/100:ℝ)*(1 - 1/(36*(k:ℝ)))*2*(1/3:ℝ)^k/(k.factorial:ℝ) *
    ((1/3:ℝ)/((k:ℝ)+1))*(36*((k:ℝ)+1)^2/(36*(k:ℝ)^2+72*(k:ℝ)+35)) =
    ((1 - 1/(36*(k:ℝ)))*(36*((k:ℝ)+1)^2/(36*(k:ℝ)^2+72*(k:ℝ)+35))) *
    ((101/100:ℝ)*2*((1/3:ℝ)^k*(1/3:ℝ))/(((k:ℝ)+1)*(k.factorial:ℝ))):=by
   have hk1:(k:ℝ)+1≠0:=by positivity
   have hkf:(k.factorial:ℝ)≠0:=by positivity
   field_simp
  rw [hrearr]
  have hrearr2:(101/100:ℝ)*(1 - 1/(36*((k:ℝ)+1)))*2 *
    ((1/3:ℝ)^k*(1/3:ℝ))/(((k:ℝ)+1)*(k.factorial:ℝ)) =
    (1 - 1/(36*((k:ℝ)+1))) *
    ((101/100:ℝ)*2*((1/3:ℝ)^k*(1/3:ℝ))/(((k:ℝ)+1)*(k.factorial:ℝ))):=by
   ring
  rw [hrearr2]
  exact mul_le_mul_of_nonneg_right hrat (by positivity)
lemma M_odd_le (k:ℕ) (hk:12<=k) :
  M_coeff (2*k+1) ≤
   (101/100:ℝ)*2*((1/3:ℝ)^(k - 1)/Real.sqrt 3) /
    Real.sqrt ((k.factorial:ℝ)*((k - 1).factorial:ℝ)):=by
 induction k,hk using Nat.le_induction with
 | base =>
  unfold M_coeff
  have harg:(3*((2*12+1:ℕ):ℝ) - 1)/2=((36:ℕ):ℝ)+1:=by norm_num
  rw [harg,Real.Gamma_nat_eq_factorial]
  have hposL:0<=2/Real.sqrt Real.pi*(3/2:ℝ)^(2*12+1)*((2*12+1 - 1).factorial:ℝ) /
    ((36).factorial:ℝ):=by positivity
  have hposR:0<=(101/100:ℝ)*2*((1/3:ℝ)^(12 - 1)/Real.sqrt 3) /
    Real.sqrt (((12).factorial:ℝ)*((12 - 1).factorial:ℝ)):=by positivity
  suffices hsq:(2/Real.sqrt Real.pi*(3/2:ℝ)^(2*12+1)*((2*12+1 - 1).factorial:ℝ) /
    ((36).factorial:ℝ))^2 ≤
    ((101/100:ℝ)*2*((1/3:ℝ)^(12 - 1)/Real.sqrt 3) /
    Real.sqrt (((12).factorial:ℝ)*((12 - 1).factorial:ℝ)))^2 by
   nlinarith
  have hsqL:(2/Real.sqrt Real.pi*(3/2:ℝ)^(2*12+1)*((2*12+1 - 1).factorial:ℝ) /
    ((36).factorial:ℝ))^2 =
    (4*(3/2:ℝ)^50*((24).factorial:ℝ)^2/((36).factorial:ℝ)^2)/Real.pi:=by
   rw [show 2*12+1 - 1=24 by norm_num,div_pow,mul_pow,mul_pow,div_pow,
    Real.sq_sqrt Real.pi_pos.le]
   ring
  have hsqR:((101/100:ℝ)*2*((1/3:ℝ)^(12 - 1)/Real.sqrt 3) /
    Real.sqrt (((12).factorial:ℝ)*((12 - 1).factorial:ℝ)))^2 =
    ((101/100:ℝ)^2*2^2*(((1/3:ℝ)^11)^2/3) /
     (((12).factorial:ℝ)*((11).factorial:ℝ))):=by
   rw [show 12 - 1=11 by norm_num,div_pow,mul_pow,mul_pow,div_pow ((1/3:ℝ)^11),
    Real.sq_sqrt (by norm_num:(0:ℝ)<=3)]
   congr 1
   exact Real.sq_sqrt (by positivity)
  have hpi:(3.14:ℝ) < Real.pi:=Real.pi_gt_d2
  rw [hsqL,hsqR,div_le_iff₀ Real.pi_pos]
  have hnum:(4*(3/2:ℝ)^50*((24).factorial:ℝ)^2/((36).factorial:ℝ)^2) ≤
    (((101/100:ℝ)^2*2^2*(((1/3:ℝ)^11)^2/3) /
     (((12).factorial:ℝ)*((11).factorial:ℝ))))*3.14:=by
   norm_num [Nat.factorial]
  have hRpos:0<=((101/100:ℝ)^2*2^2*(((1/3:ℝ)^11)^2/3) /
    (((12).factorial:ℝ)*((11).factorial:ℝ))):=by positivity
  nlinarith
 | succ k hk ih =>
  have hstep:M_coeff (2*(k+1)+1) =
    M_coeff (2*k+1)*((3/2:ℝ)*(2*(k:ℝ)+1)/((3*(k:ℝ)+1)*(3*(k:ℝ)+2))):=by
   unfold M_coeff
   set x:ℝ:=(3*((2*k+1:ℕ):ℝ) - 1)/2
   have hx:x=3*(k:ℝ)+1:=by dsimp only [x];push_cast;ring
   have hpos:(0:ℝ) < x:=by rw [hx];positivity
   have harg:(3*((2*(k+1)+1:ℕ):ℝ) - 1)/2=x+3:=by rw [hx];push_cast;ring
   rw [harg,Gamma_add_three hpos]
   have hfac:((2*(k+1)+1 - 1).factorial:ℝ) =
     ((2*k+2:ℕ):ℝ)*((2*k+1:ℕ):ℝ)*((2*k).factorial:ℝ):=by
    have:(2*(k+1)+1 - 1).factorial=(2*k+2)*(2*k+1)*(2*k).factorial:=by
     rw [show 2*(k+1)+1 - 1=(2*k+1)+1 by omega,Nat.factorial_succ,
      Nat.factorial_succ];ring
    exact_mod_cast this
   rw [hfac,show 2*k+1 - 1=2*k by omega,
    show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
   have hGne:Real.Gamma x≠0:=(Real.Gamma_pos_of_pos hpos).ne'
   have hspne:Real.sqrt Real.pi≠0:=(Real.sqrt_pos.mpr Real.pi_pos).ne'
   have h1:x+2≠0:=by linarith
   have h2:x+1≠0:=by linarith
   have h3:x≠0:=hpos.ne'
   have h4:3*(k:ℝ)+1≠0:=by positivity
   have h5:3*(k:ℝ)+2≠0:=by positivity
   field_simp [hGne,hspne,h1,h2,h3,h4,h5]
   rw [hx];push_cast;ring
  rw [hstep]
  have hmul:=mul_le_mul_of_nonneg_right ih
   (by positivity:0<=(3/2:ℝ)*(2*(k:ℝ)+1)/((3*(k:ℝ)+1)*(3*(k:ℝ)+2)))
  refine hmul.trans ?_
  have hstep_le:(3/2:ℝ)*(2*(k:ℝ)+1)/((3*(k:ℝ)+1)*(3*(k:ℝ)+2)) ≤
    (1/3:ℝ)/Real.sqrt (((k:ℝ)+1)*(k:ℝ)):=by
   have hk_pos:(0:ℝ) < (k:ℝ):=Nat.cast_pos.mpr (by omega)
   suffices hsq:((3/2:ℝ)*(2*(k:ℝ)+1)/((3*(k:ℝ)+1)*(3*(k:ℝ)+2)))^2 ≤
     ((1/3:ℝ)/Real.sqrt (((k:ℝ)+1)*(k:ℝ)))^2 by
    nlinarith [show 0<=(3/2:ℝ)*(2*(k:ℝ)+1)/((3*(k:ℝ)+1)*(3*(k:ℝ)+2)) by positivity,
     show 0<=(1/3:ℝ)/Real.sqrt (((k:ℝ)+1)*(k:ℝ)) by positivity]
   rw [div_pow,div_pow,Real.sq_sqrt (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
   nlinarith
  have hmul2:=mul_le_mul_of_nonneg_left hstep_le (by positivity:0<=(101/100:ℝ)*2 *
   ((1/3:ℝ)^(k - 1)/Real.sqrt 3)/Real.sqrt ((k.factorial:ℝ)*((k - 1).factorial:ℝ)))
  refine hmul2.trans (le_of_eq ?_)
  have hfac_prod:(((k+1).factorial:ℝ)*((k+1 - 1).factorial:ℝ)) =
    (((k:ℝ)+1)*(k:ℝ))*((k.factorial:ℝ)*((k - 1).factorial:ℝ)):=by
   rw [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
   have hfk:(k.factorial:ℝ)=(k:ℝ)*((k - 1).factorial:ℝ):=by
    obtain ⟨j,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
    simp [Nat.factorial_succ]
   conv_lhs => arg 2;rw [hfk]
   ring
  rw [hfac_prod,Real.sqrt_mul (by positivity:(0:ℝ)<=((k:ℝ)+1)*(k:ℝ)),Nat.add_sub_cancel,
   show (1/3:ℝ)^k=(1/3:ℝ)^(k - 1)*(1/3:ℝ) by
    rw [show k=(k - 1)+1 by omega,pow_succ];simp]
  have hne1:Real.sqrt (((k:ℝ)+1)*(k:ℝ))≠0:=by
   have:(0:ℝ) < (k:ℝ):=Nat.cast_pos.mpr (by omega)
   positivity
  have hne2:Real.sqrt ((k.factorial:ℝ)*((k - 1).factorial:ℝ))≠0:=by positivity
  field_simp
set_option maxHeartbeats 400000 in
lemma M_sum_upper (m:ℕ) {z:ℝ} (hz:0<=z) :
  ∑ j ∈ Icc 2 m,M_coeff j*z^j ≤
   (101/100:ℝ)*4*z^2*Real.exp (z^2/3) +
   (∑ j ∈ Icc 2 24,M_coeff j*z^j):=by
 have hsplit:∑ j ∈ Icc 2 m,M_coeff j*z^j ≤
   (∑ j ∈ Icc 2 24,M_coeff j*z^j)+∑ j ∈ Icc 25 m,M_coeff j*z^j:=by
  by_cases hm:m<=24
  ·
   rw [Finset.Icc_eq_empty (show ¬ (25<=m) by omega),Finset.sum_empty,add_zero]
   exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by simp only [mem_Icc] at hj ⊢;omega)
    (fun j hj _ => mul_nonneg (M_coeff_nonneg j (by simp only [mem_Icc] at hj;omega)) (pow_nonneg hz j))
  ·
   have hunion:Icc 2 m=Icc 2 24 ∪ Icc 25 m:=by
    ext j;simp only [mem_Icc,mem_union];omega
   rw [hunion,Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 => by
    simp only [mem_Icc] at h1 h2;omega)]
 refine hsplit.trans ?_
 suffices htail:∑ j ∈ Icc 25 m,M_coeff j*z^j ≤
   (101/100:ℝ)*4*z^2*Real.exp (z^2/3) by linarith
 have heven_part:∑ j ∈ (Icc 25 m).filter Even,M_coeff j*z^j ≤
   (101/100:ℝ)*2*z^2*Real.exp (z^2/3):=by
  have hinj:∑ j ∈ (Icc 25 m).filter Even,M_coeff j*z^j ≤
    ∑ k ∈ range (m+1),(101/100:ℝ)*2*z^2*((z^2/3)^k/(k.factorial:ℝ)):=by
   have hsub:((Icc 25 m).filter Even).image (fun j => j/2 - 1) ⊆ range (m+1):=by
    intro k hk
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hk
    simp only [mem_filter,mem_Icc] at hj
    rw [mem_range];omega
   have hreidx:∑ j ∈ (Icc 25 m).filter Even,M_coeff j*z^j =
     ∑ k ∈ ((Icc 25 m).filter Even).image (fun j => j/2 - 1),M_coeff (2*k+2)*z^(2*k+2):=by
    rw [Finset.sum_image]
    ·
     apply Finset.sum_congr rfl;intro j hj
     simp only [mem_filter,mem_Icc] at hj
     rcases hj.2 with ⟨x,hx⟩
     have hj_eq:2*(j/2 - 1)+2=j:=by omega
     rw [hj_eq]
    ·
     intro a ha b hb hab
     dsimp only at hab
     simp only [Finset.mem_coe,mem_filter,mem_Icc] at ha hb
     rcases ha.2 with ⟨x,hx⟩;rcases hb.2 with ⟨y,hy⟩;omega
   rw [hreidx]
   refine (Finset.sum_le_sum fun k hk => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity)
   obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hk
   simp only [mem_filter,mem_Icc] at hj
   have hk2:2<=j/2 - 1:=by omega
   have hMe:=M_even_le (j/2 - 1) hk2
   have hfac1:1 - 1/(36*((j/2 - 1:ℕ):ℝ))<=1:=by
    have:0<=1/(36*((j/2 - 1:ℕ):ℝ)):=by positivity
    linarith
   have hMe':M_coeff (2*(j/2 - 1)+2) ≤
     (101/100:ℝ)*2*(1/3:ℝ)^(j/2 - 1)/((j/2 - 1).factorial:ℝ):=by
    refine hMe.trans ?_
    have hre:(101/100:ℝ)*(1 - 1/(36*((j/2 - 1:ℕ):ℝ)))*2 *
      (1/3:ℝ)^(j/2 - 1)/((j/2 - 1).factorial:ℝ) =
      (1 - 1/(36*((j/2 - 1:ℕ):ℝ))) *
      ((101/100:ℝ)*2*(1/3:ℝ)^(j/2 - 1)/((j/2 - 1).factorial:ℝ)):=by ring
    rw [hre];exact mul_le_of_le_one_left (by positivity) hfac1
   calc
    M_coeff (2*(j/2 - 1)+2)*z^(2*(j/2 - 1)+2)
     ≤ ((101/100:ℝ)*2*(1/3:ℝ)^(j/2 - 1)/((j/2 - 1).factorial:ℝ)) *
       z^(2*(j/2 - 1)+2):=mul_le_mul_of_nonneg_right hMe' (by positivity)
    _=(101/100:ℝ)*2*z^2*((z^2/3)^(j/2 - 1)/((j/2 - 1).factorial:ℝ)):=by
       rw [pow_add,pow_mul,div_pow,div_pow,one_pow];ring
  refine hinj.trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) (m+1)) (by positivity)
 have hodd_part:∑ j ∈ (Icc 25 m).filter (fun j => ¬Even j),M_coeff j*z^j ≤
   (101/100:ℝ)*2*z^2*Real.exp (z^2/3):=by
  have hreidx:∑ j ∈ (Icc 25 m).filter (fun j => ¬Even j),M_coeff j*z^j =
    ∑ k ∈ ((Icc 25 m).filter (fun j => ¬Even j)).image (fun j => j/2),M_coeff (2*k+1)*z^(2*k+1):=by
   rw [Finset.sum_image]
   ·
    apply Finset.sum_congr rfl;intro j hj
    simp only [mem_filter,mem_Icc,Nat.not_even_iff_odd] at hj
    rcases hj.2 with ⟨x,hx⟩
    have hj_eq:2*(j/2)+1=j:=by omega
    rw [hj_eq]
   ·
    intro a ha b hb hab
    dsimp only at hab
    simp only [Finset.mem_coe,mem_filter,mem_Icc,Nat.not_even_iff_odd] at ha hb
    rcases ha.2 with ⟨x,hx⟩;rcases hb.2 with ⟨y,hy⟩;omega
  rw [hreidx]
  have hsub:((Icc 25 m).filter (fun j => ¬Even j)).image (fun j => j/2) ⊆ Icc 12 m:=by
   intro k hk
   obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hk
   simp only [mem_filter,mem_Icc] at hj
   rw [mem_Icc];omega
  have h1:∑ k ∈ ((Icc 25 m).filter (fun j => ¬Even j)).image (fun j => j/2),M_coeff (2*k+1)*z^(2*k+1) ≤
    ∑ k ∈ Icc 12 m,(101/100:ℝ)*z^2 *
     ((z^2/3)^(k - 1)/((k - 1).factorial:ℝ)+(z^2/3)^k/(k.factorial:ℝ)):=by
   refine (Finset.sum_le_sum fun k hk => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity)
   have hk12:12<=k:=(mem_Icc.mp (hsub hk)).1
   have hMo:=M_odd_le k hk12
   set A:ℝ:=(z^2/3)^(k - 1)/((k - 1).factorial:ℝ)
   set B:ℝ:=(z^2/3)^k/(k.factorial:ℝ)
   have hA_nn:0<=A:=by positivity
   have hB_nn:0<=B:=by positivity
   have hAB_eq:((1/3:ℝ)^(k - 1)/Real.sqrt 3)/Real.sqrt ((k.factorial:ℝ)*((k - 1).factorial:ℝ)) *
     z^(2*k+1)=z^2*Real.sqrt (A*B):=by
    have hAB:A*B=((1/3:ℝ)^(2*k - 1)*z^(4*k - 2))/((k.factorial:ℝ)*((k - 1).factorial:ℝ)):=by
     dsimp only [A,B]
     rw [div_mul_div_comm,← pow_add,show (k - 1)+k=2*k - 1 by omega,div_pow,← pow_mul,
      show 2*(2*k - 1)=4*k - 2 by omega,one_div,inv_pow]
     ring
    rw [hAB,Real.sqrt_div (by positivity),
     Real.sqrt_mul (by positivity:(0:ℝ)<=(1/3:ℝ)^(2*k - 1))]
    have hsq3:Real.sqrt ((1/3:ℝ)^(2*k - 1))=(1/3:ℝ)^(k - 1)/Real.sqrt 3:=by
     have hpow:(1/3:ℝ)^(2*k - 1)=((1/3:ℝ)^(k - 1))^2*(1/3:ℝ):=by
      rw [← pow_mul,← pow_succ];congr 1;omega
     rw [hpow,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),Real.sqrt_div (by norm_num),
      Real.sqrt_one];ring
    have hsqz:Real.sqrt (z^(4*k - 2))=z^(2*k - 1):=by
     have hpow:z^(4*k - 2)=(z^(2*k - 1))^2:=by rw [← pow_mul];congr 1;omega
     rw [hpow,Real.sqrt_sq (by positivity)]
    rw [hsq3,hsqz]
    have hz_eq:z^(2*k+1)=z^2*z^(2*k - 1):=by rw [← pow_add];congr 1;omega
    rw [hz_eq];ring
   have hamgm:2*Real.sqrt (A*B)<=A+B:=by
    have:=sq_nonneg (Real.sqrt A - Real.sqrt B)
    rw [sub_sq,Real.sq_sqrt hA_nn,Real.sq_sqrt hB_nn,mul_assoc,← Real.sqrt_mul hA_nn] at this
    linarith
   calc
    M_coeff (2*k+1)*z^(2*k+1)
     ≤ ((101/100:ℝ)*2*((1/3:ℝ)^(k - 1)/Real.sqrt 3) /
       Real.sqrt ((k.factorial:ℝ)*((k - 1).factorial:ℝ)))*z^(2*k+1) :=
      mul_le_mul_of_nonneg_right hMo (by positivity)
    _=(101/100:ℝ)*2*(((1/3:ℝ)^(k - 1)/Real.sqrt 3) /
       Real.sqrt ((k.factorial:ℝ)*((k - 1).factorial:ℝ))*z^(2*k+1)):=by ring
    _=(101/100:ℝ)*z^2*(2*Real.sqrt (A*B)):=by rw [hAB_eq];ring
    _<=(101/100:ℝ)*z^2*(A+B):=mul_le_mul_of_nonneg_left hamgm (by positivity)
  refine h1.trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  have hsumA:∑ k ∈ Icc 12 m,(z^2/3)^(k - 1)/((k - 1).factorial:ℝ)<=Real.exp (z^2/3):=by
   have hre:∑ k ∈ Icc 12 m,(z^2/3)^(k - 1)/((k - 1).factorial:ℝ) =
     ∑ r ∈ Icc 11 (m - 1),(z^2/3)^r/(r.factorial:ℝ):=by
    refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
    ·
     intro k hk;rw [mem_Icc] at hk ⊢;omega
    ·
     intro k1 hk1 k2 hk2 h;simp only [Finset.mem_coe,mem_Icc] at hk1 hk2;dsimp only at h;omega
    ·
     intro r hr;simp only [Finset.mem_coe,mem_Icc] at hr
     exact ⟨r+1,Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega,by omega⟩),by dsimp only;omega⟩
    ·
     intro k _;rfl
   rw [hre]
   refine (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by
    rw [mem_Icc] at hr;rw [mem_range];omega) (fun _ _ _ => by positivity)).trans
    (Real.sum_le_exp_of_nonneg (by positivity) (m+1))
  have hsumB:∑ k ∈ Icc 12 m,(z^2/3)^k/(k.factorial:ℝ)<=Real.exp (z^2/3):=by
   refine (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
    rw [mem_Icc] at hk;rw [mem_range];omega) (fun _ _ _ => by positivity)).trans
    (Real.sum_le_exp_of_nonneg (by positivity) (m+1))
  calc
   (101/100:ℝ)*z^2 *
     ((∑ k ∈ Icc 12 m,(z^2/3)^(k - 1)/((k - 1).factorial:ℝ)) +
      ∑ k ∈ Icc 12 m,(z^2/3)^k/(k.factorial:ℝ))
    ≤ (101/100:ℝ)*z^2*(Real.exp (z^2/3)+Real.exp (z^2/3)) :=
     mul_le_mul_of_nonneg_left (add_le_add hsumA hsumB) (by positivity)
   _=(101/100:ℝ)*2*z^2*Real.exp (z^2/3):=by ring
 have hpart:∑ j ∈ Icc 25 m,M_coeff j*z^j =
   (∑ j ∈ (Icc 25 m).filter Even,M_coeff j*z^j) +
   (∑ j ∈ (Icc 25 m).filter (fun j => ¬Even j),M_coeff j*z^j) :=
  (Finset.sum_filter_add_sum_filter_not (Icc 25 m) Even _).symm
 rw [hpart];linarith
private lemma fact_le_Gamma_three_half_err (k:ℕ) :
  ((3*k+2).factorial:ℝ)<=Real.Gamma (3*(k:ℝ)+7/2):=by
 induction k with
 | zero =>
  simp only [zero_add,Nat.cast_zero,mul_zero]
  rw [show (7/2:ℝ)=5/2+1 by norm_num,Real.Gamma_add_one (by norm_num),
   show (5/2:ℝ)=3/2+1 by norm_num,Real.Gamma_add_one (by norm_num),
   show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),
   Real.Gamma_one_half_eq]
  have hsqpi:(16/10:ℝ)<=Real.sqrt Real.pi:=by
   rw [show (16/10:ℝ)=Real.sqrt ((16/10:ℝ)^2) by rw [Real.sqrt_sq (by norm_num)]]
   exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  norm_num [Nat.factorial];linarith
 | succ k ih =>
  have harg:3*((k+1:ℕ):ℝ)+7/2=(3*(k:ℝ)+7/2)+3:=by push_cast;ring
  rw [harg,Gamma_add_three (by positivity)]
  have hfac:((3*(k+1)+2).factorial:ℝ) =
    ((3*k+5:ℕ):ℝ)*((3*k+4:ℕ):ℝ)*((3*k+3:ℕ):ℝ)*((3*k+2).factorial:ℝ):=by
   have:(3*(k+1)+2).factorial=(3*k+5)*(3*k+4)*(3*k+3)*(3*k+2).factorial:=by
    rw [show 3*(k+1)+2=(3*k+4)+1 by omega,Nat.factorial_succ,
     show 3*k+4=(3*k+3)+1 by omega,Nat.factorial_succ,
     show 3*k+3=(3*k+2)+1 by omega,Nat.factorial_succ];ring
   exact_mod_cast this
  rw [hfac]
  push_cast
  have h1:(3*(k:ℝ)+5)*(3*(k:ℝ)+4)*(3*(k:ℝ)+3) ≤
    (3*(k:ℝ)+7/2+2)*(3*(k:ℝ)+7/2+1)*(3*(k:ℝ)+7/2):=by
   have ha:3*(k:ℝ)+5<=3*(k:ℝ)+7/2+2:=by linarith
   have hb:3*(k:ℝ)+4<=3*(k:ℝ)+7/2+1:=by linarith
   have hc:3*(k:ℝ)+3<=3*(k:ℝ)+7/2:=by linarith
   exact mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity)) hc (by positivity) (by positivity)
  exact mul_le_mul h1 ih (by positivity) (by positivity)
lemma err_coeff_le (j:ℕ) (hj:1<=j) :
  (2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2) ≤
   (100:ℝ)^j/(((j - 1)/2).factorial:ℝ):=by
 rcases eq_or_lt_of_le hj with rfl | hj2
 ·
  simp only [Nat.cast_one,Nat.sub_self,Nat.factorial_zero,Nat.zero_div,pow_one,mul_one,div_one]
  rw [show ((3:ℝ) - 2)/2=1/2 by norm_num,Real.Gamma_one_half_eq]
  have h1:(1:ℝ)<=Real.sqrt Real.pi:=by
   rw [← Real.sqrt_one];exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  rw [div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)];linarith
 ·
  rcases Nat.even_or_odd j with ⟨d,hd⟩ | ⟨d,hd⟩
  ·
   obtain ⟨k,rfl⟩:∃ k,d=k+1:=⟨d - 1,by omega⟩
   have hj_eq:j=2*k+2:=by omega
   have harg:(3*(j:ℝ) - 2)/2=((3*k+1:ℕ):ℝ)+1:=by rw [hj_eq];push_cast;ring
   rw [harg,Real.Gamma_nat_eq_factorial,hj_eq,show (2*k+2 - 1)/2=k by omega,
    show 2*k+2 - 1=2*k+1 by omega]
   have hchoose:((2*k+1).factorial:ℝ)*(k.factorial:ℝ)<=((3*k+1).factorial:ℝ):=by
    have hch:=Nat.choose_mul_factorial_mul_factorial (show k<=3*k+1 by omega)
    have hpos:1<=Nat.choose (3*k+1) k:=Nat.choose_pos (by omega)
    have hnat:(2*k+1).factorial*k.factorial<=(3*k+1).factorial:=by
     rw [show 3*k+1 - k=2*k+1 by omega] at hch
     nlinarith
    exact_mod_cast hnat
   have hpow:(2/25:ℝ)*(25:ℝ)^(2*k+2)<=(100:ℝ)^(2*k+2):=by
    have:(25:ℝ)^(2*k+2)<=(100:ℝ)^(2*k+2):=pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hnn:(0:ℝ)<=(25:ℝ)^(2*k+2):=by positivity
    linarith
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   calc
    (2/25:ℝ)*(25:ℝ)^(2*k+2)*((2*k+1).factorial:ℝ)*(k.factorial:ℝ)
     = ((2/25:ℝ)*(25:ℝ)^(2*k+2))*(((2*k+1).factorial:ℝ)*(k.factorial:ℝ)):=by ring
    _<=(100:ℝ)^(2*k+2)*((3*k+1).factorial:ℝ) :=
      mul_le_mul hpow hchoose (by positivity) (by positivity)
  ·
   obtain ⟨k,rfl⟩:∃ k,d=k+1:=⟨d - 1,by omega⟩
   have hj_eq:j=2*k+3:=by omega
   have harg:(3*(j:ℝ) - 2)/2=3*(k:ℝ)+7/2:=by rw [hj_eq];push_cast;ring
   rw [harg,hj_eq,show (2*k+3 - 1)/2=k+1 by omega,show 2*k+3 - 1=2*k+2 by omega]
   have hG:=fact_le_Gamma_three_half_err k
   have hchoose:((2*k+2).factorial:ℝ)*(k.factorial:ℝ)<=((3*k+2).factorial:ℝ):=by
    have hch:=Nat.choose_mul_factorial_mul_factorial (show k<=3*k+2 by omega)
    have hpos:1<=Nat.choose (3*k+2) k:=Nat.choose_pos (by omega)
    have hnat:(2*k+2).factorial*k.factorial<=(3*k+2).factorial:=by
     rw [show 3*k+2 - k=2*k+2 by omega] at hch
     nlinarith
    exact_mod_cast hnat
   have hk_pow:((k:ℝ)+1)<=(4:ℝ)^(2*k+3):=by
    have hnat:∀ n:ℕ,n+1<=4^(2*n+3):=fun n => by
     induction n with
     | zero => norm_num
     | succ n ihn =>
      rw [show 2*(n+1)+3=(2*n+3)+2 by omega,pow_add]
      have hge:1<=4^(2*n+3):=Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    exact_mod_cast hnat k
   have hpow:(2/25:ℝ)*(25:ℝ)^(2*k+3)*((k:ℝ)+1)<=(100:ℝ)^(2*k+3):=by
    have h100:(100:ℝ)^(2*k+3)=(25:ℝ)^(2*k+3)*(4:ℝ)^(2*k+3):=by
     rw [← mul_pow];norm_num
    rw [h100]
    calc
     (2/25:ℝ)*(25:ℝ)^(2*k+3)*((k:ℝ)+1)
      ≤ (25:ℝ)^(2*k+3)*((k:ℝ)+1):=by nlinarith [show (0:ℝ)<=(25:ℝ)^(2*k+3)*((k:ℝ)+1) by positivity]
     _<=(25:ℝ)^(2*k+3)*(4:ℝ)^(2*k+3):=mul_le_mul_of_nonneg_left hk_pow (by positivity)
   rw [div_le_div_iff₀ (Real.Gamma_pos_of_pos (by positivity)) (by positivity),
    Nat.factorial_succ k,Nat.cast_mul,Nat.cast_succ]
   calc
    (2/25:ℝ)*(25:ℝ)^(2*k+3)*((2*k+2).factorial:ℝ)*(((k:ℝ)+1)*(k.factorial:ℝ))
     = ((2/25:ℝ)*(25:ℝ)^(2*k+3)*((k:ℝ)+1))*(((2*k+2).factorial:ℝ)*(k.factorial:ℝ)):=by ring
    _<=(100:ℝ)^(2*k+3)*((3*k+2).factorial:ℝ) :=
      mul_le_mul hpow hchoose (by positivity) (by positivity)
    _<=(100:ℝ)^(2*k+3)*Real.Gamma (3*(k:ℝ)+7/2) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
lemma err_sum_upper (m:ℕ) {z:ℝ} (hz:0<=z) :
  ∑ j ∈ Icc 1 m,((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ) /
    Real.Gamma ((3*(j:ℝ) - 2)/2))*z^(j - 1) ≤
   100*(1+100*z)*Real.exp ((100*z)^2):=by
 have h1:∑ j ∈ Icc 1 m,((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ) /
    Real.Gamma ((3*(j:ℝ) - 2)/2))*z^(j - 1) ≤
   ∑ j ∈ Icc 1 m,(100:ℝ)^j/(((j - 1)/2).factorial:ℝ)*z^(j - 1) :=
  Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (err_coeff_le j (mem_Icc.mp hj).1) (by positivity)
 refine h1.trans ?_
 have hpart:=(Finset.sum_filter_add_sum_filter_not (Icc 1 m) Odd
  (fun j => (100:ℝ)^j/(((j - 1)/2).factorial:ℝ)*z^(j - 1))).symm
 rw [hpart]
 have hodd:∑ j ∈ (Icc 1 m).filter Odd,(100:ℝ)^j/(((j - 1)/2).factorial:ℝ)*z^(j - 1) ≤
   100*Real.exp ((100*z)^2):=by
  have hre:∑ j ∈ (Icc 1 m).filter Odd,(100:ℝ)^j/(((j - 1)/2).factorial:ℝ)*z^(j - 1) =
    ∑ k ∈ ((Icc 1 m).filter Odd).image (fun j => (j - 1)/2),
     100*(((100*z)^2)^k/(k.factorial:ℝ)):=by
   rw [Finset.sum_image]
   ·
    apply Finset.sum_congr rfl;intro j hj
    simp only [mem_filter,mem_Icc] at hj
    rcases hj.2 with ⟨k,hk⟩
    have hdiv:(j - 1)/2=k:=by omega
    rw [hdiv,hk,show 2*k+1 - 1=2*k by omega,pow_succ',mul_pow,pow_mul,pow_mul]
    ring
   ·
    intro a ha b hb hab
    dsimp only at hab
    simp only [Finset.mem_coe,mem_filter,mem_Icc] at ha hb
    rcases ha.2 with ⟨x,hx⟩;rcases hb.2 with ⟨y,hy⟩;omega
  rw [hre,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
   obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hk
   simp only [mem_filter,mem_Icc] at hj;rw [mem_range];omega) (fun _ _ _ => by positivity)).trans
   (Real.sum_le_exp_of_nonneg (by positivity) (m+1))
 have heven:∑ j ∈ (Icc 1 m).filter (fun j => ¬Odd j),(100:ℝ)^j/(((j - 1)/2).factorial:ℝ)*z^(j - 1) ≤
   100*(100*z)*Real.exp ((100*z)^2):=by
  have hre:∑ j ∈ (Icc 1 m).filter (fun j => ¬Odd j),(100:ℝ)^j/(((j - 1)/2).factorial:ℝ)*z^(j - 1) =
    ∑ k ∈ ((Icc 1 m).filter (fun j => ¬Odd j)).image (fun j => (j - 1)/2),
     100*(100*z)*(((100*z)^2)^k/(k.factorial:ℝ)):=by
   rw [Finset.sum_image]
   ·
    apply Finset.sum_congr rfl;intro j hj
    simp only [mem_filter,mem_Icc,Nat.not_odd_iff_even] at hj
    rcases hj.2 with ⟨x,hx⟩
    obtain ⟨k,rfl⟩:∃ k,x=k+1:=⟨x - 1,by omega⟩
    have hdiv:(j - 1)/2=k:=by omega
    have hj2:j=2*k+2:=by omega
    rw [hdiv,hj2,show 2*k+2 - 1=2*k+1 by omega,pow_add (100:ℝ) (2*k) 2,
     pow_succ z (2*k),mul_pow,pow_mul,pow_mul]
    ring
   ·
    intro a ha b hb hab
    dsimp only at hab
    simp only [Finset.mem_coe,mem_filter,mem_Icc,Nat.not_odd_iff_even] at ha hb
    rcases ha.2 with ⟨x,hx⟩;rcases hb.2 with ⟨y,hy⟩;omega
  rw [hre,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
   obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hk
   simp only [mem_filter,mem_Icc] at hj;rw [mem_range];omega) (fun _ _ _ => by positivity)).trans
   (Real.sum_le_exp_of_nonneg (by positivity) (m+1))
 linarith
theorem b_master_upper
  {bR:ℕ->ℕ->ℝ} {U_coeff:ℕ->ℕ->ℝ} {A:ℕ->ℝ}
  (hb_sum:∀ m y:ℕ,bR m y=∑ j ∈ range (m+1),(y:ℝ)^(m - j)*U_coeff j (m - j))
  (hU0:∀ m:ℕ,U_coeff 0 m=(4:ℝ)^m*rf (1/2) m/(m.factorial:ℝ)/((m:ℝ)+1))
  (hUj:∀ j n:ℕ,1<=j →
   U_coeff j n ≤
    (2:ℝ)^(j+1)*A j*((4:ℝ)^n*rf ((3*(j:ℝ) - 1)/2) n/(n.factorial:ℝ)) +
    (1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ) *
     ((4:ℝ)^n*rf ((3*(j:ℝ) - 2)/2) n/(n.factorial:ℝ)))
  (hA1:A 1=1)
  (hA_nn:∀ j:ℕ,0<=A j)
  (hA_sharp:∀ j:ℕ,2<=j->A j<=(3:ℝ)^j*((j - 1).factorial:ℝ)/Real.pi)
  (m y:ℕ) (hm:1<=m) (hy:1<=y) :
  let z:ℝ:=(m:ℝ)^(3/2:ℝ)/(y:ℝ)
  bR m y ≤
   ((4*(y:ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
    (1+Real.sqrt Real.pi*z +
     (101/100:ℝ)*4*z^2*Real.exp (z^2/3) +
     (∑ j ∈ Icc 2 24,M_coeff j*z^j) +
     Real.sqrt Real.pi*((m:ℝ)/(y:ℝ))*(100*(1+100*z)*Real.exp ((100*z)^2))):=by
 intro z
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr hm
 have hy_pos:(0:ℝ) < (y:ℝ):=Nat.cast_pos.mpr hy
 have hz_nn:0<=z:=by positivity
 rw [hb_sum m y,Finset.sum_range_succ']
 simp only [Nat.sub_zero]
 have hterm0:(y:ℝ)^m*U_coeff 0 m<=(4*(y:ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ)):=by
  rw [hU0 m,mul_pow]
  have hc:=catalan_upper m hm
  calc
   (y:ℝ)^m*((4:ℝ)^m*rf (1/2) m/(m.factorial:ℝ)/((m:ℝ)+1))
    = (4:ℝ)^m*(y:ℝ)^m*(rf (1/2) m/(m.factorial:ℝ)/((m:ℝ)+1)):=by ring
   _<=(4:ℝ)^m*(y:ℝ)^m*(1/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) :=
     mul_le_mul_of_nonneg_left hc (by positivity)
   _=(4:ℝ)^m*(y:ℝ)^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ)):=by ring
 have hreidx:∑ j ∈ range m,(y:ℝ)^(m - (j+1))*U_coeff (j+1) (m - (j+1)) =
   ∑ j ∈ Icc 1 m,(y:ℝ)^(m - j)*U_coeff j (m - j):=by
  refine Finset.sum_nbij (fun j => j+1) ?_ ?_ ?_ ?_
  ·
   intro j hj;rw [mem_range] at hj;rw [mem_Icc];omega
  ·
   intro j1 _ j2 _ h;dsimp only at h;omega
  ·
   intro j hj;simp only [Finset.mem_coe,mem_Icc] at hj
   exact ⟨j - 1,Finset.mem_coe.mpr (mem_range.mpr (by omega)),by dsimp only;omega⟩
  ·
   intro _ _;rfl
 rw [hreidx]
 have hpow_split:∀ j ∈ Icc 1 m,
   (y:ℝ)^(m - j)*(4:ℝ)^(m - j)=(4*(y:ℝ))^m/((4:ℝ)^j*(y:ℝ)^j):=by
  intro j hj;rw [mem_Icc] at hj
  have:(4*(y:ℝ))^m=(4*(y:ℝ))^(m - j)*(4*(y:ℝ))^j:=by
   rw [← pow_add,show m - j+j=m by omega]
  rw [this,mul_pow,mul_pow]
  field_simp [show (4:ℝ)^j≠0 by positivity,show (y:ℝ)^j≠0 by positivity]
 have hzm_pow:∀ j:ℕ,1<=j →
   (m:ℝ)^((3*(j:ℝ) - 3)/2)/(y:ℝ)^j=z^j/(m:ℝ)^(3/2:ℝ):=by
  intro j hj
  dsimp only [z]
  rw [div_pow,← Real.rpow_natCast ((m:ℝ)^(3/2:ℝ)),← Real.rpow_mul hm_pos.le,
   show (3/2:ℝ)*(j:ℝ)=(3*(j:ℝ) - 3)/2+3/2 by ring,
   Real.rpow_add hm_pos]
  have hne1:(m:ℝ)^(3/2:ℝ)≠0:=(Real.rpow_pos_of_pos hm_pos _).ne'
  have hne2:(y:ℝ)^j≠0:=pow_ne_zero _ hy_pos.ne'
  field_simp [hne1,hne2]
 have hzm_err:∀ j:ℕ,1<=j →
   (m:ℝ)^((3*(j:ℝ) - 4)/2)/(y:ℝ)^j =
    ((m:ℝ)/(y:ℝ))*z^(j - 1)/(m:ℝ)^(3/2:ℝ):=by
  intro j hj
  dsimp only [z]
  have hj1:((j - 1:ℕ):ℝ)=(j:ℝ) - 1:=by rw [Nat.cast_sub hj];simp
  have hyj:(y:ℝ)^j=(y:ℝ)*(y:ℝ)^(j - 1):=by
   conv_lhs => rw [show j=(j - 1)+1 by omega,pow_succ']
  rw [div_pow,← Real.rpow_natCast ((m:ℝ)^(3/2:ℝ)),← Real.rpow_mul hm_pos.le,hj1,hyj]
  have hexp:(m:ℝ)*(m:ℝ)^((3/2:ℝ)*((j:ℝ) - 1)) =
    (m:ℝ)^((3*(j:ℝ) - 4)/2)*(m:ℝ)^(3/2:ℝ):=by
   conv_lhs => arg 1;rw [← Real.rpow_one (m:ℝ)]
   rw [← Real.rpow_add hm_pos,← Real.rpow_add hm_pos]
   congr 1;ring
  have hne1:(m:ℝ)^(3/2:ℝ)≠0:=(Real.rpow_pos_of_pos hm_pos _).ne'
  have hne2:(y:ℝ)^(j - 1)≠0:=pow_ne_zero _ hy_pos.ne'
  rw [div_mul_div_comm,div_div,div_eq_div_iff (by positivity) (by positivity)]
  calc
   (m:ℝ)^((3*(j:ℝ) - 4)/2)*((y:ℝ)*(y:ℝ)^(j - 1)*(m:ℝ)^(3/2:ℝ))
    = ((m:ℝ)^((3*(j:ℝ) - 4)/2)*(m:ℝ)^(3/2:ℝ))*((y:ℝ)*(y:ℝ)^(j - 1)):=by ring
   _=((m:ℝ)*(m:ℝ)^((3/2:ℝ)*((j:ℝ) - 1)))*((y:ℝ)*(y:ℝ)^(j - 1)):=by rw [hexp]
   _=(m:ℝ)*(m:ℝ)^((3/2:ℝ)*((j:ℝ) - 1))*((y:ℝ)*(y:ℝ)^(j - 1)):=by ring
 have hterm_j:∀ j ∈ Icc 1 m,
   (y:ℝ)^(m - j)*U_coeff j (m - j) ≤
    ((4*(y:ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
     ((if j=1 then Real.sqrt Real.pi*z else M_coeff j*z^j) +
      Real.sqrt Real.pi*((m:ℝ)/(y:ℝ)) *
       ((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ) /
        Real.Gamma ((3*(j:ℝ) - 2)/2))*z^(j - 1)):=by
  intro j hj
  have hj':=mem_Icc.mp hj
  have h1:=mul_le_mul_of_nonneg_left (hUj j (m - j) hj'.1) (by positivity:(0:ℝ)<=(y:ℝ)^(m - j))
  refine h1.trans ?_
  have hs1:0 < (3*(j:ℝ) - 1)/2:=by
   have:(1:ℝ)<=(j:ℝ):=by exact_mod_cast hj'.1
   linarith
  have hs2:0 < (3*(j:ℝ) - 2)/2:=by
   have:(1:ℝ)<=(j:ℝ):=by exact_mod_cast hj'.1
   linarith
  rw [rf_eq_Gamma_div hs1,rf_eq_Gamma_div hs2]
  have hGm1:=Gamma_div_fact_le_main hj'.1 hj'.2
  have hGm2:=Gamma_div_fact_le_err hj'.1 hj'.2
  have hG1_pos:0 < Real.Gamma ((3*(j:ℝ) - 1)/2):=Real.Gamma_pos_of_pos hs1
  have hG2_pos:0 < Real.Gamma ((3*(j:ℝ) - 2)/2):=Real.Gamma_pos_of_pos hs2
  have hA_j_nn:0<=A j:=hA_nn j
  have hp:=hpow_split j hj
  have hpart_main:(y:ℝ)^(m - j)*((2:ℝ)^(j+1)*A j *
    ((4:ℝ)^(m - j)*(Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 1)/2) /
     Real.Gamma ((3*(j:ℝ) - 1)/2))/((m - j).factorial:ℝ))) ≤
    ((4*(y:ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
     (if j=1 then Real.sqrt Real.pi*z else M_coeff j*z^j):=by
   have hre1:(y:ℝ)^(m - j)*((2:ℝ)^(j+1)*A j *
     ((4:ℝ)^(m - j)*(Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 1)/2) /
      Real.Gamma ((3*(j:ℝ) - 1)/2))/((m - j).factorial:ℝ))) =
     ((4*(y:ℝ))^m/(y:ℝ)^j)*((2:ℝ)^(j+1)*A j/((4:ℝ)^j*Real.Gamma ((3*(j:ℝ) - 1)/2))) *
      (Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 1)/2)/((m - j).factorial:ℝ)):=by
    rw [show (y:ℝ)^(m - j)*((2:ℝ)^(j+1)*A j *
      ((4:ℝ)^(m - j)*(Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 1)/2) /
       Real.Gamma ((3*(j:ℝ) - 1)/2))/((m - j).factorial:ℝ))) =
      ((y:ℝ)^(m - j)*(4:ℝ)^(m - j))*((2:ℝ)^(j+1)*A j/Real.Gamma ((3*(j:ℝ) - 1)/2)) *
       (Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 1)/2)/((m - j).factorial:ℝ)) by ring,hp]
    ring
   rw [hre1]
   have hA_bd:(2:ℝ)^(j+1)*A j/((4:ℝ)^j*Real.Gamma ((3*(j:ℝ) - 1)/2)) ≤
     (1/Real.sqrt Real.pi)*(if j=1 then Real.sqrt Real.pi else M_coeff j):=by
    split_ifs with hj1
    ·
     subst hj1;rw [hA1];norm_num [Real.Gamma_one]
     rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']
    ·
     have hj2:2<=j:=by omega
     have hAs:=hA_sharp j hj2
     unfold M_coeff
     have hsp_ne:Real.sqrt Real.pi≠0:=(Real.sqrt_pos.mpr Real.pi_pos).ne'
     calc
      (2:ℝ)^(j+1)*A j/((4:ℝ)^j*Real.Gamma ((3*(j:ℝ) - 1)/2))
       ≤ (2:ℝ)^(j+1)*((3:ℝ)^j*((j - 1).factorial:ℝ)/Real.pi) /
         ((4:ℝ)^j*Real.Gamma ((3*(j:ℝ) - 1)/2)):=by
        apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAs (by positivity)) (by positivity)
      _=(1/Real.sqrt Real.pi) *
         ((2/Real.sqrt Real.pi)*(3/2:ℝ)^j*((j - 1).factorial:ℝ) /
          Real.Gamma ((3*(j:ℝ) - 1)/2)):=by
        rw [pow_succ',div_pow,show (4:ℝ)^j=(2:ℝ)^j*(2:ℝ)^j by rw [← mul_pow];norm_num]
        have h2j:(2:ℝ)^j≠0:=by positivity
        field_simp [hsp_ne,h2j,hG1_pos.ne',Real.pi_pos.ne']
        rw [Real.sq_sqrt Real.pi_pos.le]
   have hG_nn:0<=Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 1)/2)/((m - j).factorial:ℝ) :=
    div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
   have hcoeff_nn:0<=(1/Real.sqrt Real.pi)*(if j=1 then Real.sqrt Real.pi else M_coeff j):=by
    split_ifs
    ·
     positivity
    ·
     exact mul_nonneg (by positivity) (M_coeff_nonneg j hj'.1)
   calc
    ((4*(y:ℝ))^m/(y:ℝ)^j)*((2:ℝ)^(j+1)*A j/((4:ℝ)^j*Real.Gamma ((3*(j:ℝ) - 1)/2))) *
      (Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 1)/2)/((m - j).factorial:ℝ))
     ≤ ((4*(y:ℝ))^m/(y:ℝ)^j) *
       ((1/Real.sqrt Real.pi)*(if j=1 then Real.sqrt Real.pi else M_coeff j)) *
       (m:ℝ)^((3*(j:ℝ) - 3)/2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA_bd (by positivity)) hGm1 hG_nn (by positivity)
    _=(4*(y:ℝ))^m/Real.sqrt Real.pi *
       ((m:ℝ)^((3*(j:ℝ) - 3)/2)/(y:ℝ)^j) *
       (if j=1 then Real.sqrt Real.pi else M_coeff j):=by ring
    _=((4*(y:ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
       (if j=1 then Real.sqrt Real.pi*z else M_coeff j*z^j):=by
      rw [hzm_pow j hj'.1];split_ifs with hj1
      ·
       subst hj1;simp only [pow_one];ring
      ·
       ring
  have hpart_err:(y:ℝ)^(m - j)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ) *
    ((4:ℝ)^(m - j)*(Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 2)/2) /
     Real.Gamma ((3*(j:ℝ) - 2)/2))/((m - j).factorial:ℝ))) ≤
    ((4*(y:ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
     (Real.sqrt Real.pi*((m:ℝ)/(y:ℝ)) *
      ((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ) /
       Real.Gamma ((3*(j:ℝ) - 2)/2))*z^(j - 1)):=by
   have hre2:(y:ℝ)^(m - j)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ) *
     ((4:ℝ)^(m - j)*(Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 2)/2) /
      Real.Gamma ((3*(j:ℝ) - 2)/2))/((m - j).factorial:ℝ))) =
     ((4*(y:ℝ))^m/(y:ℝ)^j) *
      ((1/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2)) *
      (Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 2)/2)/((m - j).factorial:ℝ)):=by
    have h100:(100:ℝ)^j=(25:ℝ)^j*(4:ℝ)^j:=by rw [← mul_pow];norm_num
    rw [show (y:ℝ)^(m - j)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ) *
      ((4:ℝ)^(m - j)*(Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 2)/2) /
       Real.Gamma ((3*(j:ℝ) - 2)/2))/((m - j).factorial:ℝ))) =
      ((y:ℝ)^(m - j)*(4:ℝ)^(m - j)) *
       ((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2)) *
       (Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 2)/2)/((m - j).factorial:ℝ)) by ring,hp,h100]
    field_simp [show (4:ℝ)^j≠0 by positivity,show (y:ℝ)^j≠0 by positivity,hG2_pos.ne']
   rw [hre2]
   calc
    ((4*(y:ℝ))^m/(y:ℝ)^j) *
      ((1/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2)) *
      (Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 2)/2)/((m - j).factorial:ℝ))
     ≤ ((4*(y:ℝ))^m/(y:ℝ)^j) *
       ((1/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2)) *
       (2*(m:ℝ)^((3*(j:ℝ) - 4)/2)) :=
      mul_le_mul_of_nonneg_left hGm2 (by positivity)
    _=(4*(y:ℝ))^m*((m:ℝ)^((3*(j:ℝ) - 4)/2)/(y:ℝ)^j) *
       ((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2)):=by ring
    _=((4*(y:ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
       (Real.sqrt Real.pi*((m:ℝ)/(y:ℝ)) *
        ((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ) /
         Real.Gamma ((3*(j:ℝ) - 2)/2))*z^(j - 1)):=by
      rw [hzm_err j hj'.1]
      have hsp_ne:Real.sqrt Real.pi≠0:=(Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hsp_ne]
  rw [mul_add] at *
  linarith
 have hsum_j:=Finset.sum_le_sum hterm_j
 rw [← Finset.mul_sum,Finset.sum_add_distrib] at hsum_j
 have hsum_main:∑ j ∈ Icc 1 m,(if j=1 then Real.sqrt Real.pi*z else M_coeff j*z^j) ≤
   Real.sqrt Real.pi*z+(101/100:ℝ)*4*z^2*Real.exp (z^2/3) +
    ∑ j ∈ Icc 2 24,M_coeff j*z^j:=by
  have hsplit1:Icc 1 m=insert 1 (Icc 2 m):=by ext j;simp only [mem_Icc,mem_insert];omega
  rw [hsplit1,Finset.sum_insert (by simp)]
  simp only [↓reduceIte]
  have hcongr:∑ j ∈ Icc 2 m,(if j=1 then Real.sqrt Real.pi*z else M_coeff j*z^j) =
    ∑ j ∈ Icc 2 m,M_coeff j*z^j:=by
   apply Finset.sum_congr rfl;intro j hj;rw [if_neg (by have:=(mem_Icc.mp hj).1;omega)]
  rw [hcongr]
  linarith [M_sum_upper m hz_nn]
 have hsum_err:∑ j ∈ Icc 1 m,
   Real.sqrt Real.pi*((m:ℝ)/(y:ℝ)) *
    ((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2))*z^(j - 1) ≤
   Real.sqrt Real.pi*((m:ℝ)/(y:ℝ))*(100*(1+100*z)*Real.exp ((100*z)^2)):=by
  have hpull:∑ j ∈ Icc 1 m,
    Real.sqrt Real.pi*((m:ℝ)/(y:ℝ)) *
     ((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2))*z^(j - 1) =
    Real.sqrt Real.pi*((m:ℝ)/(y:ℝ)) *
     ∑ j ∈ Icc 1 m,((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ) /
      Real.Gamma ((3*(j:ℝ) - 2)/2))*z^(j - 1):=by
   rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
  rw [hpull]
  exact mul_le_mul_of_nonneg_left (err_sum_upper m hz_nn) (by positivity)
 calc
  (∑ j ∈ Icc 1 m,(y:ℝ)^(m - j)*U_coeff j (m - j))+(y:ℝ)^m*U_coeff 0 m
   ≤ ((4*(y:ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
     ((∑ j ∈ Icc 1 m,(if j=1 then Real.sqrt Real.pi*z else M_coeff j*z^j)) +
      ∑ j ∈ Icc 1 m,Real.sqrt Real.pi*((m:ℝ)/(y:ℝ)) *
      ((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2))*z^(j - 1)) +
    (4*(y:ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ)):=add_le_add hsum_j hterm0
  _<=((4*(y:ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
     ((Real.sqrt Real.pi*z+(101/100:ℝ)*4*z^2*Real.exp (z^2/3) +
      ∑ j ∈ Icc 2 24,M_coeff j*z^j) +
      Real.sqrt Real.pi*((m:ℝ)/(y:ℝ))*(100*(1+100*z)*Real.exp ((100*z)^2))) +
    (4*(y:ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ)):=by
     gcongr
  _=_:=by ring
lemma rf_one_eq_fact (n:ℕ):rf 1 n=(n.factorial:ℝ):=by
 induction n with
 | zero => simp [rf_zero]
 | succ n ih =>
  rw [rf_succ,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  ring
lemma rf_half_le_fact (n:ℕ):rf (1/2) n<=(n.factorial:ℝ):=by
 rw [← rf_one_eq_fact]
 unfold rf
 exact Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => by linarith)
lemma M_coeff_le_pow {j:ℕ} (hj:2<=j):M_coeff j<=2*(3/2:ℝ)^j:=by
 have hG_ge:((j - 1).factorial:ℝ)<=Real.Gamma ((3*(j:ℝ) - 1)/2):=by
  rcases Nat.even_or_odd j with ⟨d,hd⟩ | ⟨d,hd⟩
  ·
   obtain ⟨k,rfl⟩:∃ k,d=k+1:=⟨d - 1,by omega⟩
   have hj_eq:j=2*k+2:=by omega
   rw [hj_eq,show 2*k+2 - 1=2*k+1 by omega,
    show (3*((2*k+2:ℕ):ℝ) - 1)/2=3*(k:ℝ)+5/2 by push_cast;ring]
   clear hj hj_eq hd
   induction k with
   | zero =>
    simp only [zero_add,Nat.cast_zero,mul_zero]
    rw [show (5/2:ℝ)=3/2+1 by norm_num,Real.Gamma_add_one (by norm_num),
     show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),
     Real.Gamma_one_half_eq]
    have hsqpi:(16/10:ℝ)<=Real.sqrt Real.pi:=by
     rw [show (16/10:ℝ)=Real.sqrt ((16/10:ℝ)^2) by rw [Real.sqrt_sq (by norm_num)]]
     exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    norm_num [Nat.factorial];linarith
   | succ k ih =>
    have harg:3*((k+1:ℕ):ℝ)+5/2=(3*(k:ℝ)+5/2)+3:=by push_cast;ring
    rw [harg,Gamma_add_three (by positivity)]
    have hfac:((2*(k+1)+1).factorial:ℝ) =
      ((2*k+3:ℕ):ℝ)*((2*k+2:ℕ):ℝ)*((2*k+1).factorial:ℝ):=by
     have:(2*(k+1)+1).factorial=(2*k+3)*(2*k+2)*(2*k+1).factorial:=by
      rw [show 2*(k+1)+1=(2*k+2)+1 by omega,Nat.factorial_succ,
       show 2*k+2=(2*k+1)+1 by omega,Nat.factorial_succ];ring
     exact_mod_cast this
    rw [hfac];push_cast
    have h1:(2*(k:ℝ)+3)*(2*(k:ℝ)+2) ≤
      (3*(k:ℝ)+5/2+2)*(3*(k:ℝ)+5/2+1)*(3*(k:ℝ)+5/2):=by
     have hk0:(0:ℝ)<=(k:ℝ):=Nat.cast_nonneg k
     have hquad:(2*(k:ℝ)+3)*(2*(k:ℝ)+2) ≤
       (3*(k:ℝ)+5/2+2)*(3*(k:ℝ)+5/2+1):=by nlinarith
     have hge1:(1:ℝ)<=3*(k:ℝ)+5/2:=by linarith
     calc
      (2*(k:ℝ)+3)*(2*(k:ℝ)+2)
       = (2*(k:ℝ)+3)*(2*(k:ℝ)+2)*1:=(mul_one _).symm
      _<=(3*(k:ℝ)+5/2+2)*(3*(k:ℝ)+5/2+1)*(3*(k:ℝ)+5/2) :=
        mul_le_mul hquad hge1 (by norm_num) (by positivity)
    exact mul_le_mul h1 ih (by positivity) (by positivity)
  ·
   obtain ⟨k,rfl⟩:∃ k,d=k+1:=⟨d - 1,by omega⟩
   have hj_eq:j=2*k+3:=by omega
   rw [hj_eq,show 2*k+3 - 1=2*k+2 by omega,
    show (3*((2*k+3:ℕ):ℝ) - 1)/2=((3*k+3:ℕ):ℝ)+1 by push_cast;ring,
    Real.Gamma_nat_eq_factorial]
   exact_mod_cast Nat.factorial_le (by omega:2*k+2<=3*k+3)
 unfold M_coeff
 have h1:(1:ℝ)<=Real.sqrt Real.pi:=by
  rw [← Real.sqrt_one];exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
 have hG_pos:0 < Real.Gamma ((3*(j:ℝ) - 1)/2):=by
  apply Real.Gamma_pos_of_pos
  have:(2:ℝ)<=(j:ℝ):=by exact_mod_cast hj
  linarith
 have hdiv:((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 1)/2)<=1 :=
  (div_le_one hG_pos).mpr hG_ge
 have h2pi:2/Real.sqrt Real.pi<=2:=by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)];linarith
 calc
  (2/Real.sqrt Real.pi)*(3/2:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 1)/2)
   = (2/Real.sqrt Real.pi)*(3/2:ℝ)^j*(((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 1)/2)):=by ring
  _<=2*(3/2:ℝ)^j*1 :=
    mul_le_mul (mul_le_mul_of_nonneg_right h2pi (by positivity)) hdiv (by positivity) (by positivity)
  _=2*(3/2:ℝ)^j:=mul_one _
private lemma exp_le_one_add_add_two_sq {u:ℝ} (hu0:0<=u) (hu1:u<=1) :
  Real.exp u<=1+u+2*u^2:=by
 let g:ℝ->ℝ:=fun x => Real.exp x - 1 - x - 2*x^2
 let g':ℝ->ℝ:=fun x => Real.exp x - 1 - 4*x
 have hg1:∀ x,HasDerivAt g (g' x) x:=fun x => by
  have h1:=((Real.hasDerivAt_exp x).sub_const 1).fun_sub (hasDerivAt_id x)
  have h2:HasDerivAt (fun t => 2*t^2) (4*x) x:=by
   simpa using ((hasDerivAt_pow 2 x).const_mul 2).congr_deriv (by ring)
  exact h1.fun_sub h2
 have hg2:∀ x,HasDerivAt g' (Real.exp x - 4) x:=fun x => by
  have h2:HasDerivAt (fun t => 4*t) 4 x:=by simpa using (hasDerivAt_id x).const_mul 4
  exact ((Real.hasDerivAt_exp x).sub_const 1).fun_sub h2
 have hexp1:Real.exp 1<=4:=by linarith [Real.exp_one_lt_d9]
 have hg'_le:∀ x ∈ Set.Icc (0:ℝ) 1,g' x<=0:=fun x hx => by
  have ha:AntitoneOn g' (Set.Icc 0 1):=by
   apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
   ·
    exact fun t _ => (hg2 t).continuousAt.continuousWithinAt
   ·
    exact fun t _ => (hg2 t).differentiableAt.differentiableWithinAt
   ·
    intro t ht;rw [interior_Icc] at ht;rw [(hg2 t).deriv]
    have:=Real.exp_le_exp.mpr ht.2.le;linarith
  have:=ha ⟨le_rfl,by norm_num⟩ hx hx.1
  simpa [g'] using this
 have ha:AntitoneOn g (Set.Icc 0 1):=by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
  ·
   exact fun t _ => (hg1 t).continuousAt.continuousWithinAt
  ·
   exact fun t _ => (hg1 t).differentiableAt.differentiableWithinAt
  ·
   intro t ht;rw [interior_Icc] at ht;rw [(hg1 t).deriv]
   exact hg'_le t ⟨ht.1.le,ht.2.le⟩
 have:=ha ⟨le_rfl,by norm_num⟩ ⟨hu0,hu1⟩ hu0
 simp only [g,Real.exp_zero,sub_self,mul_zero,zero_pow (by norm_num:2≠0)] at this
 linarith
set_option maxHeartbeats 800000 in
theorem b_local_R_upper
  {bR:ℕ->ℕ->ℝ} {U_coeff:ℕ->ℕ->ℝ} {A:ℕ->ℝ}
  (hb_sum:∀ m y:ℕ,bR m y=∑ j ∈ range (m+1),(y:ℝ)^(m - j)*U_coeff j (m - j))
  (hU0:∀ m:ℕ,U_coeff 0 m=(4:ℝ)^m*rf (1/2) m/(m.factorial:ℝ)/((m:ℝ)+1))
  (hUj:∀ j n:ℕ,1<=j →
   U_coeff j n ≤
    (2:ℝ)^(j+1)*A j*((4:ℝ)^n*rf ((3*(j:ℝ) - 1)/2) n/(n.factorial:ℝ)) +
    (1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ) *
     ((4:ℝ)^n*rf ((3*(j:ℝ) - 2)/2) n/(n.factorial:ℝ)))
  (hU1_nn:∀ n:ℕ,0<=U_coeff 1 n)
  (hA1:A 1=1)
  (_hA_nn:∀ j:ℕ,0<=A j)
  (hA_sharp:∀ j:ℕ,2<=j->A j<=(3:ℝ)^j*((j - 1).factorial:ℝ)/Real.pi) :
  ∃ C_loc:ℝ,0 < C_loc∧∀ s y:ℕ,2<=s->1<=y->(s:ℝ)^(3/2:ℝ)<=(y:ℝ) →
   bR (s - 1) (y+1)/((y:ℝ)^(s - 1)*U_coeff 0 (s - 1)) ≤
    1+(((s:ℝ) - 1)+U_coeff 1 (s - 2)/U_coeff 0 (s - 1))/(y:ℝ) +
     C_loc*(s:ℝ)^3/(y:ℝ)^2:=by
 let C_M:ℝ:=(101/100:ℝ)*4*Real.exp 1+23*(2*(3/2:ℝ)^24)
 let C_E:ℝ:=Real.sqrt Real.pi*(100*101*Real.exp ((100:ℝ)^2))
 refine ⟨14+18*(C_M+C_E),by positivity,?_⟩
 intro s y hs hy hsy
 set m:=s - 1
 have hm1:1<=m:=by omega
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr hm1
 have hs_pos:(0:ℝ) < (s:ℝ):=Nat.cast_pos.mpr (by omega)
 have hy_pos:(0:ℝ) < (y:ℝ):=Nat.cast_pos.mpr hy
 have hy1_pos:(0:ℝ) < ((y+1:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
 have hs_eq:(s:ℝ)=(m:ℝ)+1:=by
  have:s=m+1:=by omega
  exact_mod_cast this
 have hs_le_s32:(s:ℝ)<=(s:ℝ)^(3/2:ℝ):=by
  have hs1:(1:ℝ)<=(s:ℝ):=by exact_mod_cast (by omega:1<=s)
  conv_lhs => rw [← Real.rpow_one (s:ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
 have hs_le_y:(s:ℝ)<=(y:ℝ):=hs_le_s32.trans hsy
 have hU0_lo:(1/2:ℝ)*(4:ℝ)^m/(s:ℝ)^(3/2:ℝ)<=U_coeff 0 m:=by
  rw [hU0 m,hs_eq]
  have hcl:=catalan_lower m
  calc
   (1/2:ℝ)*(4:ℝ)^m/((m:ℝ)+1)^(3/2:ℝ)
    = (4:ℝ)^m*((1/2:ℝ)/((m:ℝ)+1)^(3/2:ℝ)):=by ring
   _<=(4:ℝ)^m*(rf (1/2) m/(m.factorial:ℝ)/((m:ℝ)+1)) :=
     mul_le_mul_of_nonneg_left hcl (by positivity)
   _=(4:ℝ)^m*rf (1/2) m/(m.factorial:ℝ)/((m:ℝ)+1):=by ring
 have hU0_pos:0 < U_coeff 0 m:=lt_of_lt_of_le (by positivity) hU0_lo
 have hD_pos:0 < (y:ℝ)^m*U_coeff 0 m:=mul_pos (pow_pos hy_pos m) hU0_pos
 have hb_split:bR m (y+1) =
   ((y+1:ℕ):ℝ)^m*U_coeff 0 m +
   ((y+1:ℕ):ℝ)^(m - 1)*U_coeff 1 (m - 1) +
   ∑ j ∈ Icc 2 m,((y+1:ℕ):ℝ)^(m - j)*U_coeff j (m - j):=by
  rw [hb_sum m (y+1),Finset.sum_range_succ']
  simp only [Nat.sub_zero]
  have hm_sub:m=(m - 1)+1:=by omega
  conv_lhs => arg 1;rw [hm_sub,Finset.sum_range_succ']
  simp only [Nat.zero_add,← hm_sub]
  have hre:∑ k ∈ range (m - 1),((y+1:ℕ):ℝ)^(m - (k+1+1))*U_coeff (k+1+1) (m - (k+1+1)) =
    ∑ j ∈ Icc 2 m,((y+1:ℕ):ℝ)^(m - j)*U_coeff j (m - j):=by
   refine Finset.sum_nbij (fun k => k+2) ?_ ?_ ?_ ?_
   ·
    intro k hk;rw [mem_range] at hk;rw [mem_Icc];omega
   ·
    intro k1 _ k2 _ h;dsimp only at h;omega
   ·
    intro j hj;simp only [Finset.mem_coe,mem_Icc] at hj
    exact ⟨j - 2,Finset.mem_coe.mpr (mem_range.mpr (by omega)),by dsimp only;omega⟩
   ·
    intro k _;rfl
  rw [hre];ring
 have h1y_pow:∀ k:ℕ,(k:ℝ)<=(y:ℝ) →
   (((y+1:ℕ):ℝ)/(y:ℝ))^k<=1+(k:ℝ)/(y:ℝ)+2*((k:ℝ)/(y:ℝ))^2:=by
  intro k hky
  have hbase:((y+1:ℕ):ℝ)/(y:ℝ)<=Real.exp (1/(y:ℝ)):=by
   rw [Nat.cast_succ,add_div,div_self hy_pos.ne',add_comm]
   exact Real.add_one_le_exp (1/(y:ℝ))
  have hpow:(((y+1:ℕ):ℝ)/(y:ℝ))^k<=Real.exp ((k:ℝ)/(y:ℝ)):=by
   calc
    (((y+1:ℕ):ℝ)/(y:ℝ))^k
     ≤ (Real.exp (1/(y:ℝ)))^k:=pow_le_pow_left₀ (by positivity) hbase k
    _=Real.exp ((k:ℝ)*(1/(y:ℝ))):=(Real.exp_nat_mul _ k).symm
    _=Real.exp ((k:ℝ)/(y:ℝ)):=by congr 1;ring
  exact hpow.trans (exp_le_one_add_add_two_sq (by positivity) ((div_le_one hy_pos).mpr hky))
 have hterm0:((y+1:ℕ):ℝ)^m*U_coeff 0 m/((y:ℝ)^m*U_coeff 0 m) ≤
   1+((s:ℝ) - 1)/(y:ℝ)+2*(s:ℝ)^3/(y:ℝ)^2:=by
  have heq:((y+1:ℕ):ℝ)^m*U_coeff 0 m/((y:ℝ)^m*U_coeff 0 m) =
    (((y+1:ℕ):ℝ)/(y:ℝ))^m:=by
   rw [div_pow];field_simp [hy_pos.ne',hU0_pos.ne']
  rw [heq]
  have hm_le_y:(m:ℝ)<=(y:ℝ):=by linarith
  refine (h1y_pow m hm_le_y).trans ?_
  have hm_eq:(m:ℝ)=(s:ℝ) - 1:=by linarith
  have hms3:(m:ℝ)^2<=(s:ℝ)^3:=by
   have hs1:(1:ℝ)<=(s:ℝ):=by exact_mod_cast (by omega:1<=s)
   have hm_le_s:(m:ℝ)<=(s:ℝ):=by linarith
   calc
    (m:ℝ)^2<=(s:ℝ)^2:=pow_le_pow_left₀ hm_pos.le hm_le_s 2
    _=(s:ℝ)^2*1:=(mul_one _).symm
    _<=(s:ℝ)^2*(s:ℝ):=mul_le_mul_of_nonneg_left hs1 (sq_nonneg _)
    _=(s:ℝ)^3:=by ring
  rw [hm_eq,div_pow]
  have hdiv:2*(((s:ℝ) - 1)^2/(y:ℝ)^2)<=2*(s:ℝ)^3/(y:ℝ)^2:=by
   rw [← mul_div_assoc];apply div_le_div_of_nonneg_right _ (by positivity)
   rw [← hm_eq];linarith
  linarith
 have hterm1:((y+1:ℕ):ℝ)^(m - 1)*U_coeff 1 (m - 1)/((y:ℝ)^m*U_coeff 0 m) ≤
   (U_coeff 1 (s - 2)/U_coeff 0 (s - 1))/(y:ℝ)+12*(s:ℝ)^3/(y:ℝ)^2:=by
  have hm_sub_eq:m - 1=s - 2:=by omega
  have hU1_le:U_coeff 1 (m - 1)<=8*(4:ℝ)^(m - 1):=by
   have h:=hUj 1 (m - 1) le_rfl
   rw [hA1] at h
   have hs1:(3*((1:ℕ):ℝ) - 1)/2=1:=by norm_num
   have hs2:(3*((1:ℕ):ℝ) - 2)/2=1/2:=by norm_num
   rw [hs1,hs2,rf_one_eq_fact] at h
   have hrf1:(4:ℝ)^(m - 1)*((m - 1).factorial:ℝ)/((m - 1).factorial:ℝ)=(4:ℝ)^(m - 1):=by
    field_simp [show ((m - 1).factorial:ℝ)≠0 by positivity]
   have hrf2:(4:ℝ)^(m - 1)*rf (1/2) (m - 1)/((m - 1).factorial:ℝ)<=(4:ℝ)^(m - 1):=by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (rf_half_le_fact (m - 1)) (by positivity)
   norm_num [Nat.factorial] at h
   linarith
  have hU1_div:U_coeff 1 (m - 1)/U_coeff 0 m<=4*(s:ℝ)^(3/2:ℝ):=by
   rw [div_le_iff₀ hU0_pos]
   have h4m:(4:ℝ)^m=4*(4:ℝ)^(m - 1):=by
    conv_lhs => rw [show m=(m - 1)+1 by omega,pow_succ']
   calc
    U_coeff 1 (m - 1)<=8*(4:ℝ)^(m - 1):=hU1_le
    _=4*(s:ℝ)^(3/2:ℝ)*((1/2:ℝ)*(4:ℝ)^m/(s:ℝ)^(3/2:ℝ)):=by
      rw [h4m];field_simp [show (s:ℝ)^(3/2:ℝ)≠0 by positivity];ring
    _<=4*(s:ℝ)^(3/2:ℝ)*U_coeff 0 m :=
      mul_le_mul_of_nonneg_left hU0_lo (by positivity)
  have hpow_le:(((y+1:ℕ):ℝ)/(y:ℝ))^(m - 1)<=1+3*(s:ℝ)/(y:ℝ):=by
   have hm1_le_y:((m - 1:ℕ):ℝ)<=(y:ℝ):=by
    have:((m - 1:ℕ):ℝ)<=(s:ℝ):=by exact_mod_cast (by omega:m - 1<=s)
    linarith
   have h:=h1y_pow (m - 1) hm1_le_y
   have hu1:((m - 1:ℕ):ℝ)/(y:ℝ)<=1:=(div_le_one hy_pos).mpr hm1_le_y
   have hu_s:((m - 1:ℕ):ℝ)/(y:ℝ)<=(s:ℝ)/(y:ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega:m - 1<=s)) hy_pos.le
   have hsq:(((m - 1:ℕ):ℝ)/(y:ℝ))^2<=((m - 1:ℕ):ℝ)/(y:ℝ):=by
    nlinarith [show 0<=((m - 1:ℕ):ℝ)/(y:ℝ) by positivity]
   linarith [show 3*(s:ℝ)/(y:ℝ)=3*((s:ℝ)/(y:ℝ)) by ring]
  have heq:((y+1:ℕ):ℝ)^(m - 1)*U_coeff 1 (m - 1)/((y:ℝ)^m*U_coeff 0 m) =
    (((y+1:ℕ):ℝ)/(y:ℝ))^(m - 1)*((U_coeff 1 (m - 1)/U_coeff 0 m)/(y:ℝ)):=by
   have hym:(y:ℝ)^m=(y:ℝ)*(y:ℝ)^(m - 1):=by
    conv_lhs => rw [show m=(m - 1)+1 by omega,pow_succ']
   rw [hym,div_pow];field_simp [hy_pos.ne',hU0_pos.ne']
  rw [heq,hm_sub_eq]
  have hnn:0<=(U_coeff 1 (s - 2)/U_coeff 0 m)/(y:ℝ):=div_nonneg (div_nonneg (hU1_nn _) hU0_pos.le) hy_pos.le
  have h1:(((y+1:ℕ):ℝ)/(y:ℝ))^(m - 1)*((U_coeff 1 (s - 2)/U_coeff 0 m)/(y:ℝ)) ≤
    (1+3*(s:ℝ)/(y:ℝ))*((U_coeff 1 (s - 2)/U_coeff 0 m)/(y:ℝ)) :=
   mul_le_mul_of_nonneg_right hpow_le hnn
  refine h1.trans ?_
  rw [add_mul,one_mul]
  have hs52:(s:ℝ)*(s:ℝ)^(3/2:ℝ)<=(s:ℝ)^3:=by
   have hs1:(1:ℝ)<=(s:ℝ):=by exact_mod_cast (by omega:1<=s)
   rw [show (s:ℝ)*(s:ℝ)^(3/2:ℝ)=(s:ℝ)^(5/2:ℝ) by
    conv_lhs => arg 1;rw [← Real.rpow_one (s:ℝ)]
    rw [← Real.rpow_add hs_pos];norm_num,
    show (s:ℝ)^3=(s:ℝ)^(3:ℝ) by norm_cast]
   exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
  have h2:3*(s:ℝ)/(y:ℝ)*((U_coeff 1 (s - 2)/U_coeff 0 m)/(y:ℝ))<=12*(s:ℝ)^3/(y:ℝ)^2:=by
   calc
    3*(s:ℝ)/(y:ℝ)*((U_coeff 1 (s - 2)/U_coeff 0 m)/(y:ℝ))
     ≤ 3*(s:ℝ)/(y:ℝ)*((4*(s:ℝ)^(3/2:ℝ))/(y:ℝ)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← hm_sub_eq]
      exact div_le_div_of_nonneg_right hU1_div hy_pos.le
    _=12*((s:ℝ)*(s:ℝ)^(3/2:ℝ))/(y:ℝ)^2:=by ring
    _<=12*(s:ℝ)^3/(y:ℝ)^2:=by gcongr
  linarith
 have hterm2:(∑ j ∈ Icc 2 m,((y+1:ℕ):ℝ)^(m - j)*U_coeff j (m - j))/((y:ℝ)^m*U_coeff 0 m) ≤
   18*(C_M+C_E)*(s:ℝ)^3/(y:ℝ)^2:=by
  set y':ℕ:=y+1
  set z:ℝ:=(m:ℝ)^(3/2:ℝ)/(y':ℝ)
  have hz_nn:0<=z:=by positivity
  have hz_le1:z<=1:=by
   dsimp only [z,y']
   rw [div_le_one hy1_pos]
   have hm32:(m:ℝ)^(3/2:ℝ)<=(s:ℝ)^(3/2:ℝ) :=
    Real.rpow_le_rpow hm_pos.le (by linarith) (by norm_num)
   have hy_le:(y:ℝ)<=((y+1:ℕ):ℝ):=by push_cast;linarith
   linarith
  have hsum_j2:∑ j ∈ Icc 2 m,(y':ℝ)^(m - j)*U_coeff j (m - j) ≤
    ((4*(y':ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
     (C_M*z^2+C_E*((m:ℝ)/(y':ℝ))*z):=by
   have hterm_j:∀ j ∈ Icc 2 m,
     (y':ℝ)^(m - j)*U_coeff j (m - j) ≤
      ((4*(y':ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
       (M_coeff j*z^j +
        Real.sqrt Real.pi*((m:ℝ)/(y':ℝ)) *
         ((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ) /
          Real.Gamma ((3*(j:ℝ) - 2)/2))*z^(j - 1)):=by
    intro j hj
    have hj':=mem_Icc.mp hj
    have hj1:1<=j:=by omega
    have h1:=mul_le_mul_of_nonneg_left (hUj j (m - j) hj1) (by positivity:(0:ℝ)<=(y':ℝ)^(m - j))
    refine h1.trans ?_
    have hs1:0 < (3*(j:ℝ) - 1)/2:=by
     have:(2:ℝ)<=(j:ℝ):=by exact_mod_cast hj'.1
     linarith
    have hs2:0 < (3*(j:ℝ) - 2)/2:=by
     have:(2:ℝ)<=(j:ℝ):=by exact_mod_cast hj'.1
     linarith
    rw [rf_eq_Gamma_div hs1,rf_eq_Gamma_div hs2]
    have hGm1:=Gamma_div_fact_le_main hj1 hj'.2
    have hGm2:=Gamma_div_fact_le_err hj1 hj'.2
    have hG1_pos:0 < Real.Gamma ((3*(j:ℝ) - 1)/2):=Real.Gamma_pos_of_pos hs1
    have hG2_pos:0 < Real.Gamma ((3*(j:ℝ) - 2)/2):=Real.Gamma_pos_of_pos hs2
    have hp:(y':ℝ)^(m - j)*(4:ℝ)^(m - j)=(4*(y':ℝ))^m/((4:ℝ)^j*(y':ℝ)^j):=by
     have:(4*(y':ℝ))^m=(4*(y':ℝ))^(m - j)*(4*(y':ℝ))^j:=by
      rw [← pow_add,show m - j+j=m by omega]
     rw [this,mul_pow,mul_pow]
     field_simp [show (4:ℝ)^j≠0 by positivity,show (y':ℝ)^j≠0 by positivity]
    have hzm_pow:(m:ℝ)^((3*(j:ℝ) - 3)/2)/(y':ℝ)^j=z^j/(m:ℝ)^(3/2:ℝ):=by
     dsimp only [z]
     rw [div_pow,← Real.rpow_natCast ((m:ℝ)^(3/2:ℝ)),← Real.rpow_mul hm_pos.le,
      show (3/2:ℝ)*(j:ℝ)=(3*(j:ℝ) - 3)/2+3/2 by ring,Real.rpow_add hm_pos]
     field_simp [show (m:ℝ)^(3/2:ℝ)≠0 by positivity,show (y':ℝ)^j≠0 by positivity]
    have hzm_err:(m:ℝ)^((3*(j:ℝ) - 4)/2)/(y':ℝ)^j =
      ((m:ℝ)/(y':ℝ))*z^(j - 1)/(m:ℝ)^(3/2:ℝ):=by
     dsimp only [z]
     have hj_sub:((j - 1:ℕ):ℝ)=(j:ℝ) - 1:=by rw [Nat.cast_sub hj1];simp
     have hyj:(y':ℝ)^j=(y':ℝ)*(y':ℝ)^(j - 1):=by
      conv_lhs => rw [show j=(j - 1)+1 by omega,pow_succ']
     rw [div_pow,← Real.rpow_natCast ((m:ℝ)^(3/2:ℝ)),← Real.rpow_mul hm_pos.le,hj_sub,hyj]
     have hexp:(m:ℝ)*(m:ℝ)^((3/2:ℝ)*((j:ℝ) - 1)) =
       (m:ℝ)^((3*(j:ℝ) - 4)/2)*(m:ℝ)^(3/2:ℝ):=by
      conv_lhs => arg 1;rw [← Real.rpow_one (m:ℝ)]
      rw [← Real.rpow_add hm_pos,← Real.rpow_add hm_pos];congr 1;ring
     rw [div_mul_div_comm,div_div,div_eq_div_iff (by positivity) (by positivity)]
     calc
      (m:ℝ)^((3*(j:ℝ) - 4)/2)*((y':ℝ)*(y':ℝ)^(j - 1)*(m:ℝ)^(3/2:ℝ))
       = ((m:ℝ)^((3*(j:ℝ) - 4)/2)*(m:ℝ)^(3/2:ℝ))*((y':ℝ)*(y':ℝ)^(j - 1)):=by ring
      _=((m:ℝ)*(m:ℝ)^((3/2:ℝ)*((j:ℝ) - 1)))*((y':ℝ)*(y':ℝ)^(j - 1)):=by rw [hexp]
      _=(m:ℝ)*(m:ℝ)^((3/2:ℝ)*((j:ℝ) - 1))*((y':ℝ)*(y':ℝ)^(j - 1)):=by ring
    have hpart_main:(y':ℝ)^(m - j)*((2:ℝ)^(j+1)*A j *
      ((4:ℝ)^(m - j)*(Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 1)/2) /
       Real.Gamma ((3*(j:ℝ) - 1)/2))/((m - j).factorial:ℝ))) ≤
      ((4*(y':ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ)))*(M_coeff j*z^j):=by
     have hre1:(y':ℝ)^(m - j)*((2:ℝ)^(j+1)*A j *
       ((4:ℝ)^(m - j)*(Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 1)/2) /
        Real.Gamma ((3*(j:ℝ) - 1)/2))/((m - j).factorial:ℝ))) =
       ((4*(y':ℝ))^m/(y':ℝ)^j)*((2:ℝ)^(j+1)*A j/((4:ℝ)^j*Real.Gamma ((3*(j:ℝ) - 1)/2))) *
        (Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 1)/2)/((m - j).factorial:ℝ)):=by
      rw [show (y':ℝ)^(m - j)*((2:ℝ)^(j+1)*A j *
        ((4:ℝ)^(m - j)*(Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 1)/2) /
         Real.Gamma ((3*(j:ℝ) - 1)/2))/((m - j).factorial:ℝ))) =
        ((y':ℝ)^(m - j)*(4:ℝ)^(m - j))*((2:ℝ)^(j+1)*A j/Real.Gamma ((3*(j:ℝ) - 1)/2)) *
         (Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 1)/2)/((m - j).factorial:ℝ)) by ring,hp]
      ring
     rw [hre1]
     have hA_bd:(2:ℝ)^(j+1)*A j/((4:ℝ)^j*Real.Gamma ((3*(j:ℝ) - 1)/2)) ≤
       (1/Real.sqrt Real.pi)*M_coeff j:=by
      have hAs:=hA_sharp j hj'.1
      unfold M_coeff
      have hsp_ne:Real.sqrt Real.pi≠0:=(Real.sqrt_pos.mpr Real.pi_pos).ne'
      calc
       (2:ℝ)^(j+1)*A j/((4:ℝ)^j*Real.Gamma ((3*(j:ℝ) - 1)/2))
        ≤ (2:ℝ)^(j+1)*((3:ℝ)^j*((j - 1).factorial:ℝ)/Real.pi) /
          ((4:ℝ)^j*Real.Gamma ((3*(j:ℝ) - 1)/2)) :=
         div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAs (by positivity)) (by positivity)
       _=(1/Real.sqrt Real.pi) *
          ((2/Real.sqrt Real.pi)*(3/2:ℝ)^j*((j - 1).factorial:ℝ) /
           Real.Gamma ((3*(j:ℝ) - 1)/2)):=by
         rw [pow_succ',div_pow,show (4:ℝ)^j=(2:ℝ)^j*(2:ℝ)^j by rw [← mul_pow];norm_num]
         have h2j:(2:ℝ)^j≠0:=by positivity
         field_simp [hsp_ne,h2j,hG1_pos.ne',Real.pi_pos.ne']
         rw [Real.sq_sqrt Real.pi_pos.le]
     have hG_nn:0<=Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 1)/2)/((m - j).factorial:ℝ) :=
      div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
     have hMc_nn:0<=(1/Real.sqrt Real.pi)*M_coeff j :=
      mul_nonneg (by positivity) (M_coeff_nonneg j hj1)
     calc
      ((4*(y':ℝ))^m/(y':ℝ)^j)*((2:ℝ)^(j+1)*A j/((4:ℝ)^j*Real.Gamma ((3*(j:ℝ) - 1)/2))) *
        (Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 1)/2)/((m - j).factorial:ℝ))
       ≤ ((4*(y':ℝ))^m/(y':ℝ)^j)*((1/Real.sqrt Real.pi)*M_coeff j) *
         (m:ℝ)^((3*(j:ℝ) - 3)/2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA_bd (by positivity)) hGm1 hG_nn (by positivity)
      _=(4*(y':ℝ))^m/Real.sqrt Real.pi*((m:ℝ)^((3*(j:ℝ) - 3)/2)/(y':ℝ)^j)*M_coeff j:=by ring
      _=((4*(y':ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ)))*(M_coeff j*z^j):=by
        rw [hzm_pow];ring
    have hpart_err:(y':ℝ)^(m - j)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ) *
      ((4:ℝ)^(m - j)*(Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 2)/2) /
       Real.Gamma ((3*(j:ℝ) - 2)/2))/((m - j).factorial:ℝ))) ≤
      ((4*(y':ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
       (Real.sqrt Real.pi*((m:ℝ)/(y':ℝ)) *
        ((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2))*z^(j - 1)):=by
     have hre2:(y':ℝ)^(m - j)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ) *
       ((4:ℝ)^(m - j)*(Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 2)/2) /
        Real.Gamma ((3*(j:ℝ) - 2)/2))/((m - j).factorial:ℝ))) =
       ((4*(y':ℝ))^m/(y':ℝ)^j) *
        ((1/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2)) *
        (Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 2)/2)/((m - j).factorial:ℝ)):=by
      have h100:(100:ℝ)^j=(25:ℝ)^j*(4:ℝ)^j:=by rw [← mul_pow];norm_num
      rw [show (y':ℝ)^(m - j)*((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ) *
        ((4:ℝ)^(m - j)*(Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 2)/2) /
         Real.Gamma ((3*(j:ℝ) - 2)/2))/((m - j).factorial:ℝ))) =
        ((y':ℝ)^(m - j)*(4:ℝ)^(m - j)) *
         ((1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2)) *
         (Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 2)/2)/((m - j).factorial:ℝ)) by ring,hp,h100]
      field_simp [show (4:ℝ)^j≠0 by positivity,show (y':ℝ)^j≠0 by positivity,hG2_pos.ne']
     rw [hre2]
     calc
      ((4*(y':ℝ))^m/(y':ℝ)^j) *
        ((1/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2)) *
        (Real.Gamma (((m - j:ℕ):ℝ)+(3*(j:ℝ) - 2)/2)/((m - j).factorial:ℝ))
       ≤ ((4*(y':ℝ))^m/(y':ℝ)^j) *
         ((1/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2)) *
         (2*(m:ℝ)^((3*(j:ℝ) - 4)/2)) :=
        mul_le_mul_of_nonneg_left hGm2 (by positivity)
      _=(4*(y':ℝ))^m*((m:ℝ)^((3*(j:ℝ) - 4)/2)/(y':ℝ)^j) *
         ((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2)):=by ring
      _=((4*(y':ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
         (Real.sqrt Real.pi*((m:ℝ)/(y':ℝ)) *
          ((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2))*z^(j - 1)):=by
        rw [hzm_err]
        have hsp_ne:Real.sqrt Real.pi≠0:=(Real.sqrt_pos.mpr Real.pi_pos).ne'
        field_simp [hsp_ne]
    rw [mul_add] at *;linarith
   have hsum:=Finset.sum_le_sum hterm_j
   rw [← Finset.mul_sum,Finset.sum_add_distrib] at hsum
   refine hsum.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
   ·
    refine (M_sum_upper m hz_nn).trans ?_
    have hexp_le:Real.exp (z^2/3)<=Real.exp 1 :=
     Real.exp_le_exp.mpr (by nlinarith)
    have hfin:∑ j ∈ Icc 2 24,M_coeff j*z^j<=23*(2*(3/2:ℝ)^24)*z^2:=by
     calc
      ∑ j ∈ Icc 2 24,M_coeff j*z^j
       ≤ ∑ _j ∈ Icc 2 24,(2*(3/2:ℝ)^24)*z^2:=by
        apply Finset.sum_le_sum;intro j hj;rw [mem_Icc] at hj
        have hMc:M_coeff j<=2*(3/2:ℝ)^24 :=
         (M_coeff_le_pow hj.1).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) hj.2) (by norm_num))
        have hzj:z^j<=z^2:=pow_le_pow_of_le_one hz_nn hz_le1 hj.1
        exact mul_le_mul hMc hzj (by positivity) (by positivity)
      _=((Icc 2 24).card:ℝ)*((2*(3/2:ℝ)^24)*z^2):=by rw [Finset.sum_const,nsmul_eq_mul]
      _=23*(2*(3/2:ℝ)^24)*z^2:=by norm_num [Nat.card_Icc];ring
    have h1:(101/100:ℝ)*4*z^2*Real.exp (z^2/3) ≤
      (101/100:ℝ)*4*Real.exp 1*z^2:=by
     calc
      (101/100:ℝ)*4*z^2*Real.exp (z^2/3)
       ≤ (101/100:ℝ)*4*z^2*Real.exp 1:=mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _=(101/100:ℝ)*4*Real.exp 1*z^2:=by ring
    dsimp only [C_M];linarith
   ·
    have hpull:∑ j ∈ Icc 2 m,
      Real.sqrt Real.pi*((m:ℝ)/(y':ℝ)) *
       ((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2))*z^(j - 1) ≤
      Real.sqrt Real.pi*((m:ℝ)/(y':ℝ))*z *
       ∑ j ∈ Icc 1 m,((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ) /
        Real.Gamma ((3*(j:ℝ) - 2)/2))*(1:ℝ)^(j - 1):=by
     rw [Finset.mul_sum]
     refine (Finset.sum_le_sum fun j hj => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by simp only [mem_Icc] at hj ⊢;omega)
       (fun j hj _ => by
        have hj1:1<=j:=(mem_Icc.mp hj).1
        have hs2:0 < (3*(j:ℝ) - 2)/2:=by
         have:(1:ℝ)<=(j:ℝ):=by exact_mod_cast hj1
         linarith
        have:=Real.Gamma_pos_of_pos hs2
        positivity))
     have hj2:2<=j:=(mem_Icc.mp hj).1
     have hz_le:z^(j - 1)<=z*(1:ℝ)^(j - 1):=by
      rw [one_pow,mul_one]
      exact pow_le_pow_of_le_one hz_nn hz_le1 (by omega:1<=j - 1) |>.trans_eq (pow_one z)
     have hs2:0 < (3*(j:ℝ) - 2)/2:=by
      have:(2:ℝ)<=(j:ℝ):=by exact_mod_cast hj2
      linarith
     have:=Real.Gamma_pos_of_pos hs2
     calc
      Real.sqrt Real.pi*((m:ℝ)/(y':ℝ)) *
        ((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2))*z^(j - 1)
       ≤ Real.sqrt Real.pi*((m:ℝ)/(y':ℝ)) *
         ((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2))*(z*(1:ℝ)^(j - 1)) :=
        mul_le_mul_of_nonneg_left hz_le (by positivity)
      _=Real.sqrt Real.pi*((m:ℝ)/(y':ℝ))*z *
         (((2/25:ℝ)*(25:ℝ)^j*((j - 1).factorial:ℝ)/Real.Gamma ((3*(j:ℝ) - 2)/2))*(1:ℝ)^(j - 1)):=by ring
    refine hpull.trans ?_
    have herr:=err_sum_upper m (by norm_num:(0:ℝ)<=1)
    have h101:(100:ℝ)*(1+100*1)*Real.exp ((100*1)^2)=100*101*Real.exp ((100:ℝ)^2):=by norm_num
    rw [h101] at herr
    calc
     Real.sqrt Real.pi*((m:ℝ)/(y':ℝ))*z*_
      ≤ Real.sqrt Real.pi*((m:ℝ)/(y':ℝ))*z*(100*101*Real.exp ((100:ℝ)^2)) :=
       mul_le_mul_of_nonneg_left herr (by positivity)
     _=C_E*((m:ℝ)/(y':ℝ))*z:=by dsimp only [C_E];ring
  have hpref_le:((4*(y':ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ)))/((y:ℝ)^m*U_coeff 0 m)<=18:=by
   have h1:(y':ℝ)^m/(y:ℝ)^m<=3:=by
    rw [← div_pow]
    have hbase:(y':ℝ)/(y:ℝ)<=Real.exp (1/(y:ℝ)):=by
     dsimp only [y'];rw [Nat.cast_succ,add_div,div_self hy_pos.ne',add_comm]
     exact Real.add_one_le_exp (1/(y:ℝ))
    calc
     ((y':ℝ)/(y:ℝ))^m
      ≤ (Real.exp (1/(y:ℝ)))^m:=pow_le_pow_left₀ (by positivity) hbase m
     _=Real.exp ((m:ℝ)/(y:ℝ)):=by rw [← Real.exp_nat_mul];congr 1;ring
     _<=Real.exp 1:=Real.exp_le_exp.mpr ((div_le_one hy_pos).mpr (by linarith))
     _<=3:=by linarith [Real.exp_one_lt_d9]
   have h2':(s:ℝ)^(3/2:ℝ)/(m:ℝ)^(3/2:ℝ)<=3:=by
    have hnn:0<=(s:ℝ)^(3/2:ℝ)/(m:ℝ)^(3/2:ℝ):=by positivity
    suffices hsq:((s:ℝ)^(3/2:ℝ)/(m:ℝ)^(3/2:ℝ))^2<=3^2 by nlinarith
    rw [div_pow,← Real.rpow_natCast ((s:ℝ)^(3/2:ℝ)),← Real.rpow_mul hs_pos.le,
     ← Real.rpow_natCast ((m:ℝ)^(3/2:ℝ)),← Real.rpow_mul hm_pos.le,
     show (3/2:ℝ)*(2:ℕ)=(3:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_natCast,
     div_le_iff₀ (by positivity)]
    have hm1r:(1:ℝ)<=(m:ℝ):=by exact_mod_cast hm1
    have hsm:(s:ℝ)<=2*(m:ℝ):=by linarith
    calc
     (s:ℝ)^3<=(2*(m:ℝ))^3:=pow_le_pow_left₀ hs_pos.le hsm 3
     _=8*(m:ℝ)^3:=by ring
     _<=3^2*(m:ℝ)^3:=by nlinarith [pow_pos hm_pos 3]
   have h3:1/Real.sqrt Real.pi<=1:=by
    rw [div_le_one (Real.sqrt_pos.mpr Real.pi_pos)]
    rw [← Real.sqrt_one];exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
   have hdiv_step:((4*(y':ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ)))/((y:ℝ)^m*U_coeff 0 m) ≤
     ((4*(y':ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) /
      ((y:ℝ)^m*((1/2:ℝ)*(4:ℝ)^m/(s:ℝ)^(3/2:ℝ))) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hU0_lo (by positivity))
   refine hdiv_step.trans ?_
   have hsimp:((4*(y':ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) /
     ((y:ℝ)^m*((1/2:ℝ)*(4:ℝ)^m/(s:ℝ)^(3/2:ℝ))) =
     2*(1/Real.sqrt Real.pi)*((y':ℝ)^m/(y:ℝ)^m)*((s:ℝ)^(3/2:ℝ)/(m:ℝ)^(3/2:ℝ)):=by
    rw [mul_pow]
    have h4m:(4:ℝ)^m≠0:=by positivity
    have hym:(y:ℝ)^m≠0:=by positivity
    have hsp:Real.sqrt Real.pi≠0:=(Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hm32:(m:ℝ)^(3/2:ℝ)≠0:=by positivity
    have hs32:(s:ℝ)^(3/2:ℝ)≠0:=by positivity
    field_simp
   rw [hsimp]
   calc
    2*(1/Real.sqrt Real.pi)*((y':ℝ)^m/(y:ℝ)^m)*((s:ℝ)^(3/2:ℝ)/(m:ℝ)^(3/2:ℝ))
     ≤ 2*1*3*3:=by gcongr
    _=18:=by norm_num
  have hz2_le:z^2<=(s:ℝ)^3/(y:ℝ)^2:=by
   dsimp only [z,y']
   rw [div_pow,← Real.rpow_natCast ((m:ℝ)^(3/2:ℝ)),← Real.rpow_mul hm_pos.le,
    show (3/2:ℝ)*(2:ℕ)=(3:ℕ) by norm_num,Real.rpow_natCast]
   exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hm_pos.le (by linarith) 3) (by positivity)
    (pow_le_pow_left₀ hy_pos.le (by push_cast;linarith) 2)
  have hmz_le:((m:ℝ)/(y':ℝ))*z<=(s:ℝ)^3/(y:ℝ)^2:=by
   dsimp only [z,y']
   rw [div_mul_div_comm,← sq]
   have hm52:(m:ℝ)*(m:ℝ)^(3/2:ℝ)<=(s:ℝ)^3:=by
    have hm1r:(1:ℝ)<=(m:ℝ):=by exact_mod_cast hm1
    have h1:(m:ℝ)*(m:ℝ)^(3/2:ℝ)<=(m:ℝ)^3:=by
     rw [show (m:ℝ)*(m:ℝ)^(3/2:ℝ)=(m:ℝ)^(5/2:ℝ) by
      conv_lhs => arg 1;rw [← Real.rpow_one (m:ℝ)]
      rw [← Real.rpow_add hm_pos];norm_num,
      show (m:ℝ)^3=(m:ℝ)^(3:ℝ) by norm_cast]
     exact Real.rpow_le_rpow_of_exponent_le hm1r (by norm_num)
    exact h1.trans (pow_le_pow_left₀ hm_pos.le (by linarith) 3)
   exact div_le_div₀ (by positivity) hm52 (by positivity)
    (pow_le_pow_left₀ hy_pos.le (by push_cast;linarith) 2)
  calc
   (∑ j ∈ Icc 2 m,((y+1:ℕ):ℝ)^(m - j)*U_coeff j (m - j))/((y:ℝ)^m*U_coeff 0 m)
    ≤ (((4*(y':ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
      (C_M*z^2+C_E*((m:ℝ)/(y':ℝ))*z))/((y:ℝ)^m*U_coeff 0 m) :=
     div_le_div_of_nonneg_right hsum_j2 hD_pos.le
   _=(((4*(y':ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ)))/((y:ℝ)^m*U_coeff 0 m)) *
      (C_M*z^2+C_E*(((m:ℝ)/(y':ℝ))*z)):=by ring
   _<=18*(C_M*((s:ℝ)^3/(y:ℝ)^2)+C_E*((s:ℝ)^3/(y:ℝ)^2)):=by
     apply mul_le_mul hpref_le (add_le_add (mul_le_mul_of_nonneg_left hz2_le (by positivity))
      (mul_le_mul_of_nonneg_left hmz_le (by positivity))) (by positivity) (by norm_num)
   _=18*(C_M+C_E)*(s:ℝ)^3/(y:ℝ)^2:=by ring
 rw [hb_split,add_div,add_div]
 have hrhs:1+(((s:ℝ) - 1)+U_coeff 1 (s - 2)/U_coeff 0 (s - 1))/(y:ℝ) +
   (14+18*(C_M+C_E))*(s:ℝ)^3/(y:ℝ)^2 =
   (1+((s:ℝ) - 1)/(y:ℝ)+2*(s:ℝ)^3/(y:ℝ)^2) +
   ((U_coeff 1 (s - 2)/U_coeff 0 (s - 1))/(y:ℝ)+12*(s:ℝ)^3/(y:ℝ)^2) +
   (18*(C_M+C_E)*(s:ℝ)^3/(y:ℝ)^2):=by ring
 rw [hrhs]
 exact add_le_add (add_le_add hterm0 hterm1) hterm2
end S2
namespace S3
open Filter Real Stirling
noncomputable def tOfQ (q:ℝ):ℝ :=
 (2*(1+q) - Real.sqrt (4*q^2+2*q+1))/(1+2*q)
noncomputable def deltaOfQ (q:ℝ):ℝ :=
 1 - tOfQ q
noncomputable def qFun (t:ℝ):ℝ :=
 (1 - t)*(3 - t)/(2*t*(2 - t))
noncomputable def DFun (d:ℝ):ℝ :=
 (1+d)*(1+d+d^2)
noncomputable def zFun (t:ℝ):ℝ :=
 t*(2 - t)/4
noncomputable def hstar (m y:ℝ):ℝ :=
 zFun (tOfQ (m/y))/y
noncomputable def phi (m y:ℝ):ℝ :=
 if m=0 then 0 else -m*Real.log (hstar m y) - m - y*Real.log (tOfQ (m/y))
noncomputable def Lfun (m y:ℝ):ℝ :=
 phi m y+y*Real.log y - y
noncomputable def afun (m y:ℝ):ℝ :=
 Real.log (tOfQ (m/y)/y)+(3/2:ℝ)*Real.log (1 - tOfQ (m/y)) -
  (1/2:ℝ)*Real.log (DFun (1 - tOfQ (m/y)))
noncomputable def Wfun (m y:ℝ):ℝ :=
 4*Real.sqrt 2*Real.exp (Lfun m y+afun m y)/Real.Gamma y
noncomputable def Xfun (m y:ℝ):ℝ :=
 m*(1 - tOfQ (m/y))^2
noncomputable def Pfun (m d:ℝ):ℝ :=
 (2+d)/(2*m*(1+d+d^2))
noncomputable def Rfun (d s:ℝ):ℝ :=
 (1 - d^2)*s+d*(2+d)/2
noncomputable def Qfun (d s:ℝ):ℝ :=
 2*d^2*s^2 - 2*d*(1+d)*s+d*(2+2*d+d^2)/(2*(1+d))
noncomputable def Ffun (d:ℝ):ℝ :=
 (5/2:ℝ)+d/(2+d) - (3/2:ℝ)*d/(1+d) - (1/2:ℝ)*d*(1+2*d)/(1+d+d^2)
noncomputable def Bfun (m y s:ℝ):ℝ :=
 let d:=1 - tOfQ (m/y)
 let P:=Pfun m d
 (-P)*Rfun d s*Ffun d+s/m+(1/2:ℝ)*(P*Qfun d s)
noncomputable def epsFun (m y s:ℝ):ℝ :=
 (Lfun (m - s) (y+1) - Lfun m y)+(afun (m - s) (y+1) - afun m y) -
  (s*Real.log (hstar m y)+Real.log (y/tOfQ (m/y))) - Bfun m y s
lemma rad_pos {q:ℝ} (hq:0<=q):0 < 4*q^2+2*q+1:=by
 nlinarith
lemma deltaOfQ_eq {q:ℝ} (hq:0<=q) :
  deltaOfQ q=2*q/(1+Real.sqrt (4*q^2+2*q+1)):=by
 unfold deltaOfQ tOfQ
 have h12q:(0:ℝ) < 1+2*q:=by linarith
 have hrad:(0:ℝ) < 4*q^2+2*q+1:=rad_pos hq
 have hden:(0:ℝ) < 1+Real.sqrt (4*q^2+2*q+1):=by positivity
 have hsq:Real.sqrt (4*q^2+2*q+1)^2=4*q^2+2*q+1 :=
  Real.sq_sqrt hrad.le
 rw [one_sub_div h12q.ne',div_eq_div_iff h12q.ne' hden.ne']
 linear_combination hsq
lemma deltaOfQ_zero:deltaOfQ 0=0:=by
 rw [deltaOfQ_eq le_rfl];simp
lemma tOfQ_zero:tOfQ 0=1:=by
 unfold tOfQ;norm_num
lemma deltaOfQ_pos {q:ℝ} (hq:0 < q):0 < deltaOfQ q:=by
 rw [deltaOfQ_eq hq.le]
 have hrad:0 < 4*q^2+2*q+1:=rad_pos hq.le
 positivity
lemma deltaOfQ_lt_one {q:ℝ} (hq:0<=q):deltaOfQ q < 1:=by
 rw [deltaOfQ_eq hq]
 have hrad:0 < 4*q^2+2*q+1:=rad_pos hq
 have hden:0 < 1+Real.sqrt (4*q^2+2*q+1):=by positivity
 rw [div_lt_one hden]
 have hsq:(2*q)^2 < 4*q^2+2*q+1:=by nlinarith
 have hlt:2*q < Real.sqrt (4*q^2+2*q+1):=by
  conv_lhs => rw [← Real.sqrt_sq (by linarith:0<=2*q)]
  exact Real.sqrt_lt_sqrt (by positivity) hsq
 linarith
lemma tOfQ_mem {q:ℝ} (hq:0 < q):tOfQ q ∈ Set.Ioo (0:ℝ) 1:=by
 have hd0:=deltaOfQ_pos hq
 have hd1:=deltaOfQ_lt_one hq.le
 unfold deltaOfQ at hd0 hd1
 exact ⟨by linarith,by linarith⟩
lemma tOfQ_pos {q:ℝ} (hq:0 < q):0 < tOfQ q:=(tOfQ_mem hq).1
lemma tOfQ_lt_one {q:ℝ} (hq:0 < q):tOfQ q < 1:=(tOfQ_mem hq).2
lemma delta_bounds_of_q {q:ℝ} (hq:0<=q) :
  q/(1+q)<=deltaOfQ q∧deltaOfQ q<=2*q/(1+2*q):=by
 rw [deltaOfQ_eq hq]
 have hrad:0 < 4*q^2+2*q+1:=rad_pos hq
 have hden:0 < 1+Real.sqrt (4*q^2+2*q+1):=by positivity
 have hsq_hi:Real.sqrt (4*q^2+2*q+1)<=1+2*q:=by
  rw [← Real.sqrt_sq (by linarith:0<=1+2*q)]
  exact Real.sqrt_le_sqrt (by nlinarith)
 have hsq_lo:2*q<=Real.sqrt (4*q^2+2*q+1):=by
  conv_lhs => rw [← Real.sqrt_sq (by linarith:0<=2*q)]
  exact Real.sqrt_le_sqrt (by nlinarith)
 constructor
 ·
  rw [div_le_div_iff₀ (by linarith) hden];nlinarith
 ·
  rw [div_le_div_iff₀ hden (by linarith)];nlinarith
lemma tOfQ_quad {q:ℝ} (hq:0<=q) :
  (1+2*q)*(tOfQ q)^2 - 4*(1+q)*tOfQ q+3=0:=by
 unfold tOfQ
 have h12q:(0:ℝ) < 1+2*q:=by linarith
 have hrad:0<=4*q^2+2*q+1:=(rad_pos hq).le
 set s:=Real.sqrt (4*q^2+2*q+1)
 have hsq:s^2=4*q^2+2*q+1:=Real.sq_sqrt hrad
 field_simp [h12q.ne']
 linear_combination hsq
lemma qFun_tOfQ {q:ℝ} (hq:0 < q):qFun (tOfQ q)=q:=by
 unfold qFun
 have ht:=tOfQ_mem hq
 have hquad:=tOfQ_quad hq.le
 have hden:2*tOfQ q*(2 - tOfQ q)≠0:=by
  have h1:0 < tOfQ q:=ht.1
  have h2:0 < 2 - tOfQ q:=by linarith [ht.2]
  positivity
 rw [div_eq_iff hden]
 linear_combination hquad
lemma q_eq_delta_formula {q:ℝ} (hq:0 < q) :
  q=deltaOfQ q*(2+deltaOfQ q)/(2*(1 - deltaOfQ q^2)):=by
 have h:=qFun_tOfQ hq
 unfold qFun at h
 unfold deltaOfQ
 have h1:1 - (1 - tOfQ q)^2=tOfQ q*(2 - tOfQ q):=by ring
 have h2:2+(1 - tOfQ q)=3 - tOfQ q:=by ring
 rw [h1,h2,← mul_assoc]
 exact h.symm
lemma t_div_y_eq {m y:ℝ} (hm:0 < m) (hy:0 < y) :
  let d:=1 - tOfQ (m/y)
  tOfQ (m/y)/y=d*(2+d)/(2*m*(1+d)):=by
 intro d
 have hq:0 < m/y:=div_pos hm hy
 have ht:=tOfQ_mem hq
 have h1:=q_eq_delta_formula hq
 have hd_eq:deltaOfQ (m/y)=d:=rfl
 rw [hd_eq] at h1
 have h1d2:1 - d^2=tOfQ (m/y)*(1+d):=by dsimp only [d];ring
 rw [h1d2] at h1
 have h1d_pos:0 < 1+d:=by dsimp only [d];linarith [ht.2]
 field_simp [hm.ne',hy.ne',ht.1.ne',h1d_pos.ne'] at h1 ⊢
 linarith
lemma DFun_bounds {d:ℝ} (hd0:0<=d) (hd1:d<=1) :
  1<=DFun d∧DFun d<=6:=by
 unfold DFun
 constructor <;> nlinarith
lemma deltaOfQ_strictMono {q1 q2:ℝ} (hq1:0<=q1) (hlt:q1 < q2) :
  deltaOfQ q1 < deltaOfQ q2:=by
 have hq2:0<=q2:=by linarith
 rw [deltaOfQ_eq hq1,deltaOfQ_eq hq2]
 have hd1:0 < 1+Real.sqrt (4*q1^2+2*q1+1):=by positivity
 have hd2:0 < 1+Real.sqrt (4*q2^2+2*q2+1):=by positivity
 rw [div_lt_div_iff₀ hd1 hd2]
 have hr1:0<=4*q1^2+2*q1+1:=(rad_pos hq1).le
 have hr2:0<=4*q2^2+2*q2+1:=(rad_pos hq2).le
 have hkey:q1*Real.sqrt (4*q2^2+2*q2+1) < q2*Real.sqrt (4*q1^2+2*q1+1):=by
  have hsq:(q1*Real.sqrt (4*q2^2+2*q2+1))^2 <
    (q2*Real.sqrt (4*q1^2+2*q1+1))^2:=by
   rw [mul_pow,mul_pow,Real.sq_sqrt hr2,Real.sq_sqrt hr1]
   have hdiff:q2^2*(4*q1^2+2*q1+1) - q1^2*(4*q2^2+2*q2+1) =
     (q2 - q1)*(2*q1*q2+q1+q2):=by ring
   have hpos:0 < (q2 - q1)*(2*q1*q2+q1+q2):=mul_pos (by linarith) (by nlinarith)
   linarith
  have hnn1:0<=q1*Real.sqrt (4*q2^2+2*q2+1):=by positivity
  have hnn2:0<=q2*Real.sqrt (4*q1^2+2*q1+1):=by positivity
  nlinarith
 linarith
lemma deltaOfQ_mono {q1 q2:ℝ} (hq1:0<=q1) (hle:q1<=q2) :
  deltaOfQ q1<=deltaOfQ q2:=by
 rcases eq_or_lt_of_le hle with rfl | hlt
 ·
  exact le_rfl
 ·
  exact (deltaOfQ_strictMono hq1 hlt).le
lemma tOfQ_anti {q1 q2:ℝ} (hq1:0<=q1) (hle:q1<=q2) :
  tOfQ q2<=tOfQ q1:=by
 have:=deltaOfQ_mono hq1 hle
 unfold deltaOfQ at this;linarith
lemma deltaOfQ_scale_ge {c q:ℝ} (hc0:0 < c) (hc1:c<=1) (hq:0 < q) :
  c*deltaOfQ q<=deltaOfQ (c*q):=by
 rw [deltaOfQ_eq hq.le,deltaOfQ_eq (mul_pos hc0 hq).le]
 have hd1:0 < 1+Real.sqrt (4*q^2+2*q+1):=by positivity
 have hd2:0 < 1+Real.sqrt (4*(c*q)^2+2*(c*q)+1):=by positivity
 have hle:4*(c*q)^2+2*(c*q)+1<=4*q^2+2*q+1:=by
  have hc2:c^2<=1:=by nlinarith
  have h1:(c*q)^2<=q^2:=by rw [mul_pow];nlinarith [sq_nonneg q]
  nlinarith
 have hsq:Real.sqrt (4*(c*q)^2+2*(c*q)+1)<=Real.sqrt (4*q^2+2*q+1) :=
  Real.sqrt_le_sqrt hle
 rw [mul_div_assoc',div_le_div_iff₀ hd1 hd2]
 have h2cq:0 < 2*c*q:=by positivity
 nlinarith [show c*(2*q)=2*c*q by ring,show 2*(c*q)=2*c*q by ring]
lemma continuousOn_tOfQ:ContinuousOn tOfQ (Set.Ici 0):=by
 unfold tOfQ
 apply ContinuousOn.div
 ·
  exact ((continuous_const.add continuous_id).const_mul 2).continuousOn.sub
   (Continuous.continuousOn (by fun_prop))
 ·
  exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
 ·
  intro x hx;have:0<=x:=hx;linarith
lemma hasDerivAt_tOfQ {q:ℝ} (hq:0 < q) :
  HasDerivAt tOfQ
   (-(tOfQ q)^2*(1+deltaOfQ q)^2/(1+deltaOfQ q+deltaOfQ q^2)) q:=by
 have h12q:(0:ℝ) < 1+2*q:=by linarith
 have hrad:0 < 4*q^2+2*q+1:=rad_pos hq.le
 have hsr:0 < Real.sqrt (4*q^2+2*q+1):=Real.sqrt_pos.mpr hrad
 have hnum:HasDerivAt (fun x => 2*(1+x) - Real.sqrt (4*x^2+2*x+1))
   (2 - (8*q+2)/(2*Real.sqrt (4*q^2+2*q+1))) q:=by
  have h1:HasDerivAt (fun x => 2*(1+x)) 2 q:=by
   simpa using ((hasDerivAt_const q (1:ℝ)).fun_add (hasDerivAt_id q)).const_mul 2
  have h2:HasDerivAt (fun x => 4*x^2+2*x+1) (8*q+2) q:=by
   have ha:HasDerivAt (fun x => 4*x^2) (8*q) q:=by
    simpa [mul_assoc] using ((hasDerivAt_pow 2 q).const_mul 4).congr_deriv (by ring)
   have hb:HasDerivAt (fun x => 2*x) 2 q:=by simpa using (hasDerivAt_id q).const_mul 2
   simpa using (ha.fun_add hb).fun_add (hasDerivAt_const q (1:ℝ))
  exact h1.fun_sub (h2.sqrt hrad.ne')
 have hden:HasDerivAt (fun x => 1+2*x) 2 q:=by
  simpa using (hasDerivAt_const q (1:ℝ)).fun_add ((hasDerivAt_id q).const_mul 2)
 have hq':=hnum.fun_div hden h12q.ne'
 refine hq'.congr_deriv ?_
 set s:=Real.sqrt (4*q^2+2*q+1)
 have hs2:s^2=4*q^2+2*q+1:=Real.sq_sqrt hrad.le
 set t:=tOfQ q
 set d:=deltaOfQ q
 have ht_def:t=(2*(1+q) - s)/(1+2*q):=rfl
 have hd_def:d=1 - t:=rfl
 have ht_mem:=tOfQ_mem hq
 have h2t_pos:0 < 2 - t:=by linarith [ht_mem.2]
 have hd_pos:0 < d:=deltaOfQ_pos hq
 have hD_pos:0 < 1+d+d^2:=by nlinarith
 have hs_eq:s=2*(1+q) - (1+2*q)*t:=by
  have:(1+2*q)*t=2*(1+q) - s:=by rw [ht_def];field_simp [h12q.ne']
  linarith
 have hlhs_simp:((2 - (8*q+2)/(2*s))*(1+2*q) - (2*(1+q) - s)*2)/(1+2*q)^2 =
   (-2*s - 2*q+1)/((1+2*q)^2*s):=by
  field_simp [h12q.ne',hsr.ne']
  linear_combination 4*hs2
 rw [hlhs_simp]
 have ht_ne:t≠0:=ht_mem.1.ne'
 have hq_expr:q=(1 - t)*(3 - t)/(2*t*(2 - t)):=(qFun_tOfQ hq).symm
 have h12q_expr:1+2*q=(3 - 2*t)/(t*(2 - t)):=by
  rw [hq_expr];field_simp [ht_ne,h2t_pos.ne'];ring
 have hs_expr:s=(3 - 3*t+t^2)/(t*(2 - t)):=by
  rw [hs_eq,hq_expr];field_simp [ht_ne,h2t_pos.ne'];ring
 have hnum_expr : -2*s - 2*q+1 = -(3 - 2*t)^2/(t*(2 - t)):=by
  rw [hs_expr,hq_expr];field_simp [ht_ne,h2t_pos.ne'];ring
 have h32t_pos:0 < 3 - 2*t:=by linarith [ht_mem.2]
 have h33t_pos:0 < 3 - 3*t+t^2:=by nlinarith [ht_mem.1,ht_mem.2]
 rw [hnum_expr,h12q_expr,hs_expr,hd_def]
 field_simp [ht_ne,h2t_pos.ne',h32t_pos.ne',h33t_pos.ne',hD_pos.ne']
 ring
lemma hasDerivAt_deltaOfQ {q:ℝ} (hq:0 < q) :
  HasDerivAt deltaOfQ
   ((tOfQ q)^2*(1+deltaOfQ q)^2/(1+deltaOfQ q+deltaOfQ q^2)) q:=by
 have:=(hasDerivAt_const q (1:ℝ)).fun_sub (hasDerivAt_tOfQ hq)
 exact this.congr_deriv (by ring)
lemma tendsto_tOfQ_atTop:Tendsto tOfQ atTop (nhds 0):=by
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
  (tendsto_inv_atTop_zero:Tendsto (fun q:ℝ => q⁻¹) atTop (nhds 0)) ?_ ?_
 ·
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  exact (tOfQ_pos hq).le
 ·
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  have h1:=(delta_bounds_of_q hq.le).1
  unfold deltaOfQ at h1
  have hle:tOfQ q<=1/(1+q):=by
   have:q/(1+q)=1 - 1/(1+q):=by field_simp [show 1+q≠0 by linarith];ring
   linarith
  calc
   tOfQ q<=1/(1+q):=hle
   _<=1/q:=div_le_div_of_nonneg_left (by norm_num) hq (by linarith)
   _=q⁻¹:=one_div q
lemma neg_log_one_sub_ge_quartic {x:ℝ} (hx0:0<=x) (hx1:x < 1) :
  x+x^2/2+x^3/3+x^4/4 ≤ -Real.log (1 - x):=by
 let g:ℝ->ℝ:=fun u => -Real.log (1 - u) - (u+u^2/2+u^3/3+u^4/4)
 have hdg:∀ u ∈ Set.Icc (0:ℝ) x,HasDerivAt g (u^4/(1 - u)) u:=fun u hu => by
  have hu1:0 < 1 - u:=by linarith [hu.2]
  have h1:HasDerivAt (fun v => -Real.log (1 - v)) (1/(1 - u)) u:=by
   have ha:HasDerivAt (fun v => 1 - v) (-1) u:=by
    simpa using (hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id u)
   exact (ha.log hu1.ne').fun_neg.congr_deriv (by field_simp [hu1.ne'])
  have h2:HasDerivAt (fun v => v+v^2/2+v^3/3+v^4/4)
    (1+u+u^2+u^3) u:=by
   have ha:=hasDerivAt_id u
   have hb:HasDerivAt (fun v => v^2/2) u u:=by
    simpa using ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
   have hc:HasDerivAt (fun v => v^3/3) (u^2) u:=by
    simpa using ((hasDerivAt_pow 3 u).div_const 3).congr_deriv (by ring)
   have hd':HasDerivAt (fun v => v^4/4) (u^3) u:=by
    simpa using ((hasDerivAt_pow 4 u).div_const 4).congr_deriv (by ring)
   exact ((ha.fun_add hb).fun_add hc).fun_add hd'
  exact (h1.fun_sub h2).congr_deriv (by field_simp [hu1.ne'];ring)
 have hg_mono:MonotoneOn g (Set.Icc 0 x):=by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
  ·
   exact fun u hu => (hdg u hu).continuousAt.continuousWithinAt
  ·
   intro u hu;rw [interior_Icc] at hu
   exact (hdg u ⟨hu.1.le,hu.2.le⟩).differentiableAt.differentiableWithinAt
  ·
   intro u hu;rw [interior_Icc] at hu
   rw [(hdg u ⟨hu.1.le,hu.2.le⟩).deriv]
   exact div_nonneg (by positivity) (by linarith [hu.2])
 have h0x:=hg_mono ⟨le_rfl,hx0⟩ ⟨hx0,le_rfl⟩ hx0
 simp only [g,sub_zero,Real.log_one,neg_zero,zero_pow (by norm_num:2≠0),
  zero_pow (by norm_num:3≠0),zero_pow (by norm_num:4≠0),zero_div,add_zero] at h0x
 linarith
lemma g_delta_nonneg {d:ℝ} (hd0:0 < d) (hd1:d < 1) :
  d^2/3 ≤ -1 - Real.log (1 - d^2) - (2*(1 - d^2)/(d*(2+d)))*Real.log (1 - d):=by
 have hd2_lt:d^2 < 1:=by nlinarith
 have h1:=neg_log_one_sub_ge_quartic hd0.le hd1
 have h2:=neg_log_one_sub_ge_quartic (sq_nonneg d) hd2_lt
 have h2':d^2+d^4/2 ≤ -Real.log (1 - d^2):=by
  have:0<=(d^2)^3/3+(d^2)^4/4:=by positivity
  linarith [show (d^2)^2=d^4 by ring]
 have hden:0 < d*(2+d):=by positivity
 have h1d2:0 < 1 - d^2:=by nlinarith
 have hmul:d*(2+d)*(d^2/3+1+Real.log (1 - d^2)) ≤
   2*(1 - d^2)*(-Real.log (1 - d)):=by
  have ha:=mul_le_mul_of_nonneg_left h2' hden.le
  have hb:=mul_le_mul_of_nonneg_left h1 (by positivity:0<=2*(1 - d^2))
  have hpoly:d*(2+d)*(d^2+d^4/2)+2*(1 - d^2)*(d+d^2/2+d^3/3+d^4/4) -
    d*(2+d)*(d^2/3+1)=d^4/6+d^5/3:=by ring
  have hnn:0<=d^4/6+d^5/3:=by positivity
  linarith
 have hdiv:=(le_div_iff₀ hden).mpr (by linarith :
  (d^2/3+1+Real.log (1 - d^2))*(d*(2+d))<=2*(1 - d^2)*(-Real.log (1 - d)))
 have heq:2*(1 - d^2)*(-Real.log (1 - d))/(d*(2+d)) =
   -(2*(1 - d^2)/(d*(2+d)))*Real.log (1 - d):=by ring
 linarith
lemma phi_ge_X_div_three {m y:ℝ} (hm:0 < m) (hy:0 < y) :
  m*Real.log (4*y)+Xfun m y/3<=phi m y:=by
 have hq:0 < m/y:=div_pos hm hy
 set t:=tOfQ (m/y)
 set d:=deltaOfQ (m/y)
 have ht:=tOfQ_mem hq
 have hd0:0 < d:=deltaOfQ_pos hq
 have hd1:d < 1:=deltaOfQ_lt_one hq.le
 have ht_eq:t=1 - d:=by dsimp only [t,d,deltaOfQ];ring
 have h1d2:t*(2 - t)=1 - d^2:=by rw [ht_eq];ring
 have h1d2_pos:0 < 1 - d^2:=by nlinarith
 have hy_eq:y=m*(2*(1 - d^2)/(d*(2+d))):=by
  have h:=q_eq_delta_formula hq
  change m/y=d*(2+d)/(2*(1 - d^2)) at h
  have hd2_pos:0 < d*(2+d):=by positivity
  field_simp [hy.ne',h1d2_pos.ne',hd2_pos.ne'] at h ⊢
  linarith
 have hphi_eq:phi m y=m*Real.log (4*y) +
   m*(-1 - Real.log (1 - d^2) - (2*(1 - d^2)/(d*(2+d)))*Real.log (1 - d)):=by
  unfold phi hstar zFun
  rw [if_neg hm.ne']
  change -m*Real.log (t*(2 - t)/4/y) - m - y*Real.log t=_
  rw [show t*(2 - t)/4/y=(1 - d^2)/(4*y) by rw [h1d2];ring,
   Real.log_div h1d2_pos.ne' (by positivity:4*y≠0),ht_eq]
  have hmul_y:y*Real.log (1 - d)=m*(2*(1 - d^2)/(d*(2+d)))*Real.log (1 - d):=by
   rw [hy_eq]
  rw [hmul_y]
  ring
 rw [hphi_eq]
 have hg:=g_delta_nonneg hd0 hd1
 have hmul:=mul_le_mul_of_nonneg_left hg hm.le
 unfold Xfun
 change m*Real.log (4*y)+m*d^2/3<=_
 linarith
lemma hasDerivAt_phi_m {m y:ℝ} (hm:0 < m) (hy:0 < y) :
  HasDerivAt (fun x => phi x y) (-Real.log (hstar m y)) m:=by
 have hq:0 < m/y:=div_pos hm hy
 set t:=tOfQ (m/y)
 have ht:=tOfQ_mem hq
 have h2t:0 < 2 - t:=by linarith [ht.2]
 let f:ℝ->ℝ:=fun x =>
  -x*Real.log (tOfQ (x/y)*(2 - tOfQ (x/y))/(4*y)) - x - y*Real.log (tOfQ (x/y))
 have hev:(fun x => phi x y) =ᶠ[nhds m] f:=by
  filter_upwards [lt_mem_nhds hm] with x hx
  unfold phi hstar zFun;rw [if_neg hx.ne'];congr 3;ring
 set t':=(-(t)^2*(1+deltaOfQ (m/y))^2/(1+deltaOfQ (m/y)+deltaOfQ (m/y)^2))*(1/y)
 have hd_t:HasDerivAt (fun x => tOfQ (x/y)) t' m:=by
  have hq':HasDerivAt (fun x => x/y) (1/y) m:=by
   simpa using (hasDerivAt_id m).div_const y
  exact (hasDerivAt_tOfQ hq).comp m hq'
 have hd_log:HasDerivAt (fun x => Real.log (tOfQ (x/y)*(2 - tOfQ (x/y))/(4*y)))
   ((t'*(2 - 2*t))/(t*(2 - t))) m:=by
  have hprod:HasDerivAt (fun x => tOfQ (x/y)*(2 - tOfQ (x/y))) (t'*(2 - 2*t)) m:=by
   have hsub:=(hasDerivAt_const m (2:ℝ)).fun_sub hd_t
   exact (hd_t.fun_mul hsub).congr_deriv (by ring)
  have hdiv:=hprod.div_const (4*y)
  have ht_pos:0 < t:=ht.1
  have hpos:t*(2 - t)/(4*y)≠0:=by positivity
  refine (hdiv.log hpos).congr_deriv ?_
  change (t'*(2 - 2*t)/(4*y))/(t*(2 - t)/(4*y))=t'*(2 - 2*t)/(t*(2 - t))
  field_simp [hy.ne',ht_pos.ne',h2t.ne']
 have hd_logt:HasDerivAt (fun x => Real.log (tOfQ (x/y))) (t'/t) m :=
  hd_t.log ht.1.ne'
 have hd_f:HasDerivAt f (-Real.log (hstar m y)) m:=by
  have h1:=((hasDerivAt_id m).fun_neg).fun_mul hd_log
  have h2:=hd_logt.const_mul y
  refine ((h1.fun_sub (hasDerivAt_id m)).fun_sub h2).congr_deriv ?_
  have ht_ne:t≠0:=ht.1.ne'
  have hq_id:m/y=(1 - t)*(3 - t)/(2*t*(2 - t)):=(qFun_tOfQ hq).symm
  set D:ℝ:=3 - 3*t+t^2
  have hD_pos:0 < D:=by dsimp only [D];nlinarith [ht.1,ht.2]
  have hD_ne:D≠0:=hD_pos.ne'
  have h2t_ne:2 - t≠0:=h2t.ne'
  have hy_ne:y≠0:=hy.ne'
  have ht'_eq:t' = -t^2*(2 - t)^2/(y*D):=by
   have hdelta:deltaOfQ (m/y)=1 - t:=rfl
   dsimp only [t'];rw [hdelta]
   have h1:1+(1 - t)=2 - t:=by ring
   have h2:1+(1 - t)+(1 - t)^2=D:=by dsimp only [D];ring
   rw [h2,h1];field_simp
  have hm_eq:m=y*(1 - t)*(3 - t)/(2*t*(2 - t)):=by
   field_simp at hq_id ⊢;linarith
  have hcancel : -m*(t'*(2 - 2*t)/(t*(2 - t))) - 1 - y*(t'/t)=0:=by
   rw [ht'_eq,hm_eq]
   field_simp
   dsimp only [D];ring
  have hh:t*(2 - t)/(4*y)=hstar m y:=by unfold hstar zFun;dsimp only [t];ring
  change (-1*Real.log (t*(2 - t)/(4*y)) + -m*(t'*(2 - 2*t)/(t*(2 - t))) - 1 - y*(t'/t)) =
   -Real.log (hstar m y)
  rw [hh];linear_combination hcancel
 exact hd_f.congr_of_eventuallyEq hev
lemma tendsto_phi_zero_right {y:ℝ} (hy:0 < y) :
  Tendsto (fun x => phi x y) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0):=by
 have hq:Tendsto (fun x:ℝ => x/y) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ici 0)):=by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨by simpa using (continuous_id.div_const y).tendsto 0 |>.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact div_nonneg (le_of_lt hx) hy.le
 have ht:Tendsto (fun x:ℝ => tOfQ (x/y)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1):=by
  have hc:Tendsto tOfQ (nhdsWithin 0 (Set.Ici 0)) (nhds 1):=by
   simpa [tOfQ_zero] using (continuousOn_tOfQ 0 (by simp:(0:ℝ) ∈ Set.Ici 0)).tendsto
  exact hc.comp hq
 have hh:Tendsto (fun x:ℝ => hstar x y) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1/(4*y))):=by
  have h1:Tendsto (fun x:ℝ => tOfQ (x/y)*(2 - tOfQ (x/y))/4/y)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (1*(2 - 1)/4/y)):=by
   exact (((ht.mul (tendsto_const_nhds.sub ht)).div_const 4).div_const y)
  refine h1.congr' (Eventually.of_forall fun _ => rfl) |>.trans ?_
  rw [show (1*(2 - 1)/4/y:ℝ)=1/(4*y) by ring]
 have hlogh:Tendsto (fun x:ℝ => Real.log (hstar x y)) (nhdsWithin 0 (Set.Ioi 0))
   (nhds (Real.log (1/(4*y)))) :=
  (Real.continuousAt_log (by positivity:(1/(4*y):ℝ)≠0)).tendsto.comp hh
 have hlogt:Tendsto (fun x:ℝ => Real.log (tOfQ (x/y))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0):=by
  simpa [Function.comp_def,Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp ht
 have hx0:Tendsto (fun x:ℝ => x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds
 have hmain:Tendsto (fun x:ℝ => -x*Real.log (hstar x y) - x - y*Real.log (tOfQ (x/y)))
   (nhdsWithin 0 (Set.Ioi 0)) (nhds 0):=by
  have:=((hx0.neg.mul hlogh).sub hx0).sub (hlogt.const_mul y)
  simpa using this
 refine hmain.congr' ?_
 filter_upwards [self_mem_nhdsWithin] with x hx
 unfold phi;rw [if_neg (ne_of_gt hx)]
lemma hasDerivAt_neg_log_one_sub_delta_sq {q:ℝ} (hq:0 < q) :
  HasDerivAt (fun u => -Real.log (1 - deltaOfQ u^2))
   (deltaOfQ q^2*(2+deltaOfQ q)/(q*(1+deltaOfQ q+deltaOfQ q^2))) q:=by
 set d:=deltaOfQ q
 set t:=tOfQ q
 have ht:=tOfQ_mem hq
 have hd0:0 < d:=deltaOfQ_pos hq
 have hd1:d < 1:=deltaOfQ_lt_one hq.le
 have h1d2:0 < 1 - d^2:=by nlinarith
 have hd':=hasDerivAt_deltaOfQ hq
 have hsub:HasDerivAt (fun u => 1 - deltaOfQ u^2)
   (-(2*d*(t^2*(1+d)^2/(1+d+d^2)))) q:=by
  have hsq:=(hasDerivAt_pow 2 d).comp q hd'
  exact ((hasDerivAt_const q (1:ℝ)).fun_sub hsq).congr_deriv (by ring)
 refine (hsub.log h1d2.ne').fun_neg.congr_deriv ?_
 have hq_id:=q_eq_delta_formula hq
 change q=d*(2+d)/(2*(1 - d^2)) at hq_id
 have hD_pos:0 < 1+d+d^2:=by nlinarith
 have ht_eq:t=1 - d:=by dsimp only [t,d,deltaOfQ];ring
 change -(-(2*d*(t^2*(1+d)^2/(1+d+d^2)))/(1 - d^2)) =
  d^2*(2+d)/(q*(1+d+d^2))
 rw [hq_id,ht_eq]
 field_simp [hd0.ne',h1d2.ne',hD_pos.ne',(show 2+d≠0 by linarith)]
 ring
lemma neg_log_one_sub_delta_sq_gap {q:ℝ} (hq:0 < q) :
  deltaOfQ q^2/48 ≤
   (-Real.log (1 - deltaOfQ (q/2)^2)) - (-Real.log (1 - deltaOfQ (q/4)^2)):=by
 let f:ℝ->ℝ:=fun u => -Real.log (1 - deltaOfQ u^2)
 have hlt:q/4 < q/2:=by linarith
 have hcont:ContinuousOn f (Set.Icc (q/4) (q/2)):=fun u hu =>
  (hasDerivAt_neg_log_one_sub_delta_sq (by linarith [hu.1])).continuousAt.continuousWithinAt
 have hdiff:∀ u ∈ Set.Ioo (q/4) (q/2),
   HasDerivAt f (deltaOfQ u^2*(2+deltaOfQ u)/(u*(1+deltaOfQ u+deltaOfQ u^2))) u :=
  fun u hu => hasDerivAt_neg_log_one_sub_delta_sq (by linarith [hu.1])
 obtain ⟨c,hc,hslope⟩:=exists_hasDerivAt_eq_slope f _ hlt hcont hdiff
 have hc_pos:0 < c:=by linarith [hc.1]
 have hd_c_ge:deltaOfQ q/4<=deltaOfQ c:=by
  have h1:deltaOfQ q/4<=deltaOfQ (q/4):=by
   have hsc:=deltaOfQ_scale_ge (c:=(1/4:ℝ)) (by norm_num) (by norm_num) hq
   rw [show (1/4:ℝ)*q=q/4 by ring] at hsc
   linarith
  exact h1.trans (deltaOfQ_mono (by linarith) hc.1.le)
 have hd_c_pos:0 < deltaOfQ c:=deltaOfQ_pos hc_pos
 have hd_c_le1:deltaOfQ c<=1:=(deltaOfQ_lt_one hc_pos.le).le
 have hderiv_ge:(2/3:ℝ)*deltaOfQ c^2/(q/2) ≤
   deltaOfQ c^2*(2+deltaOfQ c)/(c*(1+deltaOfQ c+deltaOfQ c^2)):=by
  have hD_pos:0 < 1+deltaOfQ c+deltaOfQ c^2:=by nlinarith
  have hD_le:1+deltaOfQ c+deltaOfQ c^2<=3:=by nlinarith
  have hfrac:(2/3:ℝ)<=(2+deltaOfQ c)/(1+deltaOfQ c+deltaOfQ c^2):=by
   rw [div_le_div_iff₀ (by norm_num) hD_pos];nlinarith
  calc
   (2/3:ℝ)*deltaOfQ c^2/(q/2)
    ≤ ((2+deltaOfQ c)/(1+deltaOfQ c+deltaOfQ c^2))*deltaOfQ c^2/(q/2):=by gcongr
   _<=((2+deltaOfQ c)/(1+deltaOfQ c+deltaOfQ c^2))*deltaOfQ c^2/c :=
     div_le_div_of_nonneg_left (by positivity) hc_pos hc.2.le
   _=deltaOfQ c^2*(2+deltaOfQ c)/(c*(1+deltaOfQ c+deltaOfQ c^2)):=by
     field_simp [hc_pos.ne',hD_pos.ne']
 have hsq:deltaOfQ q^2/16<=deltaOfQ c^2:=by
  have hdq_pos:0 < deltaOfQ q:=deltaOfQ_pos hq
  have:=pow_le_pow_left₀ (by positivity:0<=deltaOfQ q/4) hd_c_ge 2
  linarith [show (deltaOfQ q/4)^2=deltaOfQ q^2/16 by ring]
 have hdiff_eq:f (q/2) - f (q/4) =
   (q/2 - q/4)*(deltaOfQ c^2*(2+deltaOfQ c)/(c*(1+deltaOfQ c+deltaOfQ c^2))):=by
  rw [hslope];field_simp [show q/2 - q/4≠0 by linarith]
 change deltaOfQ q^2/48<=f (q/2) - f (q/4)
 rw [hdiff_eq]
 calc
  deltaOfQ q^2/48
   = (q/2 - q/4)*((2/3:ℝ)*(deltaOfQ q^2/16)/(q/2)):=by
     field_simp [hq.ne'];ring
  _<=(q/2 - q/4)*((2/3:ℝ)*deltaOfQ c^2/(q/2)):=by gcongr
  _<=(q/2 - q/4)*(deltaOfQ c^2*(2+deltaOfQ c)/(c*(1+deltaOfQ c+deltaOfQ c^2))) :=
     mul_le_mul_of_nonneg_left hderiv_ge (by linarith)
theorem phi_subadd {N r y:ℝ} (hr:0 < r) (h2r:2*r<=N) (hy:0 < y) :
  r*deltaOfQ (N/y)^2/96<=phi N y - phi (N - r) y - phi r y:=by
 have hN:0 < N:=by linarith
 have hNr:0 < N - r:=by linarith
 let G:ℝ->ℝ:=fun x => phi (N - r+x) y - phi x y - phi (N - r) y
 have hG0:G 0=0:=by simp [G,phi]
 have hGr:G r=phi N y - phi (N - r) y - phi r y:=by
  dsimp only [G];rw [show N - r+r=N by ring];ring
 have hd_G:∀ x > 0,HasDerivAt G
   ((-Real.log (1 - deltaOfQ ((N - r+x)/y)^2)) - (-Real.log (1 - deltaOfQ (x/y)^2))) x:=by
  intro x hx
  have h1:HasDerivAt (fun u => phi (N - r+u) y) (-Real.log (hstar (N - r+x) y)) x:=by
   have hadd:HasDerivAt (fun u => N - r+u) 1 x:=by
    simpa using (hasDerivAt_const x (N - r)).fun_add (hasDerivAt_id x)
   simpa [Function.comp_def] using (hasDerivAt_phi_m (by linarith:0 < N - r+x) hy).comp x hadd
  have h2:HasDerivAt (fun u => phi u y) (-Real.log (hstar x y)) x:=hasDerivAt_phi_m hx hy
  refine ((h1.fun_sub h2).sub_const (phi (N - r) y)).congr_deriv ?_
  have hlog_eq:∀ u > 0,-Real.log (hstar u y) = -Real.log (1 - deltaOfQ (u/y)^2)+Real.log (4*y):=by
   intro u hu
   have ht:=tOfQ_mem (div_pos hu hy)
   have h1d2:tOfQ (u/y)*(2 - tOfQ (u/y))=1 - deltaOfQ (u/y)^2:=by
    unfold deltaOfQ;ring
   have h1d2_pos:0 < 1 - deltaOfQ (u/y)^2:=by rw [← h1d2];nlinarith [ht.1,ht.2]
   unfold hstar zFun
   rw [show tOfQ (u/y)*(2 - tOfQ (u/y))/4/y=(1 - deltaOfQ (u/y)^2)/(4*y) by
    rw [h1d2];ring,Real.log_div h1d2_pos.ne' (by positivity:4*y≠0)]
   ring
  rw [hlog_eq (N - r+x) (by linarith),hlog_eq x hx];ring
 have hG_cont0:ContinuousWithinAt G (Set.Ici 0) 0:=by
  have h1:ContinuousAt (fun x => phi (N - r+x) y) 0:=by
   have hadd:HasDerivAt (fun u => N - r+u) 1 0:=by
    simpa using (hasDerivAt_const (0:ℝ) (N - r)).fun_add (hasDerivAt_id (0:ℝ))
   exact ((hasDerivAt_phi_m (by linarith:0 < N - r+0) hy).comp 0 hadd).continuousAt
  have h2:ContinuousWithinAt (fun x => phi x y) (Set.Ici 0) 0:=by
   rw [ContinuousWithinAt,show phi 0 y=0 by simp [phi]]
   rw [show nhdsWithin (0:ℝ) (Set.Ici 0)=nhdsWithin 0 (Set.Ioi 0) ⊔ pure 0 by
    rw [← Set.Ioi_union_left,nhdsWithin_union,nhdsWithin_singleton]]
   rw [tendsto_sup]
   refine ⟨tendsto_phi_zero_right hy,?_⟩
   simpa [phi] using tendsto_pure_nhds (fun x => phi x y) 0
  exact (h1.continuousWithinAt.sub h2).sub continuousWithinAt_const
 have hG_cont:ContinuousOn G (Set.Icc 0 r):=fun x hx => by
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  ·
   exact hG_cont0.mono (fun u hu => hu.1)
  ·
   exact (hd_G x hpos).continuousAt.continuousWithinAt
 have hpart1:r/2*(deltaOfQ (N/y)^2/48)<=G (r/2) - G 0:=by
  obtain ⟨c,hc,hslope⟩:=exists_hasDerivAt_eq_slope G _ (by linarith:(0:ℝ) < r/2)
   (hG_cont.mono (Set.Icc_subset_Icc_right (by linarith)))
   (fun u hu => hd_G u hu.1)
  have hdiff_eq:G (r/2) - G 0=(r/2) *
    ((-Real.log (1 - deltaOfQ ((N - r+c)/y)^2)) - (-Real.log (1 - deltaOfQ (c/y)^2))):=by
   rw [sub_zero] at hslope;rw [hslope];field_simp [show r/2≠0 by linarith]
  rw [hdiff_eq]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have hq_pos:0 < N/y:=div_pos hN hy
  have h1:deltaOfQ (c/y)<=deltaOfQ ((N/y)/4) :=
   deltaOfQ_mono (div_nonneg hc.1.le hy.le) (by
    rw [div_div,div_le_div_iff₀ hy (by positivity)];nlinarith [hc.2])
  have h2:deltaOfQ ((N/y)/2)<=deltaOfQ ((N - r+c)/y) :=
   deltaOfQ_mono (by positivity) (by
    rw [div_div,div_le_div_iff₀ (by positivity) hy];nlinarith [hc.1])
  have hmono_log:∀ a b:ℝ,0<=a->a<=b->b < 1 →
    -Real.log (1 - a^2) ≤ -Real.log (1 - b^2):=fun a b ha hab hb => by
   have ha1:0 < 1 - a^2:=by nlinarith
   have hb1:0 < 1 - b^2:=by nlinarith
   have hle:1 - b^2<=1 - a^2:=by nlinarith
   linarith [Real.log_le_log hb1 hle]
  have hNrc_pos:0 < N - r+c:=by linarith [hc.1]
  have ha:=hmono_log (deltaOfQ (c/y)) (deltaOfQ ((N/y)/4))
   (deltaOfQ_pos (div_pos hc.1 hy)).le h1 (deltaOfQ_lt_one (by positivity))
  have hb:=hmono_log (deltaOfQ ((N/y)/2)) (deltaOfQ ((N - r+c)/y))
   (deltaOfQ_pos (by positivity)).le h2 (deltaOfQ_lt_one (div_pos hNrc_pos hy).le)
  linarith [neg_log_one_sub_delta_sq_gap hq_pos]
 have hpart2:0<=G r - G (r/2):=by
  obtain ⟨c,hc,hslope⟩:=exists_hasDerivAt_eq_slope G _ (by linarith:r/2 < r)
   (hG_cont.mono (Set.Icc_subset_Icc_left (by linarith)))
   (fun u hu => hd_G u (by linarith [hu.1]))
  have hdiff_eq:G r - G (r/2)=(r - r/2) *
    ((-Real.log (1 - deltaOfQ ((N - r+c)/y)^2)) - (-Real.log (1 - deltaOfQ (c/y)^2))):=by
   rw [hslope];field_simp [show r - r/2≠0 by linarith]
  rw [hdiff_eq]
  apply mul_nonneg (by linarith)
  have hc_pos:0 < c:=by linarith [hc.1]
  have hNrc_pos:0 < N - r+c:=by linarith [hc.1]
  have hle:deltaOfQ (c/y)<=deltaOfQ ((N - r+c)/y) :=
   deltaOfQ_mono (div_pos hc_pos hy).le (div_le_div_of_nonneg_right (by linarith) hy.le)
  have ha1:0 < 1 - deltaOfQ ((N - r+c)/y)^2:=by
   have:=deltaOfQ_lt_one (div_pos hNrc_pos hy).le
   have:=deltaOfQ_pos (div_pos hNrc_pos hy)
   nlinarith
  have hb1:1 - deltaOfQ ((N - r+c)/y)^2<=1 - deltaOfQ (c/y)^2:=by
   have:=deltaOfQ_pos (div_pos hc_pos hy)
   nlinarith
  linarith [Real.log_le_log ha1 hb1]
 linarith [hG0,hGr]
theorem phi_subadd_ratio {N r y:ℝ} (hr:0 < r) (h2r:2*r<=N) (hy:0 < y) :
  r*Real.log ((1 - deltaOfQ (r/y)^2)/(1 - deltaOfQ (N/(2*y))^2)) ≤
   phi N y - phi (N - r) y - phi r y:=by
 have hN:0 < N:=by linarith
 let G:ℝ->ℝ:=fun x => phi (N - r+x) y - phi x y - phi (N - r) y
 have hG0:G 0=0:=by simp [G,phi]
 have hGr:G r=phi N y - phi (N - r) y - phi r y:=by
  dsimp only [G];rw [show N - r+r=N by ring];ring
 have hd_G:∀ x > 0,HasDerivAt G
   ((-Real.log (1 - deltaOfQ ((N - r+x)/y)^2)) - (-Real.log (1 - deltaOfQ (x/y)^2))) x:=by
  intro x hx
  have h1:HasDerivAt (fun u => phi (N - r+u) y) (-Real.log (hstar (N - r+x) y)) x:=by
   have hadd:HasDerivAt (fun u => N - r+u) 1 x:=by
    simpa using (hasDerivAt_const x (N - r)).fun_add (hasDerivAt_id x)
   simpa [Function.comp_def] using (hasDerivAt_phi_m (by linarith:0 < N - r+x) hy).comp x hadd
  have h2:HasDerivAt (fun u => phi u y) (-Real.log (hstar x y)) x:=hasDerivAt_phi_m hx hy
  refine ((h1.fun_sub h2).sub_const (phi (N - r) y)).congr_deriv ?_
  have hlog_eq:∀ u > 0,-Real.log (hstar u y) = -Real.log (1 - deltaOfQ (u/y)^2)+Real.log (4*y):=by
   intro u hu
   have ht:=tOfQ_mem (div_pos hu hy)
   have h1d2:tOfQ (u/y)*(2 - tOfQ (u/y))=1 - deltaOfQ (u/y)^2:=by
    unfold deltaOfQ;ring
   have h1d2_pos:0 < 1 - deltaOfQ (u/y)^2:=by rw [← h1d2];nlinarith [ht.1,ht.2]
   unfold hstar zFun
   rw [show tOfQ (u/y)*(2 - tOfQ (u/y))/4/y=(1 - deltaOfQ (u/y)^2)/(4*y) by
    rw [h1d2];ring,Real.log_div h1d2_pos.ne' (by positivity:4*y≠0)]
   ring
  rw [hlog_eq (N - r+x) (by linarith),hlog_eq x hx];ring
 have hG_cont0:ContinuousWithinAt G (Set.Ici 0) 0:=by
  have h1:ContinuousAt (fun x => phi (N - r+x) y) 0:=by
   have hadd:HasDerivAt (fun u => N - r+u) 1 0:=by
    simpa using (hasDerivAt_const (0:ℝ) (N - r)).fun_add (hasDerivAt_id (0:ℝ))
   exact ((hasDerivAt_phi_m (by linarith:0 < N - r+0) hy).comp 0 hadd).continuousAt
  have h2:ContinuousWithinAt (fun x => phi x y) (Set.Ici 0) 0:=by
   rw [ContinuousWithinAt,show phi 0 y=0 by simp [phi]]
   rw [show nhdsWithin (0:ℝ) (Set.Ici 0)=nhdsWithin 0 (Set.Ioi 0) ⊔ pure 0 by
    rw [← Set.Ioi_union_left,nhdsWithin_union,nhdsWithin_singleton]]
   rw [tendsto_sup]
   refine ⟨tendsto_phi_zero_right hy,?_⟩
   simpa [phi] using tendsto_pure_nhds (fun x => phi x y) 0
  exact (h1.continuousWithinAt.sub h2).sub continuousWithinAt_const
 have hG_cont:ContinuousOn G (Set.Icc 0 r):=fun x hx => by
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  ·
   exact hG_cont0.mono (fun u hu => hu.1)
  ·
   exact (hd_G x hpos).continuousAt.continuousWithinAt
 obtain ⟨c,hc,hslope⟩:=exists_hasDerivAt_eq_slope G _ hr hG_cont (fun u hu => hd_G u hu.1)
 have hdiff_eq:G r - G 0=r *
   ((-Real.log (1 - deltaOfQ ((N - r+c)/y)^2)) - (-Real.log (1 - deltaOfQ (c/y)^2))):=by
  rw [sub_zero] at hslope;rw [hslope];field_simp [hr.ne']
 rw [← hGr,← sub_zero (G r),← hG0,hdiff_eq]
 apply mul_le_mul_of_nonneg_left _ hr.le
 have h1:deltaOfQ (c/y)<=deltaOfQ (r/y) :=
  deltaOfQ_mono (div_pos hc.1 hy).le (div_le_div_of_nonneg_right hc.2.le hy.le)
 have h2:deltaOfQ (N/(2*y))<=deltaOfQ ((N - r+c)/y) :=
  deltaOfQ_mono (by positivity) (by
   rw [div_le_div_iff₀ (by positivity) hy];nlinarith [hc.1])
 have hNrc_pos:0 < N - r+c:=by linarith [hc.1]
 have hd_r_pos:0 < 1 - deltaOfQ (r/y)^2:=by
  have:=deltaOfQ_lt_one (div_pos hr hy).le
  have:=deltaOfQ_pos (div_pos hr hy);nlinarith
 have hd_N2_pos:0 < 1 - deltaOfQ (N/(2*y))^2:=by
  have:=deltaOfQ_lt_one (by positivity:(0:ℝ)<=N/(2*y))
  have:=deltaOfQ_pos (by positivity:(0:ℝ) < N/(2*y));nlinarith
 have hd_c_pos:0 < 1 - deltaOfQ (c/y)^2:=by
  have:=deltaOfQ_lt_one (div_pos hc.1 hy).le
  have:=deltaOfQ_pos (div_pos hc.1 hy);nlinarith
 have hd_Nrc_pos:0 < 1 - deltaOfQ ((N - r+c)/y)^2:=by
  have:=deltaOfQ_lt_one (div_pos hNrc_pos hy).le
  have:=deltaOfQ_pos (div_pos hNrc_pos hy);nlinarith
 have ha:1 - deltaOfQ (r/y)^2<=1 - deltaOfQ (c/y)^2:=by
  have:=deltaOfQ_pos (div_pos hc.1 hy);nlinarith
 have hb:1 - deltaOfQ ((N - r+c)/y)^2<=1 - deltaOfQ (N/(2*y))^2:=by
  have:=deltaOfQ_pos (by positivity:(0:ℝ) < N/(2*y));nlinarith
 rw [Real.log_div hd_r_pos.ne' hd_N2_pos.ne']
 linarith [Real.log_le_log hd_r_pos ha,Real.log_le_log hd_Nrc_pos hb]
lemma deltaOfQ_one_bounds:(1/2:ℝ) < deltaOfQ 1∧deltaOfQ 1 < 2/3:=by
 rw [deltaOfQ_eq (by norm_num:(0:ℝ)<=1)]
 norm_num
 have h7_lo:(2:ℝ) < Real.sqrt 7:=by
  rw [show (2:ℝ)=Real.sqrt 4 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
 have h7_hi:Real.sqrt 7 < 3:=by
  rw [show (3:ℝ)=Real.sqrt 9 by rw [show (9:ℝ)=3^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
 constructor
 ·
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)];linarith
 ·
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)];linarith
lemma one_sub_delta_sq_le_three_div {q:ℝ} (hq:0 < q) :
  1 - deltaOfQ q^2<=3/(2*q):=by
 have hq_id:=q_eq_delta_formula hq
 have hd0:=deltaOfQ_pos hq
 have hd1:=deltaOfQ_lt_one hq.le
 have h1d2:0 < 1 - deltaOfQ q^2:=by nlinarith
 have hmul:2*q*(1 - deltaOfQ q^2)=deltaOfQ q*(2+deltaOfQ q):=by
  have hne:2*(1 - deltaOfQ q^2)≠0:=by linarith
  field_simp [hne] at hq_id;linarith
 rw [le_div_iff₀ (by positivity:0 < 2*q)]
 nlinarith
lemma one_sub_delta_sq_ratio_small {N r y:ℝ} (hN:0 < N) (hr:0 < r) (hry:r<=y) (hy:0 < y) :
  N/(6*y)<=(1 - deltaOfQ (r/y)^2)/(1 - deltaOfQ (N/(2*y))^2):=by
 have hd_le:deltaOfQ (r/y)<=deltaOfQ 1 :=
  deltaOfQ_mono (div_pos hr hy).le ((div_le_one hy).mpr hry)
 have hnum:(1/2:ℝ)<=1 - deltaOfQ (r/y)^2:=by
  have h1:=deltaOfQ_one_bounds.2
  have h0:=deltaOfQ_pos (div_pos hr hy)
  nlinarith
 have hden:1 - deltaOfQ (N/(2*y))^2<=3*y/N:=by
  have h:=one_sub_delta_sq_le_three_div (div_pos hN (by positivity:0 < 2*y))
  have heq:3/(2*(N/(2*y)))=3*y/N:=by field_simp [hN.ne',hy.ne']
  linarith
 have hden_pos:0 < 1 - deltaOfQ (N/(2*y))^2:=by
  have:=deltaOfQ_lt_one (by positivity:(0:ℝ)<=N/(2*y))
  have:=deltaOfQ_pos (by positivity:(0:ℝ) < N/(2*y));nlinarith
 calc
  N/(6*y)=(1/2:ℝ)/(3*y/N):=by field_simp [hN.ne',hy.ne'];ring
  _<=(1 - deltaOfQ (r/y)^2)/(3*y/N):=div_le_div_of_nonneg_right hnum (by positivity)
  _<=(1 - deltaOfQ (r/y)^2)/(1 - deltaOfQ (N/(2*y))^2) :=
    div_le_div_of_nonneg_left (by linarith) hden_pos hden
lemma one_sub_delta_sq_ratio_large {N r y:ℝ} (hN:0 < N) (hy:0 < y) (hyr:y<=r) :
  (5/24:ℝ)*(N/r)<=(1 - deltaOfQ (r/y)^2)/(1 - deltaOfQ (N/(2*y))^2):=by
 have hr:0 < r:=by linarith
 have hd_ge:deltaOfQ 1<=deltaOfQ (r/y) :=
  deltaOfQ_mono (by norm_num) ((one_le_div hy).mpr hyr)
 have hnum:5*y/(8*r)<=1 - deltaOfQ (r/y)^2:=by
  have hq_id:=q_eq_delta_formula (div_pos hr hy)
  have h1:=deltaOfQ_one_bounds.1
  have h1d2_pos:0 < 1 - deltaOfQ (r/y)^2:=by
   have:=deltaOfQ_lt_one (div_pos hr hy).le;nlinarith
  have hy_mul:2*r*(1 - deltaOfQ (r/y)^2)=y*(deltaOfQ (r/y)*(2+deltaOfQ (r/y))):=by
   have hne:2*(1 - deltaOfQ (r/y)^2)≠0:=by linarith
   have hy_ne:y≠0:=hy.ne'
   field_simp at hq_id;linarith
  have hge54:(5/4:ℝ)<=deltaOfQ (r/y)*(2+deltaOfQ (r/y)):=by nlinarith
  rw [div_le_iff₀ (by positivity:0 < 8*r)]
  nlinarith
 have hden:1 - deltaOfQ (N/(2*y))^2<=3*y/N:=by
  have h:=one_sub_delta_sq_le_three_div (div_pos hN (by positivity:0 < 2*y))
  have heq:3/(2*(N/(2*y)))=3*y/N:=by field_simp [hN.ne',hy.ne']
  linarith
 have hden_pos:0 < 1 - deltaOfQ (N/(2*y))^2:=by
  have:=deltaOfQ_lt_one (by positivity:(0:ℝ)<=N/(2*y))
  have:=deltaOfQ_pos (by positivity:(0:ℝ) < N/(2*y));nlinarith
 have hnum_nn:0<=1 - deltaOfQ (r/y)^2:=le_trans (by positivity) hnum
 calc
  (5/24:ℝ)*(N/r)=(5*y/(8*r))/(3*y/N):=by field_simp [hN.ne',hr.ne',hy.ne'];ring
  _<=(1 - deltaOfQ (r/y)^2)/(3*y/N):=div_le_div_of_nonneg_right hnum (by positivity)
  _<=(1 - deltaOfQ (r/y)^2)/(1 - deltaOfQ (N/(2*y))^2) :=
    div_le_div_of_nonneg_left hnum_nn hden_pos hden
theorem phi_step_le {m y:ℝ} (hm:1 < m) (hy:0 < y) :
  phi (m - 1) (y+1) - phi m y ≤ -Real.log (2*y):=by
 let μ:ℝ->ℝ:=fun τ => m - τ
 let ν:ℝ->ℝ:=fun τ => y+τ
 let f:ℝ->ℝ:=fun τ => phi (μ τ) (ν τ)
 have hseg:∀ τ ∈ Set.Icc (0:ℝ) 1,0 < μ τ∧0 < ν τ∧0 < μ τ/ν τ:=fun τ hτ =>
  ⟨by dsimp only [μ];linarith [hτ.2],by dsimp only [ν];linarith [hτ.1],
   div_pos (by dsimp only [μ];linarith [hτ.2]) (by dsimp only [ν];linarith [hτ.1])⟩
 have hd_f:∀ τ ∈ Set.Icc (0:ℝ) 1,
   HasDerivAt f (Real.log ((2 - tOfQ (μ τ/ν τ))/(4*ν τ))) τ:=fun τ hτ => by
  obtain ⟨hμp,hνp,hqp⟩:=hseg τ hτ
  set t:=tOfQ (μ τ/ν τ)
  have ht:=tOfQ_mem hqp
  have h2t:0 < 2 - t:=by linarith [ht.2]
  let falt:ℝ->ℝ:=fun x =>
   -μ x*Real.log (tOfQ (μ x/ν x)*(2 - tOfQ (μ x/ν x))/(4*ν x)) - μ x -
    ν x*Real.log (tOfQ (μ x/ν x))
  have hev:f =ᶠ[nhds τ] falt:=by
   have hμc:ContinuousAt μ τ:=by unfold μ;fun_prop
   filter_upwards [hμc.eventually (lt_mem_nhds hμp)] with x hx
   dsimp only [f,falt];unfold phi hstar zFun;rw [if_neg hx.ne'];congr 3;ring
  have hd_μ:HasDerivAt μ (-1) τ:=by
   simpa using (hasDerivAt_const τ m).fun_sub (hasDerivAt_id τ)
  have hd_ν:HasDerivAt ν 1 τ:=by
   simpa using (hasDerivAt_const τ y).fun_add (hasDerivAt_id τ)
  have hd_q:HasDerivAt (fun x => μ x/ν x) (-(1+μ τ/ν τ)/ν τ) τ:=by
   refine (hd_μ.fun_div hd_ν hνp.ne').congr_deriv ?_
   field_simp [hνp.ne'];ring
  set t':=(-(t)^2*(1+deltaOfQ (μ τ/ν τ))^2/(1+deltaOfQ (μ τ/ν τ)+deltaOfQ (μ τ/ν τ)^2)) *
    (-(1+μ τ/ν τ)/ν τ)
  have hd_t:HasDerivAt (fun x => tOfQ (μ x/ν x)) t' τ:=by
   refine ((hasDerivAt_tOfQ hqp).comp τ hd_q).congr_deriv ?_
   dsimp only [t',t]
  have ht_pos:0 < t:=ht.1
  have hd_log:HasDerivAt (fun x => Real.log (tOfQ (μ x/ν x)*(2 - tOfQ (μ x/ν x))/(4*ν x)))
    ((t'*(2 - 2*t))/(t*(2 - t)) - 1/ν τ) τ:=by
   have hprod:HasDerivAt (fun x => tOfQ (μ x/ν x)*(2 - tOfQ (μ x/ν x))) (t'*(2 - 2*t)) τ:=by
    have hsub:=(hasDerivAt_const τ (2:ℝ)).fun_sub hd_t
    exact (hd_t.fun_mul hsub).congr_deriv (by ring)
   have h4ν:HasDerivAt (fun x => 4*ν x) 4 τ:=by simpa using hd_ν.const_mul 4
   have hdiv:=hprod.fun_div h4ν (by positivity)
   have hpos:t*(2 - t)/(4*ν τ)≠0:=by positivity
   refine (hdiv.log hpos).congr_deriv ?_
   change ((t'*(2 - 2*t)*(4*ν τ) - t*(2 - t)*4)/(4*ν τ)^2)/(t*(2 - t)/(4*ν τ))=_
   field_simp [hνp.ne',ht_pos.ne',h2t.ne']
  have hd_logt:HasDerivAt (fun x => Real.log (tOfQ (μ x/ν x))) (t'/t) τ :=
   hd_t.log ht.1.ne'
  have hd_alt:HasDerivAt falt (Real.log ((2 - t)/(4*ν τ))) τ:=by
   have h1:=hd_μ.fun_neg.fun_mul hd_log
   have h2:=hd_ν.fun_mul hd_logt
   refine ((h1.fun_sub hd_μ).fun_sub h2).congr_deriv ?_
   have hq_id:μ τ/ν τ=(1 - t)*(3 - t)/(2*t*(2 - t)):=(qFun_tOfQ hqp).symm
   set D:ℝ:=3 - 3*t+t^2
   have hD_pos:0 < D:=by dsimp only [D];nlinarith [ht.1,ht.2]
   have hD_ne:D≠0:=hD_pos.ne'
   have hν_ne:ν τ≠0:=hνp.ne'
   have ht_ne:t≠0:=ht_pos.ne'
   have h2t_ne:2 - t≠0:=h2t.ne'
   have ht'_eq:t'=t^2*(2 - t)^2*(1+μ τ/ν τ)/(ν τ*D):=by
    have hdelta:deltaOfQ (μ τ/ν τ)=1 - t:=rfl
    dsimp only [t'];rw [hdelta]
    have h1:1+(1 - t)=2 - t:=by ring
    have h2:1+(1 - t)+(1 - t)^2=D:=by dsimp only [D];ring
    rw [h2,h1];field_simp
   have hμ_eq:μ τ=ν τ*(1 - t)*(3 - t)/(2*t*(2 - t)):=by
    field_simp at hq_id ⊢;linarith
   have hcancel : -μ τ*(t'*(2 - 2*t)/(t*(2 - t)) - 1/ν τ)+1 - ν τ*(t'/t)=0:=by
    rw [ht'_eq,hq_id,hμ_eq]
    field_simp
    dsimp only [D];ring
   have hlog_split:Real.log (t*(2 - t)/(4*ν τ)) - Real.log t=Real.log ((2 - t)/(4*ν τ)):=by
    rw [Real.log_div (mul_pos ht_pos h2t).ne' (by positivity),
     Real.log_mul ht_pos.ne' h2t.ne',Real.log_div h2t.ne' (by positivity)]
    ring
   change (-(-1)*Real.log (t*(2 - t)/(4*ν τ)) + -μ τ*(t'*(2 - 2*t)/(t*(2 - t)) - 1/ν τ)) -
     (-1) - (1*Real.log t+ν τ*(t'/t))=Real.log ((2 - t)/(4*ν τ))
   linear_combination hcancel+hlog_split
  exact hd_alt.congr_of_eventuallyEq hev
 obtain ⟨c,hc,hslope⟩:=exists_hasDerivAt_eq_slope f _ (by norm_num:(0:ℝ) < 1)
  (fun τ hτ => (hd_f τ hτ).continuousAt.continuousWithinAt)
  (fun τ hτ => hd_f τ ⟨hτ.1.le,hτ.2.le⟩)
 have hf_eq:phi (m - 1) (y+1) - phi m y=Real.log ((2 - tOfQ (μ c/ν c))/(4*ν c)):=by
  have h0:f 0=phi m y:=by simp [f,μ,ν]
  have h1:f 1=phi (m - 1) (y+1):=by simp [f,μ,ν]
  rw [sub_zero,div_one,h1,h0] at hslope
  exact hslope.symm
 rw [hf_eq,← Real.log_inv]
 have hqp:0 < μ c/ν c:=(hseg c ⟨hc.1.le,hc.2.le⟩).2.2
 have ht:=tOfQ_mem hqp
 have hνc:y<=ν c:=by dsimp only [ν];linarith [hc.1]
 have hpos:0 < (2 - tOfQ (μ c/ν c))/(4*ν c) :=
  div_pos (by linarith [ht.2]) (by linarith)
 apply Real.log_le_log hpos
 rw [← one_div,div_le_div_iff₀ (by linarith) (by positivity)]
 nlinarith [ht.1]
lemma segment_comparability {m y s τ:ℝ}
  (hm:0 < m) (hy:1<=y) (hs0:0<=s) (hs:s<=m/2)
  (hτ0:0<=τ) (hτ1:τ<=1) :
  let μ:=m - τ*s
  let ν:=y+τ
  let d:=deltaOfQ (m/y)
  let dτ:=deltaOfQ (μ/ν)
  m/2<=μ∧μ<=m∧y<=ν∧ν<=2*y∧d/4<=dτ∧dτ<=d:=by
 intro μ ν d dτ
 have hμ_lo:m/2<=μ:=by dsimp only [μ];nlinarith
 have hμ_hi:μ<=m:=by dsimp only [μ];nlinarith
 have hν_lo:y<=ν:=by dsimp only [ν];linarith
 have hν_hi:ν<=2*y:=by dsimp only [ν];linarith
 have hμ_pos:0 < μ:=by linarith
 have hν_pos:0 < ν:=by linarith
 have hq_pos:0 < m/y:=div_pos hm (by linarith)
 have hqτ_pos:0 < μ/ν:=div_pos hμ_pos hν_pos
 have hqτ_le:μ/ν<=m/y:=div_le_div₀ hm.le hμ_hi (by linarith) hν_lo
 have hqτ_ge:(1/4:ℝ)*(m/y)<=μ/ν:=by
  rw [show (1/4:ℝ)*(m/y)=m/(4*y) by ring,div_le_div_iff₀ (by positivity) hν_pos]
  nlinarith
 have hdτ_le:dτ<=d:=deltaOfQ_mono hqτ_pos.le hqτ_le
 have hdτ_ge:d/4<=dτ:=by
  have h1:=deltaOfQ_scale_ge (c:=(1/4:ℝ)) (by norm_num) (by norm_num) hq_pos
  have h2:=deltaOfQ_mono (by positivity) hqτ_ge
  linarith
 exact ⟨hμ_lo,hμ_hi,hν_lo,hν_hi,hdτ_ge,hdτ_le⟩
lemma Xfun_step_bounds {m y s:ℝ} (hm:0 < m) (hy:1<=y) (hs0:0<=s) (hs:s<=m/2) :
  Xfun m y/32<=Xfun (m - s) (y+1)∧Xfun (m - s) (y+1)<=Xfun m y - s*deltaOfQ (m/y)^2:=by
 have hc:=segment_comparability hm hy hs0 hs (by norm_num:(0:ℝ)<=1) le_rfl
 simp only [one_mul] at hc
 obtain ⟨hμ_lo,_,_,_,hd_lo,hd_hi⟩:=hc
 set d:=deltaOfQ (m/y)
 set d1:=deltaOfQ ((m - s)/(y+1))
 have hd0:0 < d:=deltaOfQ_pos (div_pos hm (by linarith))
 have hd10:0 < d1:=deltaOfQ_pos (div_pos (by linarith) (by linarith))
 unfold Xfun
 change m*d^2/32<=(m - s)*d1^2∧(m - s)*d1^2<=m*d^2 - s*d^2
 constructor
 ·
  calc
   m*d^2/32=(m/2)*(d/4)^2:=by ring
   _<=(m - s)*d1^2:=mul_le_mul hμ_lo (pow_le_pow_left₀ (by positivity) hd_lo 2) (by positivity) (by linarith)
 ·
  calc
   (m - s)*d1^2<=(m - s)*d^2 :=
     mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd10.le hd_hi 2) (by linarith)
   _=m*d^2 - s*d^2:=by ring
lemma taylor2_bound {f f' f'':ℝ->ℝ} {M:ℝ} (_hM:0<=M)
  (h1:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt f (f' τ) τ)
  (h2:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt f' (f'' τ) τ)
  (hbd:∀ τ ∈ Set.Icc (0:ℝ) 1,|f'' τ| ≤ M) :
  |f 1 - f 0 - f' 0| ≤ M/2:=by
 have hstep:∀ {p p' p'':ℝ->ℝ},
   (∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt p (p' τ) τ) →
   (∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt p' (p'' τ) τ) →
   (∀ τ ∈ Set.Icc (0:ℝ) 1,p'' τ<=M) →
   p 1 - p 0 - p' 0<=M/2:=by
  intro p p' p'' hp1 hp2 hpb
  let g:ℝ->ℝ:=fun τ => p τ - p 0 - τ*p' 0 - M*τ^2/2
  let g':ℝ->ℝ:=fun τ => p' τ - p' 0 - M*τ
  have hg1:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt g (g' τ) τ:=fun τ hτ => by
   have ha:HasDerivAt (fun x => x*p' 0) (p' 0) τ:=by simpa using (hasDerivAt_id τ).mul_const (p' 0)
   have hb:HasDerivAt (fun x => M*x^2/2) (M*τ) τ:=by
    simpa using (((hasDerivAt_pow 2 τ).const_mul M).div_const 2).congr_deriv (by ring)
   exact (((hp1 τ hτ).sub_const (p 0)).fun_sub ha).fun_sub hb
  have hg2:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt g' (p'' τ - M) τ:=fun τ hτ => by
   have ha:HasDerivAt (fun x => M*x) M τ:=by simpa using (hasDerivAt_id τ).const_mul M
   exact ((hp2 τ hτ).sub_const (p' 0)).fun_sub ha
  have hg'_le:∀ τ ∈ Set.Icc (0:ℝ) 1,g' τ<=0:=fun τ hτ => by
   have ha:AntitoneOn g' (Set.Icc 0 1):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    ·
     exact fun x hx => (hg2 x hx).continuousAt.continuousWithinAt
    ·
     intro x hx;rw [interior_Icc] at hx
     exact (hg2 x ⟨hx.1.le,hx.2.le⟩).differentiableAt.differentiableWithinAt
    ·
     intro x hx;rw [interior_Icc] at hx;rw [(hg2 x ⟨hx.1.le,hx.2.le⟩).deriv]
     linarith [hpb x ⟨hx.1.le,hx.2.le⟩]
   simpa [g'] using ha ⟨le_rfl,by norm_num⟩ hτ hτ.1
  have ha:AntitoneOn g (Set.Icc 0 1):=by
   apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
   ·
    exact fun x hx => (hg1 x hx).continuousAt.continuousWithinAt
   ·
    intro x hx;rw [interior_Icc] at hx
    exact (hg1 x ⟨hx.1.le,hx.2.le⟩).differentiableAt.differentiableWithinAt
   ·
    intro x hx;rw [interior_Icc] at hx;rw [(hg1 x ⟨hx.1.le,hx.2.le⟩).deriv]
    exact hg'_le x ⟨hx.1.le,hx.2.le⟩
  have:=ha ⟨le_rfl,by norm_num⟩ ⟨by norm_num,le_rfl⟩ (by norm_num)
  simp only [g,mul_zero,zero_pow (by norm_num:2≠0),zero_div,sub_zero,mul_one,one_pow,sub_self] at this
  linarith
 have hu:=hstep h1 h2 (fun τ hτ => (abs_le.mp (hbd τ hτ)).2)
 have hl:=hstep (p:=fun x => -f x) (p':=fun x => -f' x) (p'':=fun x => -f'' x)
  (fun τ hτ => (h1 τ hτ).fun_neg) (fun τ hτ => (h2 τ hτ).fun_neg)
  (fun τ hτ => by linarith [(abs_le.mp (hbd τ hτ)).1])
 exact abs_le.mpr ⟨by linarith,hu⟩
lemma taylor3_bound {f f' f'' f''':ℝ->ℝ} {M:ℝ} (_hM:0<=M)
  (h1:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt f (f' τ) τ)
  (h2:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt f' (f'' τ) τ)
  (h3:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt f'' (f''' τ) τ)
  (hbd:∀ τ ∈ Set.Icc (0:ℝ) 1,|f''' τ| ≤ M) :
  |f 1 - f 0 - f' 0 - f'' 0/2| ≤ M/6:=by
 have hstep:∀ {p p' p'' p''':ℝ->ℝ},
   (∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt p (p' τ) τ) →
   (∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt p' (p'' τ) τ) →
   (∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt p'' (p''' τ) τ) →
   (∀ τ ∈ Set.Icc (0:ℝ) 1,p''' τ<=M) →
   p 1 - p 0 - p' 0 - p'' 0/2<=M/6:=by
  intro p p' p'' p''' hp1 hp2 hp3 hpb
  let g:ℝ->ℝ:=fun τ => p τ - p 0 - τ*p' 0 - τ^2*p'' 0/2 - M*τ^3/6
  let g':ℝ->ℝ:=fun τ => p' τ - p' 0 - τ*p'' 0 - M*τ^2/2
  let g'':ℝ->ℝ:=fun τ => p'' τ - p'' 0 - M*τ
  have hg1:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt g (g' τ) τ:=fun τ hτ => by
   have ha:HasDerivAt (fun x => x*p' 0) (p' 0) τ:=by simpa using (hasDerivAt_id τ).mul_const (p' 0)
   have hb:HasDerivAt (fun x => x^2*p'' 0/2) (τ*p'' 0) τ:=by
    simpa using (((hasDerivAt_pow 2 τ).mul_const (p'' 0)).div_const 2).congr_deriv (by ring)
   have hc:HasDerivAt (fun x => M*x^3/6) (M*τ^2/2) τ:=by
    simpa using (((hasDerivAt_pow 3 τ).const_mul M).div_const 6).congr_deriv (by ring)
   exact ((((hp1 τ hτ).sub_const (p 0)).fun_sub ha).fun_sub hb).fun_sub hc
  have hg2:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt g' (g'' τ) τ:=fun τ hτ => by
   have ha:HasDerivAt (fun x => x*p'' 0) (p'' 0) τ:=by simpa using (hasDerivAt_id τ).mul_const (p'' 0)
   have hb:HasDerivAt (fun x => M*x^2/2) (M*τ) τ:=by
    simpa using (((hasDerivAt_pow 2 τ).const_mul M).div_const 2).congr_deriv (by ring)
   exact (((hp2 τ hτ).sub_const (p' 0)).fun_sub ha).fun_sub hb
  have hg3:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt g'' (p''' τ - M) τ:=fun τ hτ => by
   have ha:HasDerivAt (fun x => M*x) M τ:=by simpa using (hasDerivAt_id τ).const_mul M
   exact ((hp3 τ hτ).sub_const (p'' 0)).fun_sub ha
  have hg''_le:∀ τ ∈ Set.Icc (0:ℝ) 1,g'' τ<=0:=fun τ hτ => by
   have ha:AntitoneOn g'' (Set.Icc 0 1):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    ·
     exact fun x hx => (hg3 x hx).continuousAt.continuousWithinAt
    ·
     intro x hx;rw [interior_Icc] at hx
     exact (hg3 x ⟨hx.1.le,hx.2.le⟩).differentiableAt.differentiableWithinAt
    ·
     intro x hx;rw [interior_Icc] at hx;rw [(hg3 x ⟨hx.1.le,hx.2.le⟩).deriv]
     linarith [hpb x ⟨hx.1.le,hx.2.le⟩]
   simpa [g''] using ha ⟨le_rfl,by norm_num⟩ hτ hτ.1
  have hg'_le:∀ τ ∈ Set.Icc (0:ℝ) 1,g' τ<=0:=fun τ hτ => by
   have ha:AntitoneOn g' (Set.Icc 0 1):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    ·
     exact fun x hx => (hg2 x hx).continuousAt.continuousWithinAt
    ·
     intro x hx;rw [interior_Icc] at hx
     exact (hg2 x ⟨hx.1.le,hx.2.le⟩).differentiableAt.differentiableWithinAt
    ·
     intro x hx;rw [interior_Icc] at hx;rw [(hg2 x ⟨hx.1.le,hx.2.le⟩).deriv]
     exact hg''_le x ⟨hx.1.le,hx.2.le⟩
   simpa [g'] using ha ⟨le_rfl,by norm_num⟩ hτ hτ.1
  have ha:AntitoneOn g (Set.Icc 0 1):=by
   apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
   ·
    exact fun x hx => (hg1 x hx).continuousAt.continuousWithinAt
   ·
    intro x hx;rw [interior_Icc] at hx
    exact (hg1 x ⟨hx.1.le,hx.2.le⟩).differentiableAt.differentiableWithinAt
   ·
    intro x hx;rw [interior_Icc] at hx;rw [(hg1 x ⟨hx.1.le,hx.2.le⟩).deriv]
    exact hg'_le x ⟨hx.1.le,hx.2.le⟩
  have:=ha ⟨le_rfl,by norm_num⟩ ⟨by norm_num,le_rfl⟩ (by norm_num)
  simp only [g,mul_zero,zero_pow (by norm_num:2≠0),zero_pow (by norm_num:3≠0),
   zero_div,sub_zero,mul_one,one_pow,sub_self] at this
  linarith
 have hu:=hstep h1 h2 h3 (fun τ hτ => (abs_le.mp (hbd τ hτ)).2)
 have hl:=hstep (p:=fun x => -f x) (p':=fun x => -f' x)
  (p'':=fun x => -f'' x) (p''':=fun x => -f''' x)
  (fun τ hτ => (h1 τ hτ).fun_neg) (fun τ hτ => (h2 τ hτ).fun_neg)
  (fun τ hτ => (h3 τ hτ).fun_neg) (fun τ hτ => by linarith [(abs_le.mp (hbd τ hτ)).1])
 exact abs_le.mpr ⟨by linarith,hu⟩
lemma Ffun_bound {d:ℝ} (hd0:0<=d) (_hd1:d<=1) : |Ffun d| ≤ 6:=by
 unfold Ffun
 have h1:0<=d/(2+d)∧d/(2+d)<=1:=⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
 have h2:0<=(3/2:ℝ)*d/(1+d)∧(3/2:ℝ)*d/(1+d)<=3/2 :=
  ⟨by positivity,(div_le_iff₀ (by linarith)).mpr (by linarith)⟩
 have h3:0<=(1/2:ℝ)*d*(1+2*d)/(1+d+d^2) ∧
   (1/2:ℝ)*d*(1+2*d)/(1+d+d^2)<=3/2 :=
  ⟨by positivity,(div_le_iff₀ (by nlinarith)).mpr (by nlinarith)⟩
 rw [abs_le];constructor <;> linarith
theorem Bfun_bound {m y s:ℝ} (hm:0 < m) (hy:0 < y) (hs:1<=s) :
  let d:=deltaOfQ (m/y)
  let u:=s*d^2
  let X:=m*d^2
  |Bfun m y s| ≤ 33*(u+u^2)/X:=by
 intro d u X
 have hq:0 < m/y:=div_pos hm hy
 have hd0:0 < d:=deltaOfQ_pos hq
 have hd1:d<=1:=(deltaOfQ_lt_one hq.le).le
 have hX_pos:0 < X:=mul_pos hm (sq_pos_of_pos hd0)
 have huX:u/X=s/m:=by dsimp only [u,X];field_simp [hm.ne',hd0.ne']
 have hP_pos:0 < Pfun m d:=by
  unfold Pfun
  have hD:0 < 1+d+d^2:=by nlinarith only [hd0]
  positivity
 have hP_le:Pfun m d<=3/(2*m):=by
  unfold Pfun
  have hD:1<=1+d+d^2:=by nlinarith only [hd0]
  rw [div_le_div_iff₀ (by nlinarith only [hm,hD]) (by positivity)]
  nlinarith only [hm,hd1,hD]
 have hR_nn:0<=Rfun d s:=by
  unfold Rfun
  have h1:0<=1 - d^2:=by nlinarith only [hd0,hd1]
  have h2:0<=(1 - d^2)*s:=mul_nonneg h1 (by linarith)
  nlinarith only [h2,hd0]
 have hR_le:Rfun d s<=3*s:=by
  unfold Rfun
  have h1:(1 - d^2)*s<=s:=by nlinarith only [sq_nonneg d,hs]
  have h2:d*(2+d)/2<=3/2:=by nlinarith only [hd0,hd1]
  linarith
 have hF_bd : |Ffun d| ≤ 6:=Ffun_bound hd0.le hd1
 have hQ_bd : |Qfun d s| ≤ 2*d^2*s^2+6*s:=by
  unfold Qfun
  have h1:0<=2*d^2*s^2:=by positivity
  have h2a:2*d*(1+d)<=4:=by nlinarith only [hd0,hd1]
  have h2:0<=2*d*(1+d)*s∧2*d*(1+d)*s<=4*s :=
   ⟨by positivity,mul_le_mul_of_nonneg_right h2a (by linarith)⟩
  have h3:0<=d*(2+2*d+d^2)/(2*(1+d)) ∧
    d*(2+2*d+d^2)/(2*(1+d))<=2:=by
   refine ⟨by positivity,(div_le_iff₀ (by linarith)).mpr (by nlinarith only [hd0,hd1])⟩
  rw [abs_le];constructor <;> linarith
 have ht1 : |-Pfun m d*Rfun d s*Ffun d| ≤ 27*(s/m):=by
  rw [show -Pfun m d*Rfun d s*Ffun d = -(Pfun m d*Rfun d s*Ffun d) by ring,
   abs_neg,abs_mul,abs_mul,abs_of_pos hP_pos,abs_of_nonneg hR_nn]
  calc
   Pfun m d*Rfun d s * |Ffun d|
    ≤ (3/(2*m))*(3*s)*6 :=
     mul_le_mul (mul_le_mul hP_le hR_le hR_nn (by positivity)) hF_bd (abs_nonneg _) (by positivity)
   _=27*(s/m):=by ring
 have ht2 : |s/m| = s/m:=abs_of_pos (div_pos (by linarith) hm)
 have ht3 : |(1/2:ℝ)*(Pfun m d*Qfun d s)| ≤ (3/2:ℝ)*(d^2*s^2/m)+(9/2:ℝ)*(s/m):=by
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1/2),abs_of_pos hP_pos]
  calc
   (1/2:ℝ)*(Pfun m d * |Qfun d s|)
    ≤ (1/2:ℝ)*((3/(2*m))*(2*d^2*s^2+6*s)) :=
     mul_le_mul_of_nonneg_left (mul_le_mul hP_le hQ_bd (abs_nonneg _) (by positivity)) (by norm_num)
   _=(3/2:ℝ)*(d^2*s^2/m)+(9/2:ℝ)*(s/m):=by ring
 unfold Bfun
 change |-Pfun m d*Rfun d s*Ffun d+s/m+(1/2:ℝ)*(Pfun m d*Qfun d s)| ≤ _
 have htri1:=abs_add_le (-Pfun m d*Rfun d s*Ffun d+s/m) ((1/2:ℝ)*(Pfun m d*Qfun d s))
 have htri2:=abs_add_le (-Pfun m d*Rfun d s*Ffun d) (s/m)
 have hsm_u:s/m=u/X:=huX.symm
 have hs2_u:d^2*s^2/m=u^2/X:=by
  dsimp only [u,X];field_simp [hm.ne',hd0.ne']
 have hnn1:0<=u/X:=by positivity
 have hnn2:0<=u^2/X:=by positivity
 linarith [show 33*(u+u^2)/X=33*(u/X)+33*(u^2/X) by ring]
set_option maxHeartbeats 800000 in
theorem epsFun_bound {m y s:ℝ} (hm:0 < m) (hy:1<=y) (hs1:1<=s) (hs2:s<=m/2) :
  let d0:=deltaOfQ (m/y)
  let u:=s*d0^2
  let X:=m*d0^2
  |epsFun m y s| ≤ 3000*(u^2+u^3)/X^2:=by
 intro d0 u X
 have hy_pos:0 < y:=by linarith
 have hs0:0<=s:=by linarith
 have hq0:0 < m/y:=div_pos hm hy_pos
 have ht0:=tOfQ_mem hq0
 have hd0_pos:0 < d0:=deltaOfQ_pos hq0
 have hd0_le:d0<=1:=(deltaOfQ_lt_one hq0.le).le
 have hX_pos:0 < X:=mul_pos hm (sq_pos_of_pos hd0_pos)
 have huX:u/X=s/m:=by dsimp only [u,X];field_simp [hm.ne',hd0_pos.ne']
 let μ:ℝ->ℝ:=fun τ => m - τ*s
 let ν:ℝ->ℝ:=fun τ => y+τ
 let q:ℝ->ℝ:=fun τ => μ τ/ν τ
 let t:ℝ->ℝ:=fun τ => tOfQ (q τ)
 let d:ℝ->ℝ:=fun τ => 1 - t τ
 let P:ℝ->ℝ:=fun τ => Pfun (μ τ) (d τ)
 let R:ℝ->ℝ:=fun τ => Rfun (d τ) s
 let γ:ℝ->ℝ:=fun τ => -P τ*R τ
 let Q:ℝ->ℝ:=fun τ => Qfun (d τ) s
 let Lτ:ℝ->ℝ:=fun τ => Lfun (μ τ) (ν τ)
 let L1:ℝ->ℝ:=fun τ => (s - 1)*Real.log (t τ)+s*Real.log (1+d τ) - s*Real.log 4 - (s - 1)*Real.log (ν τ)
 let L2:ℝ->ℝ:=fun τ => P τ*Q τ
 let aτ:ℝ->ℝ:=fun τ => afun (μ τ) (ν τ)
 let F:ℝ->ℝ:=fun τ => Ffun (d τ)
 let a1:ℝ->ℝ:=fun τ => γ τ*F τ+s/μ τ
 have hseg:∀ τ ∈ Set.Icc (0:ℝ) 1,
   m/2<=μ τ∧μ τ<=m∧y<=ν τ∧ν τ<=2*y ∧
   0 < μ τ∧0 < ν τ∧0 < q τ∧t τ ∈ Set.Ioo (0:ℝ) 1 ∧
   d0/4<=d τ∧d τ<=d0∧0 < d τ∧d τ<=1:=fun τ hτ => by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:=segment_comparability hm hy hs0 hs2 hτ.1 hτ.2
  have hμp:0 < μ τ:=by linarith
  have hνp:0 < ν τ:=by linarith
  have hqp:0 < q τ:=div_pos hμp hνp
  have htm:=tOfQ_mem hqp
  exact ⟨h1,h2,h3,h4,hμp,hνp,hqp,htm,h5,h6,by dsimp only [d];linarith [htm.2],
   by dsimp only [d];linarith [htm.1]⟩
 have hd_μ:∀ τ,HasDerivAt μ (-s) τ:=fun τ => by
  simpa using (hasDerivAt_const τ m).fun_sub ((hasDerivAt_id τ).mul_const s)
 have hd_ν:∀ τ,HasDerivAt ν 1 τ:=fun τ => by
  simpa using (hasDerivAt_const τ y).fun_add (hasDerivAt_id τ)
 have hd_q:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt q (-(s+q τ)/ν τ) τ:=fun τ hτ => by
  obtain ⟨_,_,_,_,_,hνp,_,_,_,_,_,_⟩:=hseg τ hτ
  refine ((hd_μ τ).fun_div (hd_ν τ) hνp.ne').congr_deriv ?_
  dsimp only [q];field_simp [hνp.ne'];ring
 have hd_t:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt t (-γ τ*d τ) τ:=fun τ hτ => by
  obtain ⟨_,_,_,_,hμp,hνp,hqp,htm,_,_,hdp,hdle⟩:=hseg τ hτ
  have h1:=(hasDerivAt_tOfQ hqp).comp τ (hd_q τ hτ)
  refine h1.congr_deriv ?_
  have hty:=t_div_y_eq hμp hνp
  have hqt:q τ*t τ=d τ*(2+d τ)/(2*(1+d τ)):=by
   have hq1:=q_eq_delta_formula hqp
   change q τ=d τ*(2+d τ)/(2*(1 - d τ^2)) at hq1
   have h1d2:1 - d τ^2=t τ*(1+d τ):=by dsimp only [d];ring
   rw [h1d2] at hq1
   field_simp [htm.1.ne',(show 1+d τ≠0 by linarith)] at hq1 ⊢
   linarith
  have hD_pos:0 < 1+d τ+d τ^2:=by nlinarith
  have h1d_pos:0 < 1+d τ:=by linarith
  have h1d:1 - d τ=t τ:=by dsimp only [d];ring
  dsimp only [γ,P,R,Pfun,Rfun]
  change -(t τ)^2*(1+d τ)^2/(1+d τ+d τ^2)*(-(s+q τ)/ν τ)=_
  have hstep1 : -(t τ)^2*(1+d τ)^2/(1+d τ+d τ^2)*(-(s+q τ)/ν τ) =
    (t τ/ν τ)*(t τ*s+q τ*t τ)*(1+d τ)^2/(1+d τ+d τ^2):=by
   field_simp [hνp.ne',hD_pos.ne']
  rw [hstep1,hty,hqt]
  change d τ*(2+d τ)/(2*μ τ*(1+d τ))*(t τ*s+d τ*(2+d τ)/(2*(1+d τ))) *
    (1+d τ)^2/(1+d τ+d τ^2)=_
  rw [← h1d]
  field_simp [hμp.ne',h1d_pos.ne',hD_pos.ne']
  ring
 have hd_d:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt d (γ τ*d τ) τ:=fun τ hτ => by
  simpa [d] using (hasDerivAt_const τ (1:ℝ)).fun_sub (hd_t τ hτ)
 have hP_bd:∀ τ ∈ Set.Icc (0:ℝ) 1,0 < P τ∧P τ<=3/m:=fun τ hτ => by
  obtain ⟨hμ1,_,_,_,hμp,_,_,_,_,_,hdp,hdle⟩:=hseg τ hτ
  have hD_ge:1<=1+d τ+d τ^2:=by nlinarith
  refine ⟨by dsimp only [P,Pfun];positivity,?_⟩
  dsimp only [P,Pfun]
  rw [div_le_div_iff₀ (by positivity) hm];nlinarith
 have hγ_bd:∀ τ ∈ Set.Icc (0:ℝ) 1,|γ τ| ≤ 9*u/X:=fun τ hτ => by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hdp,hdle⟩:=hseg τ hτ
  obtain ⟨hPp,hPle⟩:=hP_bd τ hτ
  have hRnn:0<=R τ:=by
   dsimp only [R,Rfun]
   have h1:0<=1 - d τ^2:=by nlinarith only [hdp,hdle]
   have h2:0<=(1 - d τ^2)*s:=mul_nonneg h1 hs0
   nlinarith only [h2,hdp]
  have hRle:R τ<=3*s:=by
   dsimp only [R,Rfun]
   have h1:(1 - d τ^2)*s<=s:=by nlinarith only [sq_nonneg (d τ),hs1]
   have h2:d τ*(2+d τ)/2<=3/2:=by nlinarith only [hdp,hdle]
   linarith
  rw [show γ τ = -(P τ*R τ) by dsimp only [γ];ring,abs_neg,abs_of_nonneg (mul_nonneg hPp.le hRnn)]
  calc
   P τ*R τ<=(3/m)*(3*s):=mul_le_mul hPle hRle hRnn (by positivity)
   _=9*u/X:=by rw [show (3/m)*(3*s)=9*(s/m) by ring,← huX];ring
 let P':ℝ->ℝ:=fun τ =>
  ((γ τ*d τ)*(1+d τ+d τ^2) - (2+d τ)*((1+2*d τ)*(γ τ*d τ))) /
   (2*μ τ*(1+d τ+d τ^2)^2) +
  (2+d τ)*s/(2*μ τ^2*(1+d τ+d τ^2))
 have hd_P:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt P (P' τ) τ:=fun τ hτ => by
  obtain ⟨_,_,_,_,hμp,_,_,_,_,_,hdp,_⟩:=hseg τ hτ
  have hD_pos:0 < 1+d τ+d τ^2:=by nlinarith
  have hnum:HasDerivAt (fun x => 2+d x) (γ τ*d τ) τ:=by
   simpa using (hasDerivAt_const τ (2:ℝ)).fun_add (hd_d τ hτ)
  have hD':HasDerivAt (fun x => 1+d x+d x^2) ((1+2*d τ)*(γ τ*d τ)) τ:=by
   have hsq:HasDerivAt (fun x => d x^2) (2*d τ*(γ τ*d τ)) τ:=by
    simpa [Function.comp_def] using (hasDerivAt_pow 2 (d τ)).comp τ (hd_d τ hτ)
   exact (((hasDerivAt_const τ (1:ℝ)).fun_add (hd_d τ hτ)).fun_add hsq).congr_deriv (by ring)
  have hden:HasDerivAt (fun x => 2*μ x*(1+d x+d x^2))
    ((-2*s)*(1+d τ+d τ^2)+(2*μ τ)*((1+2*d τ)*(γ τ*d τ))) τ:=by
   have h2μ:HasDerivAt (fun x => 2*μ x) (-2*s) τ:=by
    simpa using ((hd_μ τ).const_mul 2).congr_deriv (by ring)
   exact h2μ.fun_mul hD'
  refine (hnum.fun_div hden (by positivity)).congr_deriv ?_
  dsimp only [P'];field_simp [hμp.ne',hD_pos.ne'];ring
 have hP'_bd:∀ τ ∈ Set.Icc (0:ℝ) 1,|P' τ| ≤ 100*u/(m*X):=fun τ hτ => by
  obtain ⟨hμ1,_,_,_,hμp,_,_,_,_,_,hdp,hdle⟩:=hseg τ hτ
  have hγ:=hγ_bd τ hτ
  have hD_ge:1<=1+d τ+d τ^2:=by nlinarith
  have hD_le:1+d τ+d τ^2<=3:=by nlinarith
  have ht1 : |((γ τ*d τ)*(1+d τ+d τ^2) - (2+d τ)*((1+2*d τ)*(γ τ*d τ))) /
    (2*μ τ*(1+d τ+d τ^2)^2)| ≤ 90*u/(m*X):=by
   have hfac:(γ τ*d τ)*(1+d τ+d τ^2) - (2+d τ)*((1+2*d τ)*(γ τ*d τ)) =
     γ τ*(-(d τ*(1+4*d τ+d τ^2))):=by ring
   rw [hfac,abs_div,abs_mul,abs_neg,abs_of_pos (by nlinarith:0 < d τ*(1+4*d τ+d τ^2)),
    abs_of_pos (by positivity:0 < 2*μ τ*(1+d τ+d τ^2)^2)]
   have hpoly_le:d τ*(1+4*d τ+d τ^2)<=6:=by nlinarith
   have hden_ge:m<=2*μ τ*(1+d τ+d τ^2)^2:=by
    have hD2:1<=(1+d τ+d τ^2)^2:=by nlinarith
    nlinarith
   calc
    |γ τ| * (d τ*(1+4*d τ+d τ^2))/(2*μ τ*(1+d τ+d τ^2)^2)
     ≤ (9*u/X)*6/m:=by
      apply div_le_div₀ (by positivity)
       (mul_le_mul hγ hpoly_le (by positivity) (by positivity)) hm hden_ge
    _=54*u/(m*X):=by ring
    _<=90*u/(m*X):=by gcongr;norm_num
  have ht2 : |(2+d τ)*s/(2*μ τ^2*(1+d τ+d τ^2))| ≤ 10*u/(m*X):=by
   rw [abs_of_pos (by positivity)]
   have hμ2:m^2/4<=μ τ^2:=by
    have:=pow_le_pow_left₀ (by linarith:0<=m/2) hμ1 2
    linarith [show (m/2)^2=m^2/4 by ring]
   have hden:m^2/2<=2*μ τ^2*(1+d τ+d τ^2):=by nlinarith
   calc
    (2+d τ)*s/(2*μ τ^2*(1+d τ+d τ^2))
     ≤ 3*s/(m^2/2):=by
      apply div_le_div₀ (by positivity) (by nlinarith) (by positivity) hden
    _=6*(s/m)/m:=by ring
    _=6*(u/X)/m:=by rw [huX]
    _=6*u/(m*X):=by ring
    _<=10*u/(m*X):=by gcongr;norm_num
  have htri:=abs_add_le
   (((γ τ*d τ)*(1+d τ+d τ^2) - (2+d τ)*((1+2*d τ)*(γ τ*d τ))) /
    (2*μ τ*(1+d τ+d τ^2)^2))
   ((2+d τ)*s/(2*μ τ^2*(1+d τ+d τ^2)))
  dsimp only [P'];linarith [show 90*u/(m*X)+10*u/(m*X)=100*u/(m*X) by ring]
 have hd_Lτ:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt Lτ (L1 τ) τ:=fun τ hτ => by
  obtain ⟨_,_,_,_,hμp,hνp,hqp,htm,_,_,hdp,_⟩:=hseg τ hτ
  let Lalt:ℝ->ℝ:=fun x =>
   (μ x+ν x)*Real.log (ν x) - μ x*Real.log (t x*(1+d x)/4) - ν x*Real.log (t x) - μ x - ν x
  have hev:Lτ =ᶠ[nhds τ] Lalt:=by
   have hμc:ContinuousAt μ τ:=(hd_μ τ).continuousAt
   have hνc:ContinuousAt ν τ:=(hd_ν τ).continuousAt
   have htc:ContinuousAt t τ:=(hd_t τ hτ).continuousAt
   filter_upwards [hμc.eventually (lt_mem_nhds hμp),hνc.eventually (lt_mem_nhds hνp),
    htc.eventually (lt_mem_nhds htm.1),htc.eventually (gt_mem_nhds htm.2)] with x hμx hνx htx1 htx2
   dsimp only [Lτ,Lalt,Lfun,phi,hstar,zFun]
   rw [if_neg hμx.ne']
   have h2t:2 - t x=1+d x:=by dsimp only [d];ring
   have hpos:0 < t x*(1+d x)/4:=by dsimp only [d];nlinarith
   change -μ x*Real.log (t x*(2 - t x)/4/ν x) - μ x - ν x*Real.log (t x) +
     ν x*Real.log (ν x) - ν x=_
   rw [h2t,Real.log_div hpos.ne' hνx.ne'];ring
  have hd_alt:HasDerivAt Lalt (L1 τ) τ:=by
   have h1:HasDerivAt (fun x => μ x+ν x) (-s+1) τ:=(hd_μ τ).fun_add (hd_ν τ)
   have h2:HasDerivAt (fun x => Real.log (ν x)) (1/ν τ) τ:=by
    simpa [one_div] using (hd_ν τ).log hνp.ne'
   have h3:HasDerivAt (fun x => Real.log (t x)) ((-γ τ*d τ)/t τ) τ:=(hd_t τ hτ).log htm.1.ne'
   have h4:HasDerivAt (fun x => Real.log (t x*(1+d x)/4))
     (((-γ τ*d τ)*(1+d τ)+t τ*(γ τ*d τ))/(t τ*(1+d τ))) τ:=by
    have h1d:HasDerivAt (fun x => 1+d x) (γ τ*d τ) τ:=by
     simpa using (hasDerivAt_const τ (1:ℝ)).fun_add (hd_d τ hτ)
    have hprod:=(hd_t τ hτ).fun_mul h1d
    have hdiv:=hprod.div_const 4
    have htτ_pos:0 < t τ:=htm.1
    have hpos:t τ*(1+d τ)/4≠0:=by positivity
    refine (hdiv.log hpos).congr_deriv ?_
    field_simp [htm.1.ne',(show 1+d τ≠0 by linarith)]
   have hcomb:=(((h1.fun_mul h2).fun_sub ((hd_μ τ).fun_mul h4)).fun_sub
    ((hd_ν τ).fun_mul h3)).fun_sub (hd_μ τ) |>.fun_sub (hd_ν τ)
   refine hcomb.congr_deriv ?_
   have hlog4:Real.log (t τ*(1+d τ)/4)=Real.log (t τ)+Real.log (1+d τ) - Real.log 4:=by
    rw [Real.log_div (mul_pos htm.1 (by linarith)).ne' (by norm_num:(4:ℝ)≠0),
     Real.log_mul htm.1.ne' (by linarith:1+d τ≠0)]
   have hq_id:q τ=d τ*(2+d τ)/(2*(1 - d τ^2)):=q_eq_delta_formula hqp
   have hμ_eq:μ τ=ν τ*(d τ*(2+d τ))/(2*(t τ*(1+d τ))):=by
    have h1d2:1 - d τ^2=t τ*(1+d τ):=by dsimp only [d];ring
    rw [h1d2] at hq_id;dsimp only [q] at hq_id
    field_simp [hνp.ne',htm.1.ne',(show 1+d τ≠0 by linarith)] at hq_id ⊢;linarith
   have ht'_eq : -γ τ*d τ=t τ^2*(1+d τ)^2*(s+q τ)/(ν τ*(1+d τ+d τ^2)):=by
    have hty:=t_div_y_eq hμp hνp
    have h1d:1 - d τ=t τ:=by dsimp only [d];ring
    have hD_pos:0 < 1+d τ+d τ^2:=by nlinarith
    dsimp only [γ,P,R,Pfun,Rfun]
    rw [hμ_eq,hq_id]
    have h1d2:1 - d τ^2=t τ*(1+d τ):=by dsimp only [d];ring
    rw [h1d2]
    field_simp [hνp.ne',htm.1.ne',(show 1+d τ≠0 by linarith),hD_pos.ne',hdp.ne',
     (show 2+d τ≠0 by linarith)]
   have hcancel:(μ τ+ν τ)*(1/ν τ) -
     μ τ*(((-γ τ*d τ)*(1+d τ)+t τ*(γ τ*d τ))/(t τ*(1+d τ))) -
     ν τ*((-γ τ*d τ)/t τ) - (-s) - 1=0:=by
    have hγd:γ τ*d τ = -(-γ τ*d τ):=by ring
    rw [hγd,ht'_eq,hq_id,hμ_eq]
    have h1d:1 - d τ=t τ:=by dsimp only [d];ring
    have h1d2:1 - d τ^2=t τ*(1+d τ):=by dsimp only [d];ring
    have hD_pos:0 < 1+d τ+d τ^2:=by nlinarith
    rw [h1d2]
    field_simp [hνp.ne',htm.1.ne',(show 1+d τ≠0 by linarith),hD_pos.ne']
    rw [← h1d];ring
   dsimp only [L1]
   rw [hlog4]
   linear_combination hcancel
  exact hd_alt.congr_of_eventuallyEq hev
 have hd_L1:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt L1 (L2 τ) τ:=fun τ hτ => by
  obtain ⟨_,_,_,_,hμp,hνp,hqp,htm,_,_,hdp,_⟩:=hseg τ hτ
  have h1:HasDerivAt (fun x => (s - 1)*Real.log (t x)) ((s - 1)*((-γ τ*d τ)/t τ)) τ :=
   ((hd_t τ hτ).log htm.1.ne').const_mul (s - 1)
  have h2:HasDerivAt (fun x => s*Real.log (1+d x)) (s*((γ τ*d τ)/(1+d τ))) τ:=by
   have h1d:HasDerivAt (fun x => 1+d x) (γ τ*d τ) τ:=by
    simpa using (hasDerivAt_const τ (1:ℝ)).fun_add (hd_d τ hτ)
   exact (h1d.log (by linarith)).const_mul s
  have h3:HasDerivAt (fun x => (s - 1)*Real.log (ν x)) ((s - 1)*(1/ν τ)) τ:=by
   simpa [one_div] using ((hd_ν τ).log hνp.ne').const_mul (s - 1)
  refine (((h1.fun_add h2).sub_const (s*Real.log 4)).fun_sub h3).congr_deriv ?_
  have h1ν:1/ν τ=d τ*(2+d τ)/(2*μ τ*t τ*(1+d τ)):=by
   have hty:=t_div_y_eq hμp hνp
   change t τ/ν τ=d τ*(2+d τ)/(2*μ τ*(1+d τ)) at hty
   field_simp [htm.1.ne',hνp.ne',hμp.ne',(show 1+d τ≠0 by linarith)] at hty ⊢;linarith
  have h1d:1 - d τ=t τ:=by dsimp only [d];ring
  have hD_pos:0 < 1+d τ+d τ^2:=by nlinarith
  dsimp only [L2,γ,P,R,Q,Pfun,Rfun,Qfun]
  rw [h1ν,← h1d]
  field_simp [hμp.ne',(show 1 - d τ≠0 by linarith [htm.1]),(show 1+d τ≠0 by linarith),hD_pos.ne']
  ring
 let Q':ℝ->ℝ:=fun τ =>
  γ τ*(4*d τ^2*s^2 - 2*d τ*(1+2*d τ)*s +
   d τ*(2+4*d τ+5*d τ^2+2*d τ^3)/(2*(1+d τ)^2))
 have hd_Q:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt Q (Q' τ) τ:=fun τ hτ => by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hdp,_⟩:=hseg τ hτ
  have h1:HasDerivAt (fun x => 2*d x^2*s^2) (4*d τ*(γ τ*d τ)*s^2) τ:=by
   have:=(((hasDerivAt_pow 2 (d τ)).comp τ (hd_d τ hτ)).const_mul 2).mul_const (s^2)
   exact this.congr_deriv (by ring)
  have h2:HasDerivAt (fun x => 2*d x*(1+d x)*s) (2*(1+2*d τ)*(γ τ*d τ)*s) τ:=by
   have ha:=(hd_d τ hτ).const_mul 2
   have hb:HasDerivAt (fun x => 1+d x) (γ τ*d τ) τ:=by
    simpa using (hasDerivAt_const τ (1:ℝ)).fun_add (hd_d τ hτ)
   exact ((ha.fun_mul hb).mul_const s).congr_deriv (by ring)
  have h3:HasDerivAt (fun x => d x*(2+2*d x+d x^2)/(2*(1+d x)))
    (γ τ*d τ*(2+4*d τ+5*d τ^2+2*d τ^3)/(2*(1+d τ)^2)) τ:=by
   have hpoly:HasDerivAt (fun x => d x*(2+2*d x+d x^2))
     ((2+4*d τ+3*d τ^2)*(γ τ*d τ)) τ:=by
    have hsq:HasDerivAt (fun x => d x^2) (2*d τ*(γ τ*d τ)) τ:=by
     simpa [Function.comp_def] using (hasDerivAt_pow 2 (d τ)).comp τ (hd_d τ hτ)
    have hmid:HasDerivAt (fun x => 2+2*d x+d x^2) ((2+2*d τ)*(γ τ*d τ)) τ :=
     (((hasDerivAt_const τ (2:ℝ)).fun_add ((hd_d τ hτ).const_mul 2)).fun_add hsq).congr_deriv (by ring)
    exact ((hd_d τ hτ).fun_mul hmid).congr_deriv (by ring)
   have hden:HasDerivAt (fun x => 2*(1+d x)) (2*(γ τ*d τ)) τ:=by
    simpa using ((hasDerivAt_const τ (1:ℝ)).fun_add (hd_d τ hτ)).const_mul 2
   refine (hpoly.fun_div hden (by linarith)).congr_deriv ?_
   field_simp [(show 1+d τ≠0 by linarith)];ring
  exact ((h1.fun_sub h2).fun_add h3).congr_deriv (by dsimp only [Q'];ring)
 let L3:ℝ->ℝ:=fun τ => P' τ*Q τ+P τ*Q' τ
 have hd_L2:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt L2 (L3 τ) τ:=fun τ hτ =>
  (hd_P τ hτ).fun_mul (hd_Q τ hτ)
 have hL3_bd:∀ τ ∈ Set.Icc (0:ℝ) 1,|L3 τ| ≤ 1200*(u^2+u^3)/X^2:=fun τ hτ => by
  obtain ⟨_,_,_,_,_,_,_,_,_,hd2,hdp,hdle⟩:=hseg τ hτ
  obtain ⟨hPp,hPle⟩:=hP_bd τ hτ
  have hP':=hP'_bd τ hτ
  have hγ:=hγ_bd τ hτ
  have hQ_bd : |Q τ| ≤ 2*d0^2*s^2+6*s:=by
   dsimp only [Q,Qfun]
   have h1:d τ^2*s^2<=d0^2*s^2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdp.le hd2 2) (sq_nonneg s)
   have h2a:2*d τ*(1+d τ)<=4:=by nlinarith only [hdp,hdle]
   have h2:0<=2*d τ*(1+d τ)*s∧2*d τ*(1+d τ)*s<=4*s :=
    ⟨by positivity,mul_le_mul_of_nonneg_right h2a hs0⟩
   have h3:0<=d τ*(2+2*d τ+d τ^2)/(2*(1+d τ)) ∧
     d τ*(2+2*d τ+d τ^2)/(2*(1+d τ))<=2 :=
    ⟨by positivity,(div_le_iff₀ (by linarith)).mpr (by nlinarith only [hdp,hdle])⟩
   rw [abs_le];constructor <;> linarith only [h1,h2.1,h2.2,h3.1,h3.2,hs1,sq_nonneg (d τ*s)]
  have hQ'_bd : |Q' τ| ≤ (9*u/X)*(4*d0^2*s^2+13*s):=by
   dsimp only [Q'];rw [abs_mul]
   have hmid : |4*d τ^2*s^2 - 2*d τ*(1+2*d τ)*s +
     d τ*(2+4*d τ+5*d τ^2+2*d τ^3)/(2*(1+d τ)^2)| ≤
     4*d0^2*s^2+13*s:=by
    have h1:d τ^2*s^2<=d0^2*s^2 :=
     mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdp.le hd2 2) (sq_nonneg s)
    have h2a:2*d τ*(1+2*d τ)<=6:=by nlinarith only [hdp,hdle]
    have h2:0<=2*d τ*(1+2*d τ)*s∧2*d τ*(1+2*d τ)*s<=6*s :=
     ⟨by positivity,mul_le_mul_of_nonneg_right h2a hs0⟩
    have h3:0<=d τ*(2+4*d τ+5*d τ^2+2*d τ^3)/(2*(1+d τ)^2) ∧
      d τ*(2+4*d τ+5*d τ^2+2*d τ^3)/(2*(1+d τ)^2)<=7:=by
     refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
     have hd2':d τ^2<=1:=by nlinarith only [hdp,hdle]
     have hd3:d τ^3<=1:=by nlinarith only [hdp,hdle,hd2']
     have hnum:d τ*(2+4*d τ+5*d τ^2+2*d τ^3)<=13:=by
      have:2+4*d τ+5*d τ^2+2*d τ^3<=13:=by linarith only [hdle,hd2',hd3]
      nlinarith only [hdp,hdle,this]
     nlinarith only [hdp,hnum]
    rw [abs_le];constructor <;> linarith only [h1,h2.1,h2.2,h3.1,h3.2,hs1,sq_nonneg (d τ*s)]
   exact mul_le_mul hγ hmid (abs_nonneg _) (by positivity)
  have hrat1:(2*d0^2*s^2+6*s)/m=(2*u^2+6*u)/X:=by
   dsimp only [u,X];field_simp [hm.ne',hd0_pos.ne']
  have hrat2:(4*d0^2*s^2+13*s)/m=(4*u^2+13*u)/X:=by
   dsimp only [u,X];field_simp [hm.ne',hd0_pos.ne']
  have hpart1 : |P' τ*Q τ| ≤ (600*u^2+200*u^3)/X^2:=by
   rw [abs_mul]
   calc
    |P' τ| * |Q τ|
     ≤ (100*u/(m*X))*(2*d0^2*s^2+6*s) :=
      mul_le_mul hP' hQ_bd (abs_nonneg _) (by positivity)
    _=(100*u/X)*((2*d0^2*s^2+6*s)/m):=by ring
    _=(100*u/X)*((2*u^2+6*u)/X):=by rw [hrat1]
    _=(600*u^2+200*u^3)/X^2:=by ring
  have hpart2 : |P τ*Q' τ| ≤ (351*u^2+108*u^3)/X^2:=by
   rw [abs_mul,abs_of_pos hPp]
   calc
    P τ * |Q' τ|
     ≤ (3/m)*((9*u/X)*(4*d0^2*s^2+13*s)) :=
      mul_le_mul hPle hQ'_bd (abs_nonneg _) (by positivity)
    _=(27*u/X)*((4*d0^2*s^2+13*s)/m):=by ring
    _=(27*u/X)*((4*u^2+13*u)/X):=by rw [hrat2]
    _=(351*u^2+108*u^3)/X^2:=by ring
  have htri:=abs_add_le (P' τ*Q τ) (P τ*Q' τ)
  have hnn2:0<=u^2/X^2:=by positivity
  have hnn3:0<=u^3/X^2:=by positivity
  dsimp only [L3]
  linarith [show 1200*(u^2+u^3)/X^2=1200*(u^2/X^2)+1200*(u^3/X^2) by ring,
   show (600*u^2+200*u^3)/X^2=600*(u^2/X^2)+200*(u^3/X^2) by ring,
   show (351*u^2+108*u^3)/X^2=351*(u^2/X^2)+108*(u^3/X^2) by ring]
 have hL_tay:=taylor3_bound (f:=Lτ) (f':=L1) (f'':=L2) (f''':=L3)
  (M:=1200*(u^2+u^3)/X^2) (by positivity) hd_Lτ hd_L1 hd_L2 hL3_bd
 have hd_aτ:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt aτ (a1 τ) τ:=fun τ hτ => by
  obtain ⟨_,_,_,_,hμp,hνp,hqp,htm,_,_,hdp,hdle⟩:=hseg τ hτ
  let aalt:ℝ->ℝ:=fun x =>
   (5/2:ℝ)*Real.log (d x)+Real.log (2+d x) - Real.log 2 - Real.log (μ x) -
    (3/2:ℝ)*Real.log (1+d x) - (1/2:ℝ)*Real.log (1+d x+d x^2)
  have hev:aτ =ᶠ[nhds τ] aalt:=by
   have hμc:ContinuousAt μ τ:=(hd_μ τ).continuousAt
   have hνc:ContinuousAt ν τ:=(hd_ν τ).continuousAt
   have hdc:ContinuousAt d τ:=(hd_d τ hτ).continuousAt
   filter_upwards [hμc.eventually (lt_mem_nhds hμp),hνc.eventually (lt_mem_nhds hνp),
    hdc.eventually (lt_mem_nhds hdp)] with x hμx hνx hdx
   dsimp only [aτ,aalt,afun,DFun]
   have hty:=t_div_y_eq hμx hνx
   dsimp only [t,d] at hty ⊢
   have h1d:0 < 1+(1 - tOfQ (μ x/ν x)):=by linarith
   have h2d:0 < 2+(1 - tOfQ (μ x/ν x)):=by linarith
   have hD2:0 < 1+(1 - tOfQ (μ x/ν x))+(1 - tOfQ (μ x/ν x))^2:=by nlinarith
   rw [hty,Real.log_div (mul_pos hdx h2d).ne' (by positivity),
    Real.log_mul hdx.ne' h2d.ne',
    Real.log_mul (mul_pos (by norm_num:(0:ℝ) < 2) hμx).ne' h1d.ne',
    Real.log_mul (by norm_num:(2:ℝ)≠0) hμx.ne',
    Real.log_mul h1d.ne' hD2.ne']
   ring
  have hd_alt:HasDerivAt aalt (a1 τ) τ:=by
   have h1:HasDerivAt (fun x => (5/2:ℝ)*Real.log (d x)) ((5/2:ℝ)*((γ τ*d τ)/d τ)) τ :=
    ((hd_d τ hτ).log hdp.ne').const_mul (5/2:ℝ)
   have h2:HasDerivAt (fun x => Real.log (2+d x)) ((γ τ*d τ)/(2+d τ)) τ:=by
    have ha:HasDerivAt (fun x => 2+d x) (γ τ*d τ) τ:=by
     simpa using (hasDerivAt_const τ (2:ℝ)).fun_add (hd_d τ hτ)
    exact ha.log (by linarith)
   have h3:HasDerivAt (fun x => Real.log (μ x)) (-s/μ τ) τ:=(hd_μ τ).log hμp.ne'
   have h4:HasDerivAt (fun x => (3/2:ℝ)*Real.log (1+d x))
     ((3/2:ℝ)*((γ τ*d τ)/(1+d τ))) τ:=by
    have ha:HasDerivAt (fun x => 1+d x) (γ τ*d τ) τ:=by
     simpa using (hasDerivAt_const τ (1:ℝ)).fun_add (hd_d τ hτ)
    exact (ha.log (by linarith)).const_mul (3/2:ℝ)
   have h5:HasDerivAt (fun x => (1/2:ℝ)*Real.log (1+d x+d x^2))
     ((1/2:ℝ)*(((1+2*d τ)*(γ τ*d τ))/(1+d τ+d τ^2))) τ:=by
    have hsq:HasDerivAt (fun x => d x^2) (2*d τ*(γ τ*d τ)) τ:=by
     simpa [Function.comp_def] using (hasDerivAt_pow 2 (d τ)).comp τ (hd_d τ hτ)
    have ha:HasDerivAt (fun x => 1+d x+d x^2) ((1+2*d τ)*(γ τ*d τ)) τ :=
     (((hasDerivAt_const τ (1:ℝ)).fun_add (hd_d τ hτ)).fun_add hsq).congr_deriv (by ring)
    exact (ha.log (by nlinarith)).const_mul (1/2:ℝ)
   refine (((((h1.fun_add h2).sub_const (Real.log 2)).fun_sub h3).fun_sub h4).fun_sub h5).congr_deriv ?_
   dsimp only [a1,F,Ffun]
   have hD_pos:0 < 1+d τ+d τ^2:=by nlinarith
   field_simp [hdp.ne',hμp.ne',(show 2+d τ≠0 by linarith),
    (show 1+d τ≠0 by linarith),hD_pos.ne']
   ring
  exact hd_alt.congr_of_eventuallyEq hev
 let R':ℝ->ℝ:=fun τ => γ τ*d τ*(-2*d τ*s+(1+d τ))
 have hd_R:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt R (R' τ) τ:=fun τ hτ => by
  have h1:HasDerivAt (fun x => (1 - d x^2)*s) (-2*d τ*(γ τ*d τ)*s) τ:=by
   have hsq:HasDerivAt (fun x => d x^2) (2*d τ*(γ τ*d τ)) τ:=by
    simpa [Function.comp_def] using (hasDerivAt_pow 2 (d τ)).comp τ (hd_d τ hτ)
   exact (((hasDerivAt_const τ (1:ℝ)).fun_sub hsq).mul_const s).congr_deriv (by ring)
  have h2:HasDerivAt (fun x => d x*(2+d x)/2) ((1+d τ)*(γ τ*d τ)) τ:=by
   have ha:HasDerivAt (fun x => 2+d x) (γ τ*d τ) τ:=by
    simpa using (hasDerivAt_const τ (2:ℝ)).fun_add (hd_d τ hτ)
   exact (((hd_d τ hτ).fun_mul ha).div_const 2).congr_deriv (by ring)
  exact (h1.fun_add h2).congr_deriv (by dsimp only [R'];ring)
 let γ':ℝ->ℝ:=fun τ => -(P' τ*R τ+P τ*R' τ)
 have hd_γ:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt γ (γ' τ) τ:=fun τ hτ => by
  have h1:HasDerivAt (fun x => -(P x*R x)) (-(P' τ*R τ+P τ*R' τ)) τ :=
   ((hd_P τ hτ).fun_mul (hd_R τ hτ)).fun_neg
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x => by dsimp only [γ];ring)
 let F':ℝ->ℝ:=fun τ =>
  (γ τ*d τ)*(2/(2+d τ)^2 - (3/2:ℝ)/(1+d τ)^2 -
   (1/2:ℝ)*(1+4*d τ+d τ^2)/(1+d τ+d τ^2)^2)
 have hd_F:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt F (F' τ) τ:=fun τ hτ => by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hdp,_⟩:=hseg τ hτ
  have hD_pos:0 < 1+d τ+d τ^2:=by nlinarith
  have h1:HasDerivAt (fun x => d x/(2+d x)) (2*(γ τ*d τ)/(2+d τ)^2) τ:=by
   have ha:HasDerivAt (fun x => 2+d x) (γ τ*d τ) τ:=by
    simpa using (hasDerivAt_const τ (2:ℝ)).fun_add (hd_d τ hτ)
   exact ((hd_d τ hτ).fun_div ha (by linarith)).congr_deriv (by ring)
  have h2:HasDerivAt (fun x => (3/2:ℝ)*d x/(1+d x))
    ((3/2:ℝ)*(γ τ*d τ)/(1+d τ)^2) τ:=by
   have ha:HasDerivAt (fun x => 1+d x) (γ τ*d τ) τ:=by
    simpa using (hasDerivAt_const τ (1:ℝ)).fun_add (hd_d τ hτ)
   exact (((hd_d τ hτ).const_mul (3/2:ℝ)).fun_div ha (by linarith)).congr_deriv (by ring)
  have h3:HasDerivAt (fun x => (1/2:ℝ)*d x*(1+2*d x)/(1+d x+d x^2))
    ((1/2:ℝ)*(1+4*d τ+d τ^2)*(γ τ*d τ)/(1+d τ+d τ^2)^2) τ:=by
   have hnum:HasDerivAt (fun x => (1/2:ℝ)*d x*(1+2*d x))
     ((1/2:ℝ)*(1+4*d τ)*(γ τ*d τ)) τ:=by
    have ha:HasDerivAt (fun x => 1+2*d x) (2*(γ τ*d τ)) τ:=by
     simpa using (hasDerivAt_const τ (1:ℝ)).fun_add ((hd_d τ hτ).const_mul 2)
    exact (((hd_d τ hτ).const_mul (1/2:ℝ)).fun_mul ha).congr_deriv (by ring)
   have hden:HasDerivAt (fun x => 1+d x+d x^2) ((1+2*d τ)*(γ τ*d τ)) τ:=by
    have hsq:HasDerivAt (fun x => d x^2) (2*d τ*(γ τ*d τ)) τ:=by
     simpa [Function.comp_def] using (hasDerivAt_pow 2 (d τ)).comp τ (hd_d τ hτ)
    exact (((hasDerivAt_const τ (1:ℝ)).fun_add (hd_d τ hτ)).fun_add hsq).congr_deriv (by ring)
   refine (hnum.fun_div hden hD_pos.ne').congr_deriv ?_
   field_simp [hD_pos.ne'];ring
  exact ((((hasDerivAt_const τ (5/2:ℝ)).fun_add h1).fun_sub h2).fun_sub h3).congr_deriv
   (by dsimp only [F'];ring)
 let a2:ℝ->ℝ:=fun τ => γ' τ*F τ+γ τ*F' τ+s^2/μ τ^2
 have hd_a1:∀ τ ∈ Set.Icc (0:ℝ) 1,HasDerivAt a1 (a2 τ) τ:=fun τ hτ => by
  obtain ⟨_,_,_,_,hμp,_,_,_,_,_,_,_⟩:=hseg τ hτ
  have hsm:HasDerivAt (fun x => s/μ x) (s^2/μ τ^2) τ:=by
   have:=(hasDerivAt_const τ s).fun_div (hd_μ τ) hμp.ne'
   exact this.congr_deriv (by ring)
  exact ((hd_γ τ hτ).fun_mul (hd_F τ hτ)).fun_add hsm
 have ha2_bd:∀ τ ∈ Set.Icc (0:ℝ) 1,|a2 τ| ≤ 5000*u^2/X^2:=fun τ hτ => by
  obtain ⟨hμ1,_,_,_,hμp,_,_,_,_,_,hdp,hdle⟩:=hseg τ hτ
  obtain ⟨hPp,hPle⟩:=hP_bd τ hτ
  have hP':=hP'_bd τ hτ
  have hγ:=hγ_bd τ hτ
  have hRnn:0<=R τ:=by
   dsimp only [R,Rfun]
   have h1:0<=1 - d τ^2:=by nlinarith only [hdp,hdle]
   have h2:0<=(1 - d τ^2)*s:=mul_nonneg h1 hs0
   nlinarith only [h2,hdp]
  have hRle:R τ<=3*s:=by
   dsimp only [R,Rfun]
   have h1:(1 - d τ^2)*s<=s:=by nlinarith only [sq_nonneg (d τ),hs1]
   have h2:d τ*(2+d τ)/2<=3/2:=by nlinarith only [hdp,hdle]
   linarith
  have hR'_bd : |R' τ| ≤ 36*(u/X)*s:=by
   dsimp only [R'];rw [abs_mul,abs_mul,abs_of_pos hdp]
   have h2ds:0<=2*d τ*s∧2*d τ*s<=2*s :=
    ⟨by positivity,mul_le_mul_of_nonneg_right (by linarith only [hdle]) hs0⟩
   have hmid : |-2*d τ*s+(1+d τ)| ≤ 4*s:=by
    rw [abs_le];constructor <;> linarith only [h2ds.1,h2ds.2,hdp,hdle,hs1]
   calc
    |γ τ| * d τ * |-2*d τ*s+(1+d τ)|
     ≤ (9*u/X)*1*(4*s) :=
      mul_le_mul (mul_le_mul hγ hdle hdp.le (by positivity)) hmid (abs_nonneg _) (by positivity)
    _=36*(u/X)*s:=by ring
  have hγ'_bd : |γ' τ| ≤ 408*u^2/X^2:=by
   dsimp only [γ'];rw [abs_neg]
   have ht1 : |P' τ*R τ| ≤ 300*u^2/X^2:=by
    rw [abs_mul,abs_of_nonneg hRnn]
    calc
     |P' τ| * R τ<=(100*u/(m*X))*(3*s):=mul_le_mul hP' hRle hRnn (by positivity)
     _=300*(u/X)*(s/m):=by ring
     _=300*(u/X)*(u/X):=by rw [huX]
     _=300*u^2/X^2:=by ring
   have ht2 : |P τ*R' τ| ≤ 108*u^2/X^2:=by
    rw [abs_mul,abs_of_pos hPp]
    calc
     P τ * |R' τ| ≤ (3/m)*(36*(u/X)*s):=mul_le_mul hPle hR'_bd (abs_nonneg _) (by positivity)
     _=108*(u/X)*(s/m):=by ring
     _=108*(u/X)*(u/X):=by rw [huX]
     _=108*u^2/X^2:=by ring
   have:=abs_add_le (P' τ*R τ) (P τ*R' τ)
   linarith [show 300*u^2/X^2+108*u^2/X^2=408*u^2/X^2 by ring]
  have hF_bd : |F τ| ≤ 6:=Ffun_bound hdp.le hdle
  have hF'_bd : |F' τ| ≤ 45*u/X:=by
   dsimp only [F'];rw [abs_mul,abs_mul,abs_of_pos hdp]
   have hmid : |2/(2+d τ)^2 - (3/2:ℝ)/(1+d τ)^2 -
     (1/2:ℝ)*(1+4*d τ+d τ^2)/(1+d τ+d τ^2)^2| ≤ 5:=by
    have ha:0<=2/(2+d τ)^2∧2/(2+d τ)^2<=1/2 :=
     ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith only [hdp])⟩
    have hb:0<=(3/2:ℝ)/(1+d τ)^2∧(3/2:ℝ)/(1+d τ)^2<=3/2 :=
     ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith only [hdp])⟩
    have hc:0<=(1/2:ℝ)*(1+4*d τ+d τ^2)/(1+d τ+d τ^2)^2 ∧
      (1/2:ℝ)*(1+4*d τ+d τ^2)/(1+d τ+d τ^2)^2<=3 :=
     ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by
      have hD1:1<=1+d τ+d τ^2:=by nlinarith only [hdp]
      have hD2:1<=(1+d τ+d τ^2)^2:=by nlinarith only [hD1]
      nlinarith only [hdp,hdle,hD2])⟩
    rw [abs_le];constructor <;> linarith
   calc
    |γ τ| * d τ * |2/(2+d τ)^2 - (3/2:ℝ)/(1+d τ)^2 -
      (1/2:ℝ)*(1+4*d τ+d τ^2)/(1+d τ+d τ^2)^2|
     ≤ (9*u/X)*1*5 :=
      mul_le_mul (mul_le_mul hγ hdle hdp.le (by positivity)) hmid (abs_nonneg _) (by positivity)
    _=45*u/X:=by ring
  have hp1 : |γ' τ*F τ| ≤ 2448*u^2/X^2:=by
   rw [abs_mul]
   calc
    |γ' τ| * |F τ| ≤ (408*u^2/X^2)*6:=mul_le_mul hγ'_bd hF_bd (abs_nonneg _) (by positivity)
    _=2448*u^2/X^2:=by ring
  have hp2 : |γ τ*F' τ| ≤ 405*u^2/X^2:=by
   rw [abs_mul]
   calc
    |γ τ| * |F' τ| ≤ (9*u/X)*(45*u/X):=mul_le_mul hγ hF'_bd (abs_nonneg _) (by positivity)
    _=405*u^2/X^2:=by ring
  have hp3 : |s^2/μ τ^2| ≤ 4*u^2/X^2:=by
   rw [abs_of_pos (by positivity)]
   have hμ2:m^2/4<=μ τ^2:=by
    have:=pow_le_pow_left₀ (by linarith:0<=m/2) hμ1 2
    linarith [show (m/2)^2=m^2/4 by ring]
   calc
    s^2/μ τ^2<=s^2/(m^2/4):=div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) hμ2
    _=4*(s/m)^2:=by ring
    _=4*(u/X)^2:=by rw [huX]
    _=4*u^2/X^2:=by ring
  have htri1:=abs_add_le (γ' τ*F τ+γ τ*F' τ) (s^2/μ τ^2)
  have htri2:=abs_add_le (γ' τ*F τ) (γ τ*F' τ)
  have hnn:0<=u^2/X^2:=by positivity
  dsimp only [a2]
  linarith [show (2448*u^2/X^2)+(405*u^2/X^2)+(4*u^2/X^2) =
   2857*(u^2/X^2) by ring,
   show 5000*u^2/X^2=5000*(u^2/X^2) by ring]
 have ha_tay:=taylor2_bound (f:=aτ) (f':=a1) (f'':=a2)
  (M:=5000*u^2/X^2) (by positivity) hd_aτ hd_a1 ha2_bd
 have hmatch:epsFun m y s=(Lτ 1 - Lτ 0 - L1 0 - L2 0/2)+(aτ 1 - aτ 0 - a1 0):=by
  have hμ0:μ 0=m:=by simp [μ]
  have hν0:ν 0=y:=by simp [ν]
  have hμ1:μ 1=m - s:=by simp [μ]
  have hν1:ν 1=y+1:=by simp [ν]
  have hL10:L1 0=s*Real.log (hstar m y)+Real.log (y/tOfQ (m/y)):=by
   dsimp only [L1,t,d,q];rw [hμ0,hν0]
   unfold hstar zFun
   have h1d:1+(1 - tOfQ (m/y))=2 - tOfQ (m/y):=by ring
   have h2t:0 < 2 - tOfQ (m/y):=by linarith [ht0.2]
   rw [h1d,Real.log_div (div_pos (mul_pos ht0.1 h2t) (by norm_num)).ne' hy_pos.ne',
    Real.log_div (mul_pos ht0.1 h2t).ne' (by norm_num),
    Real.log_mul ht0.1.ne' h2t.ne',Real.log_div hy_pos.ne' ht0.1.ne']
   ring
  have hB0:a1 0+L2 0/2=Bfun m y s:=by
   dsimp only [a1,L2,γ,P,R,F,Q,d,t,q];rw [hμ0,hν0]
   unfold Bfun;ring
  unfold epsFun;dsimp only [Lτ,aτ];rw [hμ0,hν0,hμ1,hν1,hL10,← hB0];ring
 rw [hmatch]
 have htri:=abs_add_le (Lτ 1 - Lτ 0 - L1 0 - L2 0/2) (aτ 1 - aτ 0 - a1 0)
 have hnn2:0<=u^2/X^2:=by positivity
 have hnn3:0<=u^3/X^2:=by positivity
 linarith [show 1200*(u^2+u^3)/X^2/6+5000*u^2/X^2/2 =
  2700*(u^2/X^2)+200*(u^3/X^2) by ring,
  show 3000*(u^2+u^3)/X^2=3000*(u^2/X^2)+3000*(u^3/X^2) by ring]
lemma E_p_cancel_alg {m y:ℝ} (hm:0 < m) (hy:0 < y) :
  let d:=deltaOfQ (m/y)
  let P:=Pfun m d
  let c0 := -P*(d*(2+d)/2)*Ffun d+(1/2:ℝ)*(P*(d*(2+2*d+d^2)/(2*(1+d))))
  let c1 := -P*(1 - d^2)*Ffun d+1/m+(1/2:ℝ)*(P*(-2*d*(1+d)))
  let c2:=(1/2:ℝ)*(P*(2*d^2))
  c0+c1*((1+d)/(2*d))+c2*((1+d)*(1+d^2)/(4*d^3)) +
   (1 - d)/(2*d^2*y)=0:=by
 intro d P c0 c1 c2
 have hq:0 < m/y:=div_pos hm hy
 have hd0:0 < d:=deltaOfQ_pos hq
 have hd1:d < 1:=deltaOfQ_lt_one hq.le
 have h1d:0 < 1+d:=by linarith
 have h2d:0 < 2+d:=by linarith
 have hD:0 < 1+d+d^2:=by nlinarith
 have hm_eq:m=y*(d*(2+d))/(2*(1 - d^2)):=by
  have h:=q_eq_delta_formula hq
  change m/y=d*(2+d)/(2*(1 - d^2)) at h
  have h1d2:0 < 1 - d^2:=by nlinarith
  field_simp [hy.ne',h1d2.ne'] at h ⊢;linarith
 have h1d2:0 < 1 - d^2:=by nlinarith
 dsimp only [c0,c1,c2,P,Pfun,Ffun]
 rw [hm_eq]
 field_simp [hy.ne',hd0.ne',h1d.ne',h2d.ne',hD.ne',h1d2.ne']
 ring
lemma Bfun_poly_decomp (m y s:ℝ) :
  let d:=deltaOfQ (m/y)
  let P:=Pfun m d
  let c0 := -P*(d*(2+d)/2)*Ffun d+(1/2:ℝ)*(P*(d*(2+2*d+d^2)/(2*(1+d))))
  let c1 := -P*(1 - d^2)*Ffun d+1/m+(1/2:ℝ)*(P*(-2*d*(1+d)))
  let c2:=(1/2:ℝ)*(P*(2*d^2))
  Bfun m y s=c0+c1*s+c2*s^2:=by
 unfold Bfun Rfun Qfun deltaOfQ
 ring
lemma Wfun_pos {m y:ℝ} (hy:0 < y):0 < Wfun m y:=by
 unfold Wfun;positivity
lemma W_ratio {m y s:ℝ} (hm:0 < m) (hy:0 < y) (_hs:s < m) :
  Wfun (m - s) (y+1)/Wfun m y =
   (hstar m y^s/tOfQ (m/y))*Real.exp (Bfun m y s+epsFun m y s):=by
 set t:=tOfQ (m/y)
 have hq:0 < m/y:=div_pos hm hy
 have ht:=tOfQ_mem hq
 have hh_pos:0 < hstar m y:=by
  unfold hstar zFun;exact div_pos (div_pos (mul_pos ht.1 (by linarith [ht.2])) (by norm_num)) hy
 have hg1:Real.Gamma (y+1)=y*Real.Gamma y:=Real.Gamma_add_one hy.ne'
 have hg_ne:Real.Gamma y≠0:=(Real.Gamma_pos_of_pos hy).ne'
 unfold Wfun
 rw [hg1]
 have hdiv:(4*Real.sqrt 2*Real.exp (Lfun (m - s) (y+1)+afun (m - s) (y+1))/(y*Real.Gamma y)) /
   (4*Real.sqrt 2*Real.exp (Lfun m y+afun m y)/Real.Gamma y) =
   y⁻¹*Real.exp ((Lfun (m - s) (y+1) - Lfun m y)+(afun (m - s) (y+1) - afun m y)):=by
  rw [show (Lfun (m - s) (y+1) - Lfun m y)+(afun (m - s) (y+1) - afun m y) =
   (Lfun (m - s) (y+1)+afun (m - s) (y+1)) - (Lfun m y+afun m y) by ring,Real.exp_sub]
  field_simp
 rw [hdiv]
 have hpow:hstar m y^s/t=y⁻¹*Real.exp (s*Real.log (hstar m y)+Real.log (y/t)):=by
  rw [Real.exp_add,Real.exp_log (div_pos hy ht.1),
   show s*Real.log (hstar m y)=Real.log (hstar m y)*s by ring,← Real.rpow_def_of_pos hh_pos]
  dsimp only [t];field_simp [hy.ne',ht.1.ne']
 rw [hpow,mul_assoc,← Real.exp_add]
 congr 2;unfold epsFun;dsimp only [t];ring
lemma W_ratio_s1_tendsto (y:ℝ) (hy:1<=y) :
  Tendsto (fun m:ℕ => 2*y*Wfun ((m:ℝ) - 1) (y+1)/Wfun (m:ℝ) y) atTop (nhds 1):=by
 have hy_pos:0 < y:=by linarith
 have hq_top:Tendsto (fun m:ℕ => (m:ℝ)/y) atTop atTop :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const (inv_pos.mpr hy_pos)).congr (fun m => by rw [div_eq_mul_inv])
 have ht_zero:Tendsto (fun m:ℕ => tOfQ ((m:ℝ)/y)) atTop (nhds 0) :=
  tendsto_tOfQ_atTop.comp hq_top
 have hd_one:Tendsto (fun m:ℕ => deltaOfQ ((m:ℝ)/y)) atTop (nhds 1):=by
  simpa [deltaOfQ] using tendsto_const_nhds.sub ht_zero
 have hX_top:Tendsto (fun m:ℕ => (m:ℝ)*deltaOfQ ((m:ℝ)/y)^2) atTop atTop :=
  Filter.Tendsto.atTop_mul_pos (by norm_num:(0:ℝ) < 1) tendsto_natCast_atTop_atTop (by simpa using hd_one.pow 2)
 have hB_zero:Tendsto (fun m:ℕ => Bfun (m:ℝ) y 1) atTop (nhds 0):=by
  refine squeeze_zero_norm' ?_ (by
   simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp hX_top).const_mul (66:ℝ))
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
  have hB:=Bfun_bound hm_pos hy_pos (le_rfl:(1:ℝ)<=1)
  have hd0:0 < deltaOfQ ((m:ℝ)/y):=deltaOfQ_pos (div_pos hm_pos hy_pos)
  have hd1:deltaOfQ ((m:ℝ)/y)<=1:=(deltaOfQ_lt_one (div_pos hm_pos hy_pos).le).le
  rw [Real.norm_eq_abs]
  refine hB.trans ?_
  have hX_pos:0 < (m:ℝ)*deltaOfQ ((m:ℝ)/y)^2:=mul_pos hm_pos (sq_pos_of_pos hd0)
  dsimp only [Function.comp_def]
  rw [show 66*((m:ℝ)*deltaOfQ ((m:ℝ)/y)^2)⁻¹=66/((m:ℝ)*deltaOfQ ((m:ℝ)/y)^2) by ring]
  apply div_le_div_of_nonneg_right _ hX_pos.le
  have h1:1*deltaOfQ ((m:ℝ)/y)^2<=1:=by nlinarith
  have h2:(1*deltaOfQ ((m:ℝ)/y)^2)^2<=1:=by nlinarith
  linarith
 have heps_zero:Tendsto (fun m:ℕ => epsFun (m:ℝ) y 1) atTop (nhds 0):=by
  refine squeeze_zero_norm' ?_ (by
   simpa only [zero_pow (by norm_num:2≠0),mul_zero] using
    ((tendsto_inv_atTop_zero.comp hX_top).pow 2).const_mul (6000:ℝ))
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
  have hm2:(1:ℝ)<=(m:ℝ)/2:=by
   have:(2:ℝ)<=(m:ℝ):=by exact_mod_cast hm
   linarith
  have he:=epsFun_bound hm_pos hy le_rfl hm2
  have hd0:0 < deltaOfQ ((m:ℝ)/y):=deltaOfQ_pos (div_pos hm_pos hy_pos)
  have hd1:deltaOfQ ((m:ℝ)/y)<=1:=(deltaOfQ_lt_one (div_pos hm_pos hy_pos).le).le
  rw [Real.norm_eq_abs]
  refine he.trans ?_
  dsimp only [Function.comp_def]
  rw [inv_pow,show 6000*(((m:ℝ)*deltaOfQ ((m:ℝ)/y)^2)^2)⁻¹ =
   6000/((m:ℝ)*deltaOfQ ((m:ℝ)/y)^2)^2 by ring]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hd2:deltaOfQ ((m:ℝ)/y)^2<=1:=by nlinarith only [hd0,hd1]
  have h1:(1*deltaOfQ ((m:ℝ)/y)^2)^2<=1:=by nlinarith only [hd2,sq_nonneg (deltaOfQ ((m:ℝ)/y))]
  have h2:(1*deltaOfQ ((m:ℝ)/y)^2)^3<=1:=by nlinarith only [hd2,h1,sq_nonneg (deltaOfQ ((m:ℝ)/y))]
  linarith
 have hmain:Tendsto (fun m:ℕ => ((2 - tOfQ ((m:ℝ)/y))/2)*Real.exp (Bfun (m:ℝ) y 1+epsFun (m:ℝ) y 1))
   atTop (nhds 1):=by
  have h1:Tendsto (fun m:ℕ => (2 - tOfQ ((m:ℝ)/y))/2) atTop (nhds 1):=by
   simpa using ((tendsto_const_nhds (x:=(2:ℝ))).sub ht_zero).div_const 2
  have h2:Tendsto (fun m:ℕ => Real.exp (Bfun (m:ℝ) y 1+epsFun (m:ℝ) y 1)) atTop (nhds 1):=by
   simpa [Function.comp_def,Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp (by simpa using hB_zero.add heps_zero)
  simpa using h1.mul h2
 refine hmain.congr' ?_
 filter_upwards [eventually_ge_atTop 2] with m hm
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
 have hm_gt:(1:ℝ) < (m:ℝ):=by exact_mod_cast (by omega:1 < m)
 rw [mul_div_assoc,W_ratio hm_pos hy_pos hm_gt]
 set t:=tOfQ ((m:ℝ)/y)
 have ht_pos:0 < t:=tOfQ_pos (div_pos hm_pos hy_pos)
 rw [Real.rpow_one]
 have h1:2*y*(hstar (m:ℝ) y/t)=(2 - t)/2:=by
  unfold hstar zFun
  change 2*y*(t*(2 - t)/4/y/t)=(2 - t)/2
  field_simp [hy_pos.ne',ht_pos.ne'];ring
 rw [← mul_assoc,h1]
theorem W_one_tendsto :
  Tendsto (fun m:ℕ => Wfun (m:ℝ) 1/((m.factorial:ℝ)*(8/3:ℝ)^m/Real.sqrt (m:ℝ)))
   atTop (nhds (4/Real.sqrt (6*Real.pi))):=by
 have ht_zero:Tendsto (fun m:ℕ => tOfQ (m:ℝ)) atTop (nhds 0) :=
  tendsto_tOfQ_atTop.comp tendsto_natCast_atTop_atTop
 have hd_one:Tendsto (fun m:ℕ => 1 - tOfQ (m:ℝ)) atTop (nhds 1):=by
  simpa using tendsto_const_nhds.sub ht_zero
 have hD_six:Tendsto (fun m:ℕ => DFun (1 - tOfQ (m:ℝ))) atTop (nhds 6):=by
  have hc:Continuous DFun:=by unfold DFun;fun_prop
  have h1:DFun 1=6:=by unfold DFun;norm_num
  rw [← h1];exact (hc.tendsto 1).comp hd_one
 have hmt:Tendsto (fun m:ℕ => (m:ℝ)*tOfQ (m:ℝ)) atTop (nhds (3/4:ℝ)):=by
  have h1:Tendsto (fun m:ℕ => (1 - tOfQ (m:ℝ))*(3 - tOfQ (m:ℝ))/(2*(2 - tOfQ (m:ℝ))))
    atTop (nhds (3/4:ℝ)):=by
   have hc:ContinuousAt (fun x:ℝ => (1 - x)*(3 - x)/(2*(2 - x))) 0:=by
    fun_prop (disch:=norm_num)
   have h0:(1 - (0:ℝ))*(3 - 0)/(2*(2 - 0))=3/4:=by norm_num
   rw [← h0];exact hc.tendsto.comp ht_zero
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr hm
  have ht:=tOfQ_mem hm_pos
  have hq:=qFun_tOfQ hm_pos
  unfold qFun at hq
  field_simp [ht.1.ne',(show 2 - tOfQ (m:ℝ)≠0 by linarith [ht.2])] at hq ⊢
  linarith
 have hlog_lim:Tendsto (fun m:ℕ => (m:ℝ)*Real.log (3/((1 - tOfQ (m:ℝ))*(3 - tOfQ (m:ℝ)))))
   atTop (nhds 1):=by
  have hf:HasDerivAt (fun x:ℝ => Real.log 3 - Real.log ((1 - x)*(3 - x))) (4/3:ℝ) 0:=by
   have hp:HasDerivAt (fun x:ℝ => (1 - x)*(3 - x)) (-4) 0:=by
    have h1:HasDerivAt (fun x:ℝ => 1 - x) (-1) (0:ℝ):=by
     simpa using (hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub (hasDerivAt_id (0:ℝ))
    have h2:HasDerivAt (fun x:ℝ => 3 - x) (-1) (0:ℝ):=by
     simpa using (hasDerivAt_const (0:ℝ) (3:ℝ)).fun_sub (hasDerivAt_id (0:ℝ))
    exact (h1.fun_mul h2).congr_deriv (by norm_num)
   have hlog:=hp.log (by norm_num:(1 - (0:ℝ))*(3 - 0)≠0)
   exact ((hasDerivAt_const (0:ℝ) (Real.log 3)).fun_sub hlog).congr_deriv (by norm_num)
  have hslope:Tendsto (fun x:ℝ => (Real.log 3 - Real.log ((1 - x)*(3 - x)))/x)
    (nhdsWithin 0 {0}ᶜ) (nhds (4/3:ℝ)):=by
   simpa [smul_eq_mul,div_eq_inv_mul,sub_zero,mul_one,sub_self] using hf.tendsto_slope_zero
  have ht_nhds:Tendsto (fun m:ℕ => tOfQ (m:ℝ)) atTop (nhdsWithin 0 {0}ᶜ):=by
   rw [tendsto_nhdsWithin_iff]
   refine ⟨ht_zero,?_⟩
   filter_upwards [eventually_gt_atTop 0] with m hm
   exact (tOfQ_pos (Nat.cast_pos.mpr hm)).ne'
  have hprod:=hmt.mul (hslope.comp ht_nhds)
  rw [show (3/4:ℝ)*(4/3:ℝ)=1 by norm_num] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have ht:=tOfQ_mem (Nat.cast_pos.mpr hm)
  dsimp only [Function.comp_def]
  rw [Real.log_div (by norm_num:(3:ℝ)≠0) (mul_pos (by linarith [ht.2]) (by linarith [ht.2])).ne']
  field_simp [ht.1.ne']
 have hmain:Tendsto (fun m:ℕ =>
   (4*Real.exp (-1)*((1 - tOfQ (m:ℝ))^(3/2:ℝ)/Real.sqrt (DFun (1 - tOfQ (m:ℝ))))) /
    stirlingSeq m *
    Real.exp ((m:ℝ)*Real.log (3/((1 - tOfQ (m:ℝ))*(3 - tOfQ (m:ℝ))))))
   atTop (nhds (4/Real.sqrt (6*Real.pi))):=by
  have h1:Tendsto (fun m:ℕ => (1 - tOfQ (m:ℝ))^(3/2:ℝ)) atTop (nhds 1):=by
   simpa only [Function.comp_def,Real.one_rpow] using
    (Real.continuousAt_rpow_const (1:ℝ) (3/2:ℝ) (Or.inl one_ne_zero)).tendsto.comp hd_one
  have h2:Tendsto (fun m:ℕ => Real.sqrt (DFun (1 - tOfQ (m:ℝ)))) atTop (nhds (Real.sqrt 6)) :=
   (Real.continuous_sqrt.tendsto 6).comp hD_six
  have hpref:Tendsto (fun m:ℕ =>
    4*Real.exp (-1)*((1 - tOfQ (m:ℝ))^(3/2:ℝ)/Real.sqrt (DFun (1 - tOfQ (m:ℝ)))) /
     stirlingSeq m)
    atTop (nhds (4*Real.exp (-1)*(1/Real.sqrt 6)/Real.sqrt Real.pi)) :=
   ((h1.div h2 (Real.sqrt_pos.mpr (by norm_num)).ne').const_mul _).div
    tendsto_stirlingSeq_sqrt_pi (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp:=(Real.continuous_exp.tendsto 1).comp hlog_lim
  have hmul:=hpref.mul hexp
  have hval:4*Real.exp (-1)*(1/Real.sqrt 6)/Real.sqrt Real.pi*Real.exp 1 =
    4/Real.sqrt (6*Real.pi):=by
   have he:Real.exp (-1)*Real.exp 1=1:=by rw [← Real.exp_add];simp
   rw [Real.sqrt_mul (by norm_num:(0:ℝ)<=6)]
   calc
    4*Real.exp (-1)*(1/Real.sqrt 6)/Real.sqrt Real.pi*Real.exp 1
     = 4*(Real.exp (-1)*Real.exp 1)/(Real.sqrt 6*Real.sqrt Real.pi):=by ring
    _=4/(Real.sqrt 6*Real.sqrt Real.pi):=by rw [he,mul_one]
  rwa [hval] at hmul
 refine hmain.congr' ?_
 filter_upwards [eventually_gt_atTop 0] with m hm
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr hm
 set t:=tOfQ (m:ℝ)
 have ht:=tOfQ_mem hm_pos
 have hd_pos:0 < 1 - t:=by linarith [ht.2]
 have h2t_pos:0 < 2 - t:=by linarith [ht.2]
 have h3t_pos:0 < 3 - t:=by linarith [ht.2]
 have hD_pos:0 < DFun (1 - t):=by unfold DFun;nlinarith [ht.1,ht.2]
 have hW1:Wfun (m:ℝ) 1 =
   4*Real.sqrt 2*Real.exp (-1)*((1 - t)^(3/2:ℝ)/Real.sqrt (DFun (1 - t))) *
    (4/(t*(2 - t)))^m*Real.exp (-(m:ℝ)):=by
  unfold Wfun Lfun phi afun hstar zFun
  rw [if_neg hm_pos.ne']
  simp only [div_one,Real.Gamma_one,Real.log_one,mul_zero,add_zero]
  change 4*Real.sqrt 2*Real.exp ((-(m:ℝ)*Real.log (t*(2 - t)/4) - (m:ℝ) - 1*Real.log t - 1) +
    (Real.log t+(3/2:ℝ)*Real.log (1 - t) - (1/2:ℝ)*Real.log (DFun (1 - t))))=_
  have hrearr:(-(m:ℝ)*Real.log (t*(2 - t)/4) - (m:ℝ) - 1*Real.log t - 1) +
    (Real.log t+(3/2:ℝ)*Real.log (1 - t) - (1/2:ℝ)*Real.log (DFun (1 - t))) =
    (-1)+(Real.log (1 - t)*(3/2:ℝ) - Real.log (DFun (1 - t))*(1/2:ℝ)) +
    (m:ℝ)*Real.log (4/(t*(2 - t))) + -(m:ℝ):=by
   rw [Real.log_div (mul_pos ht.1 h2t_pos).ne' (by norm_num:(4:ℝ)≠0),
    Real.log_div (by norm_num:(4:ℝ)≠0) (mul_pos ht.1 h2t_pos).ne'];ring
  rw [hrearr,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_sub,
   ← Real.rpow_def_of_pos hd_pos,← Real.rpow_def_of_pos hD_pos,← Real.sqrt_eq_rpow,
   Real.exp_nat_mul,Real.exp_log (div_pos (by norm_num) (mul_pos ht.1 h2t_pos))]
  ring
 have hst:(m.factorial:ℝ)=stirlingSeq m*Real.sqrt (2*(m:ℝ))*((m:ℝ)/Real.exp 1)^m:=by
  unfold stirlingSeq
  have hne:Real.sqrt (2*(m:ℝ))*((m:ℝ)/Real.exp 1)^m≠0:=by positivity
  field_simp
 have ht_ne:t≠0:=ht.1.ne'
 have hq_id:2*(m:ℝ)*t*(2 - t)=(1 - t)*(3 - t):=by
  have h:=qFun_tOfQ hm_pos;unfold qFun at h
  change (1 - t)*(3 - t)/(2*t*(2 - t))=(m:ℝ) at h
  field_simp [ht_ne,h2t_pos.ne'] at h;linarith
 have hrat_base:(4/(t*(2 - t)))/((8/3:ℝ)*(m:ℝ))=3/((1 - t)*(3 - t)):=by
  rw [← hq_id];field_simp [hm_pos.ne',ht_ne,h2t_pos.ne'];ring
 have hexp_m:Real.exp (-(m:ℝ))=((Real.exp 1)^m)⁻¹:=by
  rw [Real.exp_neg,← Real.exp_nat_mul,mul_one]
 rw [hW1,hst,hexp_m,Real.exp_nat_mul,
  Real.exp_log (div_pos (by norm_num) (mul_pos hd_pos h3t_pos)),← hrat_base,
  div_pow,mul_pow,div_pow,div_pow,div_pow (m:ℝ) (Real.exp 1) m,
  Real.sqrt_mul (by norm_num:(0:ℝ)<=2)]
 have hstm:stirlingSeq m≠0:=(stirlingSeq'_pos (m - 1) |>.trans_eq (by congr 1;omega)).ne'
 have hsq2:Real.sqrt 2≠0:=(Real.sqrt_pos.mpr (by norm_num)).ne'
 have hsqm:Real.sqrt (m:ℝ)≠0:=(Real.sqrt_pos.mpr hm_pos).ne'
 have hsqD:Real.sqrt (DFun (1 - t))≠0:=(Real.sqrt_pos.mpr hD_pos).ne'
 have he_m:(Real.exp 1)^m≠0:=pow_ne_zero _ (Real.exp_pos 1).ne'
 have h83:(8/3:ℝ)^m≠0:=by positivity
 have hmm:(m:ℝ)^m≠0:=pow_ne_zero _ hm_pos.ne'
 field_simp
lemma Wfun_eq_phi_stirling {m y:ℕ} (hm:1<=m) (hy:1<=y) :
  let d:=deltaOfQ ((m:ℝ)/(y:ℝ))
  let t:=tOfQ ((m:ℝ)/(y:ℝ))
  Wfun (m:ℝ) (y:ℝ) =
   (4/stirlingSeq y)*Real.sqrt (t*(2+d)/(2*(1+d)*DFun d)) *
    Real.exp (phi (m:ℝ) (y:ℝ))*(Xfun (m:ℝ) (y:ℝ)/(m:ℝ)^(3/2:ℝ)):=by
 intro d t
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr hm
 have hy_pos:(0:ℝ) < (y:ℝ):=Nat.cast_pos.mpr hy
 have hq_pos:0 < (m:ℝ)/(y:ℝ):=div_pos hm_pos hy_pos
 have ht:=tOfQ_mem hq_pos
 have hd0:0 < d:=deltaOfQ_pos hq_pos
 have hd1:d < 1:=deltaOfQ_lt_one hq_pos.le
 have h1d:0 < 1+d:=by linarith
 have h2d:0 < 2+d:=by linarith
 have hD_pos:0 < DFun d:=by unfold DFun;nlinarith
 have hGy:Real.Gamma (y:ℝ)=(y.factorial:ℝ)/(y:ℝ):=by
  obtain ⟨k,rfl⟩:∃ k,y=k+1:=⟨y - 1,by omega⟩
  rw [show ((k+1:ℕ):ℝ)=(k:ℝ)+1 by push_cast;ring,Real.Gamma_nat_eq_factorial,
   Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp [show ((k:ℝ)+1)≠0 by positivity]
 have hsty:(y.factorial:ℝ)=stirlingSeq y*Real.sqrt (2*(y:ℝ))*((y:ℝ)/Real.exp 1)^y:=by
  unfold stirlingSeq
  have hne:Real.sqrt (2*(y:ℝ))*((y:ℝ)/Real.exp 1)^y≠0:=by positivity
  field_simp
 have ht_pos:0 < t:=ht.1
 have hty:t/(y:ℝ)=d*(2+d)/(2*(m:ℝ)*(1+d)):=t_div_y_eq hm_pos hy_pos
 have hinv_y:(1:ℝ)/(y:ℝ)=d*(2+d)/(2*(m:ℝ)*t*(1+d)):=by
  field_simp [ht_pos.ne',hy_pos.ne',hm_pos.ne',h1d.ne'] at hty ⊢;linarith
 unfold Wfun Lfun afun
 rw [hGy,hsty,div_pow]
 have hexp_split:Real.exp ((phi (m:ℝ) (y:ℝ)+(y:ℝ)*Real.log (y:ℝ) - (y:ℝ)) +
   (Real.log (t/(y:ℝ))+(3/2:ℝ)*Real.log d - (1/2:ℝ)*Real.log (DFun d))) =
   Real.exp (phi (m:ℝ) (y:ℝ))*((y:ℝ)^y/(Real.exp 1)^y) *
    (t/(y:ℝ))*d^(3/2:ℝ)/Real.sqrt (DFun d):=by
  have h1:(phi (m:ℝ) (y:ℝ)+(y:ℝ)*Real.log (y:ℝ) - (y:ℝ)) +
    (Real.log (t/(y:ℝ))+(3/2:ℝ)*Real.log d - (1/2:ℝ)*Real.log (DFun d)) =
    phi (m:ℝ) (y:ℝ)+((y:ℝ)*Real.log (y:ℝ) - (y:ℝ))+Real.log (t/(y:ℝ)) +
    Real.log d*(3/2:ℝ) - Real.log (DFun d)*(1/2:ℝ):=by ring
  rw [h1,Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_sub,
   Real.exp_nat_mul,Real.exp_log hy_pos,show Real.exp (y:ℝ)=(Real.exp 1)^y by
    rw [← Real.exp_nat_mul,mul_one],
   Real.exp_log (div_pos ht_pos hy_pos),← Real.rpow_def_of_pos hd0,
   ← Real.rpow_def_of_pos hD_pos,← Real.sqrt_eq_rpow]
 change 4*Real.sqrt 2*Real.exp ((phi (m:ℝ) (y:ℝ)+(y:ℝ)*Real.log (y:ℝ) - (y:ℝ)) +
   (Real.log (t/(y:ℝ))+(3/2:ℝ)*Real.log d - (1/2:ℝ)*Real.log (DFun d)))/_=_
 rw [hexp_split]
 have hd32:d^(3/2:ℝ)=d*Real.sqrt d:=by
  rw [Real.sqrt_eq_rpow,← Real.rpow_one_add' hd0.le (by norm_num)];norm_num
 have hm32:(m:ℝ)^(3/2:ℝ)=(m:ℝ)*Real.sqrt (m:ℝ):=by
  rw [Real.sqrt_eq_rpow,← Real.rpow_one_add' hm_pos.le (by norm_num)];norm_num
 have hsq_id:Real.sqrt (t*(2+d)/(2*(1+d)*DFun d))*(d^2/Real.sqrt (m:ℝ)) =
   t*d^(3/2:ℝ)/(Real.sqrt (y:ℝ)*Real.sqrt (DFun d)):=by
  have hsqy:(Real.sqrt (y:ℝ))⁻¹=Real.sqrt (d*(2+d)/(2*(m:ℝ)*t*(1+d))):=by
   rw [← Real.sqrt_inv,← one_div,hinv_y]
  rw [hd32,div_eq_mul_inv (t*(d*Real.sqrt d)),mul_inv,← mul_assoc,mul_right_comm _ _ (Real.sqrt (y:ℝ))⁻¹,
   hsqy,Real.sqrt_div (mul_nonneg ht_pos.le h2d.le),Real.sqrt_mul (by positivity:0<=2*(1+d)),
   Real.sqrt_div (mul_nonneg hd0.le h2d.le),Real.sqrt_mul (by positivity:0<=2*(m:ℝ)*t),
   Real.sqrt_mul (by positivity:0<=2*(m:ℝ)),Real.sqrt_mul (by norm_num:(0:ℝ)<=2),
   Real.sqrt_mul ht_pos.le,Real.sqrt_mul hd0.le,Real.sqrt_mul (by norm_num:(0:ℝ)<=2)]
  have hst:Real.sqrt t≠0:=(Real.sqrt_pos.mpr ht_pos).ne'
  have hsd:Real.sqrt d≠0:=(Real.sqrt_pos.mpr hd0).ne'
  have hsm:Real.sqrt (m:ℝ)≠0:=(Real.sqrt_pos.mpr hm_pos).ne'
  have hs2:Real.sqrt 2≠0:=(Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs1d:Real.sqrt (1+d)≠0:=(Real.sqrt_pos.mpr h1d).ne'
  have hsD:Real.sqrt (DFun d)≠0:=(Real.sqrt_pos.mpr hD_pos).ne'
  field_simp
  rw [Real.sq_sqrt ht_pos.le,Real.sq_sqrt hd0.le]
 have hX_div:Xfun (m:ℝ) (y:ℝ)/(m:ℝ)^(3/2:ℝ)=d^2/Real.sqrt (m:ℝ):=by
  unfold Xfun;rw [hm32];change (m:ℝ)*d^2/((m:ℝ)*Real.sqrt (m:ℝ))=_
  field_simp [hm_pos.ne']
 rw [hX_div,
  show 4/stirlingSeq y*Real.sqrt (t*(2+d)/(2*(1+d)*DFun d)) *
   Real.exp (phi (m:ℝ) (y:ℝ))*(d^2/Real.sqrt (m:ℝ)) =
   (4/stirlingSeq y)*Real.exp (phi (m:ℝ) (y:ℝ)) *
    (Real.sqrt (t*(2+d)/(2*(1+d)*DFun d))*(d^2/Real.sqrt (m:ℝ))) by ring,
  hsq_id,Real.sqrt_mul (by norm_num:(0:ℝ)<=2)]
 have hsty_ne:stirlingSeq y≠0:=(stirlingSeq'_pos (y - 1) |>.trans_eq (by congr 1;omega)).ne'
 have hs2:Real.sqrt 2≠0:=(Real.sqrt_pos.mpr (by norm_num)).ne'
 have hsy:Real.sqrt (y:ℝ)≠0:=(Real.sqrt_pos.mpr hy_pos).ne'
 have hsD:Real.sqrt (DFun d)≠0:=(Real.sqrt_pos.mpr hD_pos).ne'
 have hyy:(y:ℝ)^y≠0:=pow_ne_zero _ hy_pos.ne'
 have hey:(Real.exp 1)^y≠0:=pow_ne_zero _ (Real.exp_pos 1).ne'
 field_simp
lemma W_env_bound {m y:ℕ} (hm:1<=m) (hy:1<=y) :
  Wfun (m:ℝ) (y:ℝ) ≤
   (8/Real.sqrt Real.pi)*Real.exp (phi (m:ℝ) (y:ℝ)) *
    (Xfun (m:ℝ) (y:ℝ)/(m:ℝ)^(3/2:ℝ)):=by
 rw [Wfun_eq_phi_stirling hm hy]
 set d:=deltaOfQ ((m:ℝ)/(y:ℝ))
 set t:=tOfQ ((m:ℝ)/(y:ℝ))
 have hq:0 < (m:ℝ)/(y:ℝ):=div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hy)
 have ht:=tOfQ_mem hq
 have hd0:0 < d:=deltaOfQ_pos hq
 have hd1:d < 1:=deltaOfQ_lt_one hq.le
 have hst_ge:Real.sqrt Real.pi<=stirlingSeq y:=Stirling.sqrt_pi_le_stirlingSeq (by omega)
 have h1:4/stirlingSeq y<=4/Real.sqrt Real.pi :=
  div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos) hst_ge
 have h2:Real.sqrt (t*(2+d)/(2*(1+d)*DFun d))<=2:=by
  have hD:1<=DFun d:=(DFun_bounds hd0.le hd1.le).1
  have hle:t*(2+d)/(2*(1+d)*DFun d)<=4:=by
   rw [div_le_iff₀ (by positivity)];nlinarith [ht.1,ht.2]
  calc
   Real.sqrt (t*(2+d)/(2*(1+d)*DFun d))
    ≤ Real.sqrt 4:=Real.sqrt_le_sqrt hle
   _=2:=by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
 have hX_nn:0<=Xfun (m:ℝ) (y:ℝ)/(m:ℝ)^(3/2:ℝ):=by unfold Xfun;positivity
 calc
  (4/stirlingSeq y)*Real.sqrt (t*(2+d)/(2*(1+d)*DFun d)) *
    Real.exp (phi (m:ℝ) (y:ℝ))*(Xfun (m:ℝ) (y:ℝ)/(m:ℝ)^(3/2:ℝ))
   ≤ ((4/Real.sqrt Real.pi)*2)*Real.exp (phi (m:ℝ) (y:ℝ)) *
    (Xfun (m:ℝ) (y:ℝ)/(m:ℝ)^(3/2:ℝ)):=by
    apply mul_le_mul_of_nonneg_right _ hX_nn
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
  _=(8/Real.sqrt Real.pi)*Real.exp (phi (m:ℝ) (y:ℝ)) *
    (Xfun (m:ℝ) (y:ℝ)/(m:ℝ)^(3/2:ℝ)):=by ring
lemma W_ratio_tail_bound {m y s:ℕ} (hm:2<=m) (hy:1<=y) (hs1:1<=s) (hs2:3*s<=2*m) :
  Wfun ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ)/Wfun (m:ℝ) (y:ℝ) ≤
   36*Real.exp (phi ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi (m:ℝ) (y:ℝ)):=by
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
 have hy_pos:(0:ℝ) < (y:ℝ):=Nat.cast_pos.mpr hy
 have hms_pos:(0:ℝ) < ((m - s:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
 have hy1_pos:(0:ℝ) < ((y+1:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
 have hcm:((m - s:ℕ):ℝ)=(m:ℝ) - (s:ℝ):=Nat.cast_sub (by omega)
 have hcy:((y+1:ℕ):ℝ)=(y:ℝ)+1:=by push_cast;rfl
 have hq0:0 < (m:ℝ)/(y:ℝ):=div_pos hm_pos hy_pos
 have hq1:0 < ((m - s:ℕ):ℝ)/((y+1:ℕ):ℝ):=div_pos hms_pos hy1_pos
 set t0:=tOfQ ((m:ℝ)/(y:ℝ))
 set t1:=tOfQ (((m - s:ℕ):ℝ)/((y+1:ℕ):ℝ))
 set d0:=deltaOfQ ((m:ℝ)/(y:ℝ))
 set d1:=deltaOfQ (((m - s:ℕ):ℝ)/((y+1:ℕ):ℝ))
 have ht0:=tOfQ_mem hq0
 have ht1:=tOfQ_mem hq1
 have hd0:=deltaOfQ_pos hq0
 have hd1:=deltaOfQ_pos hq1
 have hd0_le:d0<=1:=(deltaOfQ_lt_one hq0.le).le
 have hd1_le:d1<=1:=(deltaOfQ_lt_one hq1.le).le
 have hD0:=DFun_bounds hd0.le hd0_le
 have hD1:=DFun_bounds hd1.le hd1_le
 have hd1_le_d0:d1<=d0:=by
  apply deltaOfQ_mono hq1.le
  rw [hcm,hcy]
  exact div_le_div₀ hm_pos.le (by linarith [Nat.cast_nonneg (α:=ℝ) s]) hy_pos (by linarith)
 have ht_rat:t1/t0<=12:=by
  have h0:=q_eq_delta_formula hq0
  have h1:=q_eq_delta_formula hq1
  have hq_rat:((m:ℝ)/(y:ℝ))/(((m - s:ℕ):ℝ)/((y+1:ℕ):ℝ))<=6:=by
   rw [div_le_iff₀ hq1]
   rw [hcm,hcy,div_le_iff₀ hy_pos]
   have h3s:3*(s:ℝ)<=2*(m:ℝ):=by exact_mod_cast hs2
   have h1y:(1:ℝ)<=(y:ℝ):=by exact_mod_cast hy
   rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by linarith:0 < (y:ℝ)+1)]
   nlinarith
  have h1d0:1 - d0^2=t0*(1+d0):=by dsimp only [d0,t0,deltaOfQ];ring
  have h1d1:1 - d1^2=t1*(1+d1):=by dsimp only [d1,t1,deltaOfQ];ring
  change (m:ℝ)/(y:ℝ)=d0*(2+d0)/(2*(1 - d0^2)) at h0
  change ((m - s:ℕ):ℝ)/((y+1:ℕ):ℝ)=d1*(2+d1)/(2*(1 - d1^2)) at h1
  rw [h1d0] at h0;rw [h1d1] at h1
  have hteq:t1/t0=(((m:ℝ)/(y:ℝ))/(((m - s:ℕ):ℝ)/((y+1:ℕ):ℝ))) *
    ((d1*(2+d1))/(d0*(2+d0)))*((1+d0)/(1+d1)):=by
   rw [h0,h1]
   have ht0_ne:t0≠0:=ht0.1.ne'
   have ht1_ne:t1≠0:=ht1.1.ne'
   have hd0_ne:d0≠0:=hd0.ne'
   have hd1_ne:d1≠0:=hd1.ne'
   have h1d0_ne:1+d0≠0:=by linarith
   have h1d1_ne:1+d1≠0:=by linarith
   have h2d0_ne:2+d0≠0:=by linarith
   have h2d1_ne:2+d1≠0:=by linarith
   field_simp
  rw [hteq]
  have ha:(d1*(2+d1))/(d0*(2+d0))<=1:=by
   rw [div_le_one (by positivity)];nlinarith
  have hb:(1+d0)/(1+d1)<=2:=by
   rw [div_le_iff₀ (by linarith)];linarith
  calc
   (((m:ℝ)/(y:ℝ))/(((m - s:ℕ):ℝ)/((y+1:ℕ):ℝ))) *
     ((d1*(2+d1))/(d0*(2+d0)))*((1+d0)/(1+d1))
    ≤ 6*1*2:=mul_le_mul (mul_le_mul hq_rat ha (by positivity) (by norm_num)) hb (by positivity) (by norm_num)
   _=12:=by norm_num
 have hg1:Real.Gamma ((y+1:ℕ):ℝ)=(y:ℝ)*Real.Gamma (y:ℝ):=by
  rw [hcy];exact Real.Gamma_add_one hy_pos.ne'
 have hW_div:Wfun ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ)/Wfun (m:ℝ) (y:ℝ) =
   ((1/(y:ℝ))*Real.exp (((y:ℝ)+1)*Real.log ((y:ℝ)+1) - ((y:ℝ)+1) -
    ((y:ℝ)*Real.log (y:ℝ) - (y:ℝ)))) *
   ((t1/t0)*((y:ℝ)/((y:ℝ)+1))*(d1/d0)^(3/2:ℝ)*Real.sqrt (DFun d0/DFun d1)) *
   Real.exp (phi ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi (m:ℝ) (y:ℝ)):=by
  unfold Wfun Lfun afun
  rw [hg1,hcy]
  have hexp_a:Real.exp ((Real.log (t1/((y:ℝ)+1))+(3/2:ℝ)*Real.log d1 - (1/2:ℝ)*Real.log (DFun d1)) -
    (Real.log (t0/(y:ℝ))+(3/2:ℝ)*Real.log d0 - (1/2:ℝ)*Real.log (DFun d0))) =
    (t1/t0)*((y:ℝ)/((y:ℝ)+1))*(d1/d0)^(3/2:ℝ)*Real.sqrt (DFun d0/DFun d1):=by
   have h1:(Real.log (t1/((y:ℝ)+1))+(3/2:ℝ)*Real.log d1 - (1/2:ℝ)*Real.log (DFun d1)) -
     (Real.log (t0/(y:ℝ))+(3/2:ℝ)*Real.log d0 - (1/2:ℝ)*Real.log (DFun d0)) =
     Real.log ((t1/t0)*((y:ℝ)/((y:ℝ)+1))) +
     Real.log (d1/d0)*(3/2:ℝ)+Real.log (DFun d0/DFun d1)*(1/2:ℝ):=by
    rw [Real.log_mul (div_pos ht1.1 ht0.1).ne' (div_pos hy_pos (by linarith)).ne',
     Real.log_div ht1.1.ne' (by linarith),Real.log_div ht0.1.ne' hy_pos.ne',
     Real.log_div ht1.1.ne' ht0.1.ne',Real.log_div hy_pos.ne' (by linarith),
     Real.log_div hd1.ne' hd0.ne',Real.log_div (by linarith:DFun d0≠0) (by linarith:DFun d1≠0)]
    ring
   rw [h1,Real.exp_add,Real.exp_add,
    Real.exp_log (mul_pos (div_pos ht1.1 ht0.1) (div_pos hy_pos (by linarith))),
    ← Real.rpow_def_of_pos (div_pos hd1 hd0),← Real.rpow_def_of_pos (div_pos (by linarith) (by linarith)),
    ← Real.sqrt_eq_rpow]
  have hsub:(phi ((m - s:ℕ):ℝ) ((y:ℝ)+1)+((y:ℝ)+1)*Real.log ((y:ℝ)+1) - ((y:ℝ)+1) +
    (Real.log (t1/((y:ℝ)+1))+(3/2:ℝ)*Real.log d1 - (1/2:ℝ)*Real.log (DFun d1))) -
    (phi (m:ℝ) (y:ℝ)+(y:ℝ)*Real.log (y:ℝ) - (y:ℝ) +
    (Real.log (t0/(y:ℝ))+(3/2:ℝ)*Real.log d0 - (1/2:ℝ)*Real.log (DFun d0))) =
    (((y:ℝ)+1)*Real.log ((y:ℝ)+1) - ((y:ℝ)+1) - ((y:ℝ)*Real.log (y:ℝ) - (y:ℝ))) +
    ((Real.log (t1/((y:ℝ)+1))+(3/2:ℝ)*Real.log d1 - (1/2:ℝ)*Real.log (DFun d1)) -
     (Real.log (t0/(y:ℝ))+(3/2:ℝ)*Real.log d0 - (1/2:ℝ)*Real.log (DFun d0))) +
    (phi ((m - s:ℕ):ℝ) ((y:ℝ)+1) - phi (m:ℝ) (y:ℝ)):=by ring
  have hGy_ne:Real.Gamma (y:ℝ)≠0:=(Real.Gamma_pos_of_pos hy_pos).ne'
  have ht1_eq:tOfQ (((m - s:ℕ):ℝ)/((y:ℝ)+1))=t1:=by rw [← hcy]
  have hd1_eq:1 - tOfQ (((m - s:ℕ):ℝ)/((y:ℝ)+1))=d1:=by rw [← hcy];rfl
  have hd0_eq:1 - tOfQ ((m:ℝ)/(y:ℝ))=d0:=rfl
  have ht0_eq:tOfQ ((m:ℝ)/(y:ℝ))=t0:=rfl
  rw [hd1_eq,ht1_eq,hd0_eq,ht0_eq]
  have hdiv_step:∀ (A B:ℝ),
    (4*Real.sqrt 2*Real.exp A/((y:ℝ)*Real.Gamma (y:ℝ))) /
    (4*Real.sqrt 2*Real.exp B/Real.Gamma (y:ℝ)) =
    (1/(y:ℝ))*Real.exp (A - B):=fun A B => by
   rw [Real.exp_sub];field_simp [hy_pos.ne',hGy_ne]
  rw [hdiv_step,hsub,Real.exp_add,Real.exp_add,hexp_a];ring
 rw [hW_div]
 have hy_fac:(1/(y:ℝ))*Real.exp (((y:ℝ)+1)*Real.log ((y:ℝ)+1) - ((y:ℝ)+1) -
   ((y:ℝ)*Real.log (y:ℝ) - (y:ℝ)))*((y:ℝ)/((y:ℝ)+1))<=1:=by
  have hlog_le:Real.log (((y:ℝ)+1)/(y:ℝ))<=1/(y:ℝ):=by
   have:=Real.log_le_sub_one_of_pos (div_pos (by linarith:0 < (y:ℝ)+1) hy_pos)
   rwa [show ((y:ℝ)+1)/(y:ℝ) - 1=1/(y:ℝ) by field_simp [hy_pos.ne'];ring] at this
  have hexp_le:Real.exp (((y:ℝ)+1)*Real.log ((y:ℝ)+1) - ((y:ℝ)+1) -
    ((y:ℝ)*Real.log (y:ℝ) - (y:ℝ)))<=(y:ℝ)+1:=by
   have harg:((y:ℝ)+1)*Real.log ((y:ℝ)+1) - ((y:ℝ)+1) -
     ((y:ℝ)*Real.log (y:ℝ) - (y:ℝ)) =
     Real.log ((y:ℝ)+1)+((y:ℝ)*Real.log (((y:ℝ)+1)/(y:ℝ)) - 1):=by
    rw [Real.log_div (by linarith:(y:ℝ)+1≠0) hy_pos.ne'];ring
   rw [harg,Real.exp_add,Real.exp_log (by linarith:0 < (y:ℝ)+1)]
   have hle0:(y:ℝ)*Real.log (((y:ℝ)+1)/(y:ℝ)) - 1<=0:=by
    have:=mul_le_mul_of_nonneg_left hlog_le hy_pos.le
    rw [mul_one_div_cancel hy_pos.ne'] at this;linarith
   calc
    ((y:ℝ)+1)*Real.exp ((y:ℝ)*Real.log (((y:ℝ)+1)/(y:ℝ)) - 1)
     ≤ ((y:ℝ)+1)*1:=mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hle0) (by linarith)
    _=(y:ℝ)+1:=mul_one _
  have hrearr:(1/(y:ℝ))*Real.exp (((y:ℝ)+1)*Real.log ((y:ℝ)+1) - ((y:ℝ)+1) -
    ((y:ℝ)*Real.log (y:ℝ) - (y:ℝ)))*((y:ℝ)/((y:ℝ)+1)) =
    Real.exp (((y:ℝ)+1)*Real.log ((y:ℝ)+1) - ((y:ℝ)+1) -
    ((y:ℝ)*Real.log (y:ℝ) - (y:ℝ)))/((y:ℝ)+1):=by
   field_simp [hy_pos.ne',(show (y:ℝ)+1≠0 by linarith)]
  rw [hrearr,div_le_one (by linarith)]
  exact hexp_le
 have hd_rat:(d1/d0)^(3/2:ℝ)<=1 :=
  Real.rpow_le_one (div_nonneg hd1.le hd0.le) ((div_le_one hd0).mpr hd1_le_d0) (by norm_num)
 have hD_rat:Real.sqrt (DFun d0/DFun d1)<=3:=by
  have hle:DFun d0/DFun d1<=9:=by
   rw [div_le_iff₀ (by linarith)];linarith [hD0.2,hD1.1]
  calc
   Real.sqrt (DFun d0/DFun d1)<=Real.sqrt 9:=Real.sqrt_le_sqrt hle
   _=3:=by rw [show (9:ℝ)=3^2 by norm_num,Real.sqrt_sq (by norm_num)]
 have hcomb:((1/(y:ℝ))*Real.exp (((y:ℝ)+1)*Real.log ((y:ℝ)+1) - ((y:ℝ)+1) -
    ((y:ℝ)*Real.log (y:ℝ) - (y:ℝ)))) *
   ((t1/t0)*((y:ℝ)/((y:ℝ)+1))*(d1/d0)^(3/2:ℝ)*Real.sqrt (DFun d0/DFun d1))<=36:=by
  have heq:((1/(y:ℝ))*Real.exp (((y:ℝ)+1)*Real.log ((y:ℝ)+1) - ((y:ℝ)+1) -
     ((y:ℝ)*Real.log (y:ℝ) - (y:ℝ)))) *
    ((t1/t0)*((y:ℝ)/((y:ℝ)+1))*(d1/d0)^(3/2:ℝ)*Real.sqrt (DFun d0/DFun d1)) =
    (((1/(y:ℝ))*Real.exp (((y:ℝ)+1)*Real.log ((y:ℝ)+1) - ((y:ℝ)+1) -
     ((y:ℝ)*Real.log (y:ℝ) - (y:ℝ))))*((y:ℝ)/((y:ℝ)+1))) *
    ((t1/t0)*((d1/d0)^(3/2:ℝ)*Real.sqrt (DFun d0/DFun d1))):=by ring
  rw [heq]
  have hpart2:(t1/t0)*((d1/d0)^(3/2:ℝ)*Real.sqrt (DFun d0/DFun d1))<=36:=by
   calc
    (t1/t0)*((d1/d0)^(3/2:ℝ)*Real.sqrt (DFun d0/DFun d1))
     ≤ 12*(1*3) :=
      mul_le_mul ht_rat (mul_le_mul hd_rat hD_rat (Real.sqrt_nonneg _) (by norm_num)) (by positivity) (by norm_num)
    _=36:=by norm_num
  have hpart2_nn:0<=(t1/t0)*((d1/d0)^(3/2:ℝ)*Real.sqrt (DFun d0/DFun d1)) :=
   mul_nonneg (div_nonneg ht1.1.le ht0.1.le)
    (mul_nonneg (Real.rpow_nonneg (div_nonneg hd1.le hd0.le) _) (Real.sqrt_nonneg _))
  calc
   _<=1*36:=mul_le_mul hy_fac hpart2 hpart2_nn (by norm_num)
   _=36:=one_mul 36
 exact mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le
theorem W_boundary_lower {K_lo K_hi ε:ℝ} (hKlo:0 < K_lo) (hK:K_lo<=K_hi) (hε:0 < ε) (hε1:ε < 1) :
  ∃ Y:ℕ,1<=Y∧∀ m y:ℕ,Y<=y->1<=m →
   K_lo<=Xfun (m:ℝ) (y:ℝ)->Xfun (m:ℝ) (y:ℝ)<=K_hi →
   (1 - ε)*((4*(y:ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
     (4*Xfun (m:ℝ) (y:ℝ)*Real.exp (Xfun (m:ℝ) (y:ℝ)/3)) ≤
    Wfun (m:ℝ) (y:ℝ):=by
 let e1:ℝ:=ε/4
 have he1_pos:0 < e1:=by dsimp only [e1];linarith
 have he1_lt:e1 < 1/4:=by dsimp only [e1];linarith
 have hst_hi:∀ᶠ y:ℕ in atTop,stirlingSeq y<=(1+e1)*Real.sqrt Real.pi :=
  tendsto_stirlingSeq_sqrt_pi.eventually (ge_mem_nhds (by
   have:=Real.sqrt_pos.mpr Real.pi_pos;nlinarith))
 obtain ⟨N_st,hN_st⟩:=eventually_atTop.mp hst_hi
 have hKhi_pos:0 < K_hi:=lt_of_lt_of_le hKlo hK
 let d_max:ℝ:=min (1/4:ℝ) (e1/16)
 have hdmax_pos:0 < d_max:=lt_min (by norm_num) (by linarith)
 let Y:ℕ:=max (max N_st 1) (Nat.ceil (4*K_hi/d_max^3)+1)
 refine ⟨Y,le_trans (le_max_right N_st 1) (le_max_left _ _),fun m y hy hm hXlo hXhi => ?_⟩
 have hy1:1<=y:=le_trans (le_trans (le_max_right N_st 1) (le_max_left _ _)) hy
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr hm
 have hy_pos:(0:ℝ) < (y:ℝ):=Nat.cast_pos.mpr hy1
 have hq_pos:0 < (m:ℝ)/(y:ℝ):=div_pos hm_pos hy_pos
 set d:=deltaOfQ ((m:ℝ)/(y:ℝ))
 set t:=tOfQ ((m:ℝ)/(y:ℝ))
 have ht:=tOfQ_mem hq_pos
 have hd0:0 < d:=deltaOfQ_pos hq_pos
 have hd1:d < 1:=deltaOfQ_lt_one hq_pos.le
 have hd_cube:d^3<=4*K_hi/(y:ℝ):=by
  have hq_ge:d/2<=(m:ℝ)/(y:ℝ):=by
   have h:=(delta_bounds_of_q hq_pos.le).2
   rw [le_div_iff₀ (by positivity)] at h
   have h1:d<=2*((m:ℝ)/(y:ℝ)):=by nlinarith
   linarith
  have hm_ge:(y:ℝ)*d/2<=(m:ℝ):=by
   have:=(le_div_iff₀ hy_pos).mp hq_ge;linarith
  have hX_ge:(y:ℝ)*d^3/2<=Xfun (m:ℝ) (y:ℝ):=by
   unfold Xfun;change (y:ℝ)*d^3/2<=(m:ℝ)*d^2
   nlinarith [sq_nonneg d]
  rw [le_div_iff₀ hy_pos];linarith
 have hd_le_max:d<=d_max:=by
  have hy_ge:4*K_hi/d_max^3<=(y:ℝ):=by
   have h1:Nat.ceil (4*K_hi/d_max^3)+1<=y:=le_trans (le_max_right _ _) hy
   have h2:(Nat.ceil (4*K_hi/d_max^3):ℝ)<=(y:ℝ):=by exact_mod_cast (by omega:Nat.ceil (4*K_hi/d_max^3)<=y)
   exact (Nat.le_ceil _).trans h2
  have hcube:d^3<=d_max^3:=by
   refine hd_cube.trans ?_
   rw [div_le_iff₀ hy_pos]
   have:=(div_le_iff₀ (pow_pos hdmax_pos 3)).mp hy_ge;linarith
  by_contra hgt;push Not at hgt
  have:=pow_lt_pow_left₀ hgt hdmax_pos.le (by norm_num:3≠0)
  linarith
 have hd_q:d<=1/4:=hd_le_max.trans (min_le_left _ _)
 have hd_e:d<=e1/16:=hd_le_max.trans (min_le_right _ _)
 have hy_Nst:N_st<=y:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
 have hst_y:stirlingSeq y<=(1+e1)*Real.sqrt Real.pi:=hN_st y hy_Nst
 have hst_pos:0 < stirlingSeq y:=stirlingSeq'_pos (y - 1) |>.trans_eq (by congr 1;omega)
 have hfac1:(1 - e1)*(4/Real.sqrt Real.pi)<=4/stirlingSeq y:=by
  rw [le_div_iff₀ hst_pos]
  have h1:(1 - e1)*(1+e1)<=1:=by nlinarith only [he1_pos]
  calc
   (1 - e1)*(4/Real.sqrt Real.pi)*stirlingSeq y
    ≤ (1 - e1)*(4/Real.sqrt Real.pi)*((1+e1)*Real.sqrt Real.pi) :=
     mul_le_mul_of_nonneg_left hst_y (mul_nonneg (by linarith only [he1_lt]) (by positivity))
   _=4*((1 - e1)*(1+e1)):=by field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
   _<=4*1:=by linarith only [h1]
   _=4:=mul_one 4
 have hfac2:1 - e1<=Real.sqrt (t*(2+d)/(2*(1+d)*DFun d)):=by
  rw [← Real.sqrt_sq (by linarith only [he1_lt]:0<=1 - e1)]
  apply Real.sqrt_le_sqrt
  have ht_eq:t=1 - d:=by dsimp only [t,d,deltaOfQ];ring
  rw [ht_eq];unfold DFun
  have hden:0 < 2*(1+d)*((1+d)*(1+d+d^2)):=by positivity
  rw [le_div_iff₀ hden]
  have h1:(1 - e1)^2<=1 - e1:=by nlinarith only [he1_pos,he1_lt]
  have h2:(1 - d)*(2+d) - (1 - e1)*(2*(1+d)*((1+d)*(1+d+d^2)))>=0:=by
   have hd_poly:2*(1+d)*((1+d)*(1+d+d^2))<=2+12*d:=by
    have hd2:d^2<=d/4:=by nlinarith only [hd0,hd_q]
    have hd3:d^3<=d/16:=by nlinarith only [hd0,hd_q,hd2]
    have hd4:d^4<=d/64:=by nlinarith only [hd0,hd_q,hd3]
    nlinarith only [hd0,hd_q,hd2,hd3,hd4]
   have h3:(1 - e1)*(2*(1+d)*((1+d)*(1+d+d^2)))<=(1 - e1)*(2+12*d) :=
    mul_le_mul_of_nonneg_left hd_poly (by linarith only [he1_lt])
   nlinarith only [h3,hd0,hd_q,hd_e,he1_pos,he1_lt]
  nlinarith only [h1,h2,hden]
 have hexp_ge:(4*(y:ℝ))^m*Real.exp (Xfun (m:ℝ) (y:ℝ)/3)<=Real.exp (phi (m:ℝ) (y:ℝ)):=by
  have h:=phi_ge_X_div_three hm_pos hy_pos
  have h1:=Real.exp_le_exp.mpr h
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by positivity:0 < 4*(y:ℝ))] at h1
  exact h1
 rw [Wfun_eq_phi_stirling hm hy1]
 have hprod_eps:1 - ε<=(1 - e1)*(1 - e1):=by dsimp only [e1];nlinarith only [hε,hε1]
 have hX_nn:0<=Xfun (m:ℝ) (y:ℝ)/(m:ℝ)^(3/2:ℝ):=by unfold Xfun;positivity
 have hrearr:(1 - ε)*((4*(y:ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
   (4*Xfun (m:ℝ) (y:ℝ)*Real.exp (Xfun (m:ℝ) (y:ℝ)/3)) =
   (1 - ε)*(4/Real.sqrt Real.pi)*((4*(y:ℝ))^m*Real.exp (Xfun (m:ℝ) (y:ℝ)/3)) *
    (Xfun (m:ℝ) (y:ℝ)/(m:ℝ)^(3/2:ℝ)):=by ring
 rw [hrearr]
 apply mul_le_mul_of_nonneg_right _ hX_nn
 refine mul_le_mul ?_ hexp_ge (by positivity) (by positivity)
 calc
  (1 - ε)*(4/Real.sqrt Real.pi)
   ≤ ((1 - e1)*(1 - e1))*(4/Real.sqrt Real.pi) :=
    mul_le_mul_of_nonneg_right hprod_eps (by positivity)
  _=((1 - e1)*(4/Real.sqrt Real.pi))*(1 - e1):=by ring
  _<=(4/stirlingSeq y)*Real.sqrt (t*(2+d)/(2*(1+d)*DFun d)) :=
    mul_le_mul hfac1 hfac2 (by linarith) (by positivity)
end S3
namespace S4
open Finset Filter Real
lemma summable_pow_mul_geom {r:ℝ} (hr0:0<=r) (hr1:r < 1) (k:ℕ) :
  Summable (fun n:ℕ => (n:ℝ)^k*r^n) :=
 summable_pow_mul_geometric_of_norm_lt_one k (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr0])
lemma summable_pow_mul_geom_pred {θ:ℝ} (hθ0:0<=θ) (hθ1:θ < 1) (k:ℕ) :
  Summable (fun n:ℕ => (n:ℝ)^k*θ^(n - 1)):=by
 by_cases hθz:θ=0
 ·
  subst hθz
  refine summable_of_ne_finset_zero (s:={0,1}) fun n hn => ?_
  simp only [mem_insert,mem_singleton,not_or] at hn
  rw [zero_pow (by omega),mul_zero]
 ·
  have hθ_pos:0 < θ:=lt_of_le_of_ne hθ0 (Ne.symm hθz)
  have hbase:=(summable_pow_mul_geom hθ0 hθ1 k).mul_left θ⁻¹
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
   (hbase.add (summable_of_ne_finset_zero (s:={0}) (f:=fun n => if n=0 then (0:ℝ)^k else 0)
    (fun n hn => if_neg (Finset.notMem_singleton.mp hn))))
  intro n
  cases n with
  | zero => simp;positivity
  | succ m =>
   simp only [Nat.succ_ne_zero,↓reduceIte,add_zero,Nat.add_sub_cancel]
   have hpow:θ⁻¹*θ^(m+1)=θ^m:=by
    rw [pow_succ',← mul_assoc,inv_mul_cancel₀ hθ_pos.ne',one_mul]
   apply le_of_eq
   calc
    ((m+1:ℕ):ℝ)^k*θ^m
     = ((m+1:ℕ):ℝ)^k*(θ⁻¹*θ^(m+1)):=by rw [hpow]
    _=θ⁻¹*(((m+1:ℕ):ℝ)^k*θ^(m+1)):=by ring
lemma hasDerivAt_tsum_pow {a:ℕ->ℝ} {f:ℝ->ℝ} {z f':ℝ} {R:ℝ}
  (ha_nn:∀ n,0<=a n)
  (ha_sum:∀ r:ℝ,0<=r->r < R->Summable (fun n:ℕ => (n:ℝ)*a n*r^(n - 1)))
  (hz:z ∈ Set.Ioo (0:ℝ) R)
  (heq:∀ x ∈ Set.Ioo (0:ℝ) R,∑' n:ℕ,a n*x^n=f x)
  (hf:HasDerivAt f f' z) :
  ∑' n:ℕ,(n:ℝ)*a n*z^(n - 1)=f':=by
 let lo:ℝ:=z/2
 let hi:ℝ:=(z+R)/2
 have hlo_lt:lo < z:=by dsimp only [lo];linarith [hz.1]
 have hz_lt:z < hi:=by dsimp only [hi];linarith [hz.2]
 have hhi_pos:0 < hi:=by dsimp only [hi];linarith [hz.1,hz.2]
 have hhi_lt:hi < R:=by dsimp only [hi];linarith [hz.2]
 have hu:Summable (fun n:ℕ => (n:ℝ)*a n*hi^(n - 1)):=ha_sum hi hhi_pos.le hhi_lt
 have hg_deriv:∀ (n:ℕ) (y:ℝ),y ∈ Set.Ioo lo hi →
   HasDerivAt (fun x:ℝ => a n*x^n) ((n:ℝ)*a n*y^(n - 1)) y:=by
  intro n y _
  exact ((hasDerivAt_pow n y).const_mul (a n)).congr_deriv (by ring)
 have hg_bound:∀ (n:ℕ) (y:ℝ),y ∈ Set.Ioo lo hi →
   ‖(n:ℝ)*a n*y^(n - 1)‖<=(n:ℝ)*a n*hi^(n - 1):=by
  intro n y hy
  have hy0:0<=y:=by dsimp only [lo] at hy;linarith [hy.1,hz.1]
  have hnn:0<=(n:ℝ)*a n*y^(n - 1) :=
   mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (ha_nn n)) (pow_nonneg hy0 _)
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy.2.le _)
   (mul_nonneg (Nat.cast_nonneg n) (ha_nn n))
 have hg0:Summable (fun n:ℕ => a n*z^n):=by
  have hdom:Summable (fun n:ℕ => hi*((n:ℝ)*a n*hi^(n - 1))):=hu.mul_left hi
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (ha_nn n) (pow_nonneg hz.1.le n)) ?_
   (hdom.add (summable_of_ne_finset_zero (s:={0}) (f:=fun n => if n=0 then a 0 else 0)
    (fun n hn => if_neg (Finset.notMem_singleton.mp hn))))
  intro n
  cases n with
  | zero => simp
  | succ k =>
   simp only [Nat.succ_ne_zero,↓reduceIte,add_zero,Nat.add_sub_cancel]
   have h1:z^(k+1)<=hi^(k+1):=pow_le_pow_left₀ hz.1.le hz_lt.le _
   have h2:(1:ℝ)<=((k+1:ℕ):ℝ):=by exact_mod_cast (by omega:1<=k+1)
   have hpow:hi*hi^k=hi^(k+1):=by rw [pow_succ']
   calc
    a (k+1)*z^(k+1)
     ≤ a (k+1)*hi^(k+1):=mul_le_mul_of_nonneg_left h1 (ha_nn _)
    _=1*(a (k+1)*hi^(k+1)):=(one_mul _).symm
    _<=((k+1:ℕ):ℝ)*(a (k+1)*hi^(k+1)) :=
      mul_le_mul_of_nonneg_right h2 (mul_nonneg (ha_nn _) (pow_nonneg hhi_pos.le _))
    _=hi*(((k+1:ℕ):ℝ)*a (k+1)*hi^k):=by rw [← hpow];ring
 have hd_tsum:=hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
  hg_deriv hg_bound ⟨hlo_lt,hz_lt⟩ hg0 ⟨hlo_lt,hz_lt⟩
 have hev:(fun x:ℝ => ∑' n:ℕ,a n*x^n) =ᶠ[nhds z] f:=by
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hlo_lt,hz_lt⟩] with x hx
  exact heq x ⟨by dsimp only [lo] at hx;linarith [hx.1,hz.1],by linarith [hx.2]⟩
 exact (hd_tsum.congr_of_eventuallyEq hev.symm).unique hf
lemma hasDerivAt_tsum_pow_mul {a:ℕ->ℝ} {f:ℝ->ℝ} {z f':ℝ} {R:ℝ}
  (ha_nn:∀ n,0<=a n)
  (ha_sum:∀ r:ℝ,0<=r->r < R->Summable (fun n:ℕ => (n:ℝ)*a n*r^(n - 1)))
  (hz:z ∈ Set.Ioo (0:ℝ) R)
  (heq:∀ x ∈ Set.Ioo (0:ℝ) R,∑' n:ℕ,a n*x^n=f x)
  (hf:HasDerivAt f f' z) :
  ∑' n:ℕ,(n:ℝ)*a n*z^n=z*f':=by
 have hd:=hasDerivAt_tsum_pow ha_nn ha_sum hz heq hf
 rw [← hd,← tsum_mul_left]
 congr 1;ext n
 cases n with
 | zero => simp
 | succ k => simp only [Nat.add_sub_cancel,pow_succ'];ring
lemma catalan_tsum_eq {c:ℕ->ℝ}
  (hc0:c 0=1) (hc_nn:∀ n,0<=c n) (hc_le:∀ n,c n<=(4:ℝ)^n)
  (hc_conv:∀ n,c (n+1)=∑ k ∈ range (n+1),c k*c (n - k)) :
  ∀ z ∈ Set.Ico (0:ℝ) (1/4),
   Summable (fun n:ℕ => c n*z^n) ∧
   ∑' n:ℕ,c n*z^n=2/(1+Real.sqrt (1 - 4*z)):=by
 have hsum:∀ z ∈ Set.Ico (0:ℝ) (1/4),Summable (fun n:ℕ => c n*z^n):=by
  intro z hz
  have h4z:4*z < 1:=by linarith [hz.2]
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hc_nn n) (pow_nonneg hz.1 n))
   (fun n => ?_) (summable_geometric_of_lt_one (by linarith [hz.1]) h4z)
  calc
   c n*z^n<=(4:ℝ)^n*z^n:=mul_le_mul_of_nonneg_right (hc_le n) (pow_nonneg hz.1 n)
   _=(4*z)^n:=(mul_pow 4 z n).symm
 let F:ℝ->ℝ:=fun z => ∑' n:ℕ,c n*z^n
 have hquad:∀ z ∈ Set.Ico (0:ℝ) (1/4),F z=1+z*F z^2:=by
  intro z hz
  have hs:=hsum z hz
  have hsn:Summable (fun n:ℕ => ‖c n*z^n‖) :=
   hs.congr fun n => (Real.norm_of_nonneg (mul_nonneg (hc_nn n) (pow_nonneg hz.1 n))).symm
  have hprod:=tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsn hsn
  have hF2:F z^2=∑' n:ℕ,c (n+1)*z^n:=by
   dsimp only [F];rw [sq,hprod]
   congr 1;ext n
   rw [hc_conv n,Finset.sum_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
   apply Finset.sum_congr rfl;intro k hk
   rw [mem_range] at hk
   have hpow:z^k*z^(n - k)=z^n:=by rw [← pow_add,show k+(n - k)=n by omega]
   calc
    c k*z^k*(c (n - k)*z^(n - k))
     = c k*c (n - k)*(z^k*z^(n - k)):=by ring
    _=c k*c (n - k)*z^n:=by rw [hpow]
  have hshift:F z=c 0*z^0+∑' n:ℕ,c (n+1)*z^(n+1):=by
   dsimp only [F];exact hs.tsum_eq_zero_add
  conv_lhs => rw [hshift]
  rw [hc0,pow_zero,mul_one,hF2,← tsum_mul_left]
  congr 1;congr 1;ext n;rw [pow_succ'];ring
 have hsq_id:∀ z ∈ Set.Ico (0:ℝ) (1/4),(1 - 2*z*F z)^2=1 - 4*z:=by
  intro z hz
  have hq:=hquad z hz
  nlinarith
 have hlt1:∀ z ∈ Set.Ico (0:ℝ) (1/4),0 < 1 - 2*z*F z:=by
  intro z hz
  by_cases hz0:z=0
  ·
   subst hz0;norm_num
  ·
   have hz_pos:0 < z:=lt_of_le_of_ne hz.1 (Ne.symm hz0)
   have hcontF:ContinuousOn F (Set.Icc 0 z):=by
    apply continuousOn_tsum (u:=fun n:ℕ => (4*z)^n)
    ·
     intro n;fun_prop
    ·
     exact summable_geometric_of_lt_one (by linarith [hz.1]) (by linarith [hz.2])
    ·
     intro n x hx
     rw [Real.norm_of_nonneg (mul_nonneg (hc_nn n) (pow_nonneg hx.1 n))]
     calc
      c n*x^n<=(4:ℝ)^n*z^n :=
        mul_le_mul (hc_le n) (pow_le_pow_left₀ hx.1 hx.2 n) (pow_nonneg hx.1 n) (by positivity)
      _=(4*z)^n:=(mul_pow 4 z n).symm
   have hcontG:ContinuousOn (fun x => 1 - 2*x*F x) (Set.Icc 0 z) :=
    continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).mul hcontF)
   by_contra hle;push Not at hle
   have h0mem:(0:ℝ) ∈ Set.Icc (1 - 2*z*F z) (1 - 2*0*F 0):=by
    simp only [Set.mem_Icc,mul_zero,zero_mul,sub_zero];exact ⟨hle,by norm_num⟩
   obtain ⟨x,hx,hx0⟩:=intermediate_value_Icc' hz.1 hcontG h0mem
   dsimp only at hx0
   have hx_mem:x ∈ Set.Ico (0:ℝ) (1/4):=⟨hx.1,lt_of_le_of_lt hx.2 hz.2⟩
   have hsqx:=hsq_id x hx_mem
   rw [hx0,zero_pow (by norm_num:2≠0)] at hsqx
   linarith [hx_mem.2]
 intro z hz
 refine ⟨hsum z hz,?_⟩
 have h12:1 - 2*z*F z=Real.sqrt (1 - 4*z):=by
  have hpos:=hlt1 z hz
  have hsq:=hsq_id z hz
  rw [← Real.sqrt_sq hpos.le,hsq]
 by_cases hz0:z=0
 ·
  subst hz0
  have:F 0=1:=by
   have hq:=hquad 0 hz;linarith
  dsimp only [F] at this;rw [this];norm_num
 ·
  have hz_pos:0 < z:=lt_of_le_of_ne hz.1 (Ne.symm hz0)
  have hden_pos:0 < 1+Real.sqrt (1 - 4*z):=by positivity
  have hmul:F z*(1+Real.sqrt (1 - 4*z))=2:=by
   have h14:0<=1 - 4*z:=by linarith [hz.2]
   have hsq_r:Real.sqrt (1 - 4*z)^2=1 - 4*z:=Real.sq_sqrt h14
   have h2z:2*z*F z=1 - Real.sqrt (1 - 4*z):=by linarith
   have hprod:2*z*(F z*(1+Real.sqrt (1 - 4*z)))=2*z*2:=by
    calc
     2*z*(F z*(1+Real.sqrt (1 - 4*z)))
      = (2*z*F z)*(1+Real.sqrt (1 - 4*z)):=by ring
     _=(1 - Real.sqrt (1 - 4*z))*(1+Real.sqrt (1 - 4*z)):=by rw [h2z]
     _=1 - Real.sqrt (1 - 4*z)^2:=by ring
     _=1 - (1 - 4*z):=by rw [hsq_r]
     _=2*z*2:=by ring
   exact mul_left_cancel₀ (by positivity:2*z≠0) hprod
  change F z=2/(1+Real.sqrt (1 - 4*z))
  rw [eq_div_iff hden_pos.ne']
  exact hmul
lemma catalan_deriv_tsum_eq {c:ℕ->ℝ}
  (hc0:c 0=1) (hc_nn:∀ n,0<=c n) (hc_le:∀ n,c n<=(4:ℝ)^n)
  (hc_conv:∀ n,c (n+1)=∑ k ∈ range (n+1),c k*c (n - k)) :
  ∀ z ∈ Set.Ioo (0:ℝ) (1/4),
   Summable (fun n:ℕ => ((n+1:ℕ):ℝ)*c (n+1)*z^n) ∧
   ∑' n:ℕ,((n+1:ℕ):ℝ)*c (n+1)*z^n =
    4/(Real.sqrt (1 - 4*z)*(1+Real.sqrt (1 - 4*z))^2):=by
 have ha_sum:∀ r:ℝ,0<=r->r < 1/4 →
   Summable (fun n:ℕ => (n:ℝ)*c n*r^(n - 1)):=by
  intro r hr0 hr1
  have hs:=(summable_pow_mul_geom_pred (by linarith:0<=4*r) (by linarith:4*r < 1) 1).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (hc_nn n)) (pow_nonneg hr0 _)) ?_ hs
  intro n
  cases n with
  | zero => simp
  | succ k =>
   simp only [Nat.add_sub_cancel,pow_one]
   calc
    ((k+1:ℕ):ℝ)*c (k+1)*r^k
     ≤ ((k+1:ℕ):ℝ)*(4:ℝ)^(k+1)*r^k:=by
      gcongr;exact hc_le _
    _=4*(((k+1:ℕ):ℝ)*(4*r)^k):=by rw [pow_succ',mul_pow];ring
 intro z hz
 have h14:0 < 1 - 4*z:=by linarith [hz.2]
 have hs_pos:0 < Real.sqrt (1 - 4*z):=Real.sqrt_pos.mpr h14
 have hden_pos:0 < 1+Real.sqrt (1 - 4*z):=by positivity
 have hf:HasDerivAt (fun x:ℝ => 2/(1+Real.sqrt (1 - 4*x)))
   (4/(Real.sqrt (1 - 4*z)*(1+Real.sqrt (1 - 4*z))^2)) z:=by
  have h1:HasDerivAt (fun x:ℝ => 1 - 4*x) (-4) z:=by
   have:=(hasDerivAt_const z (1:ℝ)).fun_sub ((hasDerivAt_id z).const_mul 4)
   exact this.congr_deriv (by ring)
  have h2:HasDerivAt (fun x:ℝ => Real.sqrt (1 - 4*x)) (-4/(2*Real.sqrt (1 - 4*z))) z :=
   h1.sqrt h14.ne'
  have h3:HasDerivAt (fun x:ℝ => 1+Real.sqrt (1 - 4*x)) (-4/(2*Real.sqrt (1 - 4*z))) z :=
   (hasDerivAt_const z (1:ℝ)).fun_add h2 |>.congr_deriv (by ring)
  refine ((hasDerivAt_const z (2:ℝ)).fun_div h3 hden_pos.ne').congr_deriv ?_
  field_simp [hs_pos.ne',hden_pos.ne'];ring
 have hd:=hasDerivAt_tsum_pow hc_nn ha_sum hz
  (fun x hx => (catalan_tsum_eq hc0 hc_nn hc_le hc_conv x ⟨hx.1.le,hx.2⟩).2) hf
 have hsum_n:Summable (fun n:ℕ => (n:ℝ)*c n*z^(n - 1)):=ha_sum z hz.1.le hz.2
 have hsum_succ:Summable (fun n:ℕ => ((n+1:ℕ):ℝ)*c (n+1)*z^n):=by
  have h:=(summable_nat_add_iff 1).mpr hsum_n
  simpa only [Nat.add_sub_cancel] using h
 refine ⟨hsum_succ,?_⟩
 rw [← hd,hsum_n.tsum_eq_zero_add]
 simp only [Nat.cast_zero,zero_mul,zero_add,Nat.add_sub_cancel]
lemma P_half_tsum_eq {ph:ℕ->ℝ}
  (hp_nn:∀ n,0<=ph n) (hp_le:∀ n,ph n<=(4:ℝ)^n)
  (hp_sq:∀ n,∑ k ∈ range (n+1),ph k*ph (n - k)=(4:ℝ)^n) :
  ∀ z ∈ Set.Ico (0:ℝ) (1/4),
   Summable (fun n:ℕ => ph n*z^n) ∧
   ∑' n:ℕ,ph n*z^n=1/Real.sqrt (1 - 4*z):=by
 intro z hz
 have h4z:4*z < 1:=by linarith [hz.2]
 have hs:Summable (fun n:ℕ => ph n*z^n):=by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hp_nn n) (pow_nonneg hz.1 n))
   (fun n => ?_) (summable_geometric_of_lt_one (by linarith [hz.1]) h4z)
  calc
   ph n*z^n<=(4:ℝ)^n*z^n:=mul_le_mul_of_nonneg_right (hp_le n) (pow_nonneg hz.1 n)
   _=(4*z)^n:=(mul_pow 4 z n).symm
 refine ⟨hs,?_⟩
 have hsn:Summable (fun n:ℕ => ‖ph n*z^n‖) :=
  hs.congr fun n => (Real.norm_of_nonneg (mul_nonneg (hp_nn n) (pow_nonneg hz.1 n))).symm
 have hprod:=tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsn hsn
 have hsq_val:(∑' n:ℕ,ph n*z^n)^2=(1 - 4*z)⁻¹:=by
  rw [sq,hprod]
  have heq:(fun n:ℕ => ∑ x ∈ HasAntidiagonal.antidiagonal n,ph x.1*z^x.1*(ph x.2*z^x.2)) =
    (fun n:ℕ => (4*z)^n):=by
   ext n
   rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
   calc
    ∑ k ∈ range (n+1),ph k*z^k*(ph (n - k)*z^(n - k))
     = ∑ k ∈ range (n+1),ph k*ph (n - k)*z^n:=by
      apply Finset.sum_congr rfl;intro k hk;rw [mem_range] at hk
      have:z^k*z^(n - k)=z^n:=by rw [← pow_add,show k+(n - k)=n by omega]
      calc
       ph k*z^k*(ph (n - k)*z^(n - k))
        = ph k*ph (n - k)*(z^k*z^(n - k)):=by ring
       _=ph k*ph (n - k)*z^n:=by rw [this]
    _=(∑ k ∈ range (n+1),ph k*ph (n - k))*z^n:=(Finset.sum_mul _ _ _).symm
    _=(4:ℝ)^n*z^n:=by rw [hp_sq n]
    _=(4*z)^n:=(mul_pow 4 z n).symm
  rw [heq,tsum_geometric_of_lt_one (by linarith [hz.1]) h4z]
 have hnn:0<=∑' n:ℕ,ph n*z^n :=
  tsum_nonneg fun n => mul_nonneg (hp_nn n) (pow_nonneg hz.1 n)
 have h14:0 < 1 - 4*z:=by linarith [hz.2]
 have hrhs_nn:0<=1/Real.sqrt (1 - 4*z):=by positivity
 have hrhs_sq:(1/Real.sqrt (1 - 4*z))^2=(1 - 4*z)⁻¹:=by
  rw [div_pow,one_pow,Real.sq_sqrt h14.le,one_div]
 nlinarith
lemma U1_tsum_eq {c ph u1:ℕ->ℝ}
  (hc0:c 0=1) (hc_nn:∀ n,0<=c n) (hc_le:∀ n,c n<=(4:ℝ)^n)
  (hc_conv:∀ n,c (n+1)=∑ k ∈ range (n+1),c k*c (n - k))
  (hp0:ph 0=1) (hp_nn:∀ n,0<=ph n) (hp_le:∀ n,ph n<=(4:ℝ)^n)
  (hp_sq:∀ n,∑ k ∈ range (n+1),ph k*ph (n - k)=(4:ℝ)^n)
  (hu1:∀ n,u1 n=∑ k ∈ range (n+1),(if k=0 then 0 else ph k)*(((n - k+1:ℕ):ℝ)*c (n - k+1))) :
  ∀ z ∈ Set.Ioo (0:ℝ) (1/4),
   Summable (fun n:ℕ => u1 n*z^n) ∧
   ∑' n:ℕ,u1 n*z^n =
    (1/Real.sqrt (1 - 4*z) - 1)*(4/(Real.sqrt (1 - 4*z)*(1+Real.sqrt (1 - 4*z))^2)):=by
 intro z hz
 obtain ⟨hs_ph,heq_ph⟩:=P_half_tsum_eq hp_nn hp_le hp_sq z ⟨hz.1.le,hz.2⟩
 obtain ⟨hs_dc,heq_dc⟩:=catalan_deriv_tsum_eq hc0 hc_nn hc_le hc_conv z hz
 let f:ℕ->ℝ:=fun k => (if k=0 then 0 else ph k)*z^k
 let g:ℕ->ℝ:=fun k => ((k+1:ℕ):ℝ)*c (k+1)*z^k
 have hf_nn:∀ k,0<=f k:=fun k => by
  dsimp only [f];split_ifs
  ·
   simp
  ·
   exact mul_nonneg (hp_nn k) (pow_nonneg hz.1.le k)
 have hg_nn:∀ k,0<=g k:=fun k => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc_nn _)) (pow_nonneg hz.1.le k)
 have hf_sum:Summable f:=by
  refine Summable.of_nonneg_of_le hf_nn (fun k => ?_) hs_ph
  dsimp only [f];split_ifs
  ·
   simp;exact mul_nonneg (hp_nn k) (pow_nonneg hz.1.le k)
  ·
   exact le_rfl
 have hf_eq:∑' k:ℕ,f k=1/Real.sqrt (1 - 4*z) - 1:=by
  have h1:=hs_ph.tsum_eq_zero_add
  have h2:=hf_sum.tsum_eq_zero_add
  have htail:(∑' k:ℕ,f (k+1))=∑' k:ℕ,ph (k+1)*z^(k+1):=by
   apply tsum_congr;intro k;simp [f]
  simp only [f,↓reduceIte,zero_mul,zero_add] at h2
  rw [hp0,pow_zero,mul_one] at h1
  linarith
 have hf_norm:Summable (fun k => ‖f k‖):=hf_sum.congr fun k => (Real.norm_of_nonneg (hf_nn k)).symm
 have hg_norm:Summable (fun k => ‖g k‖):=hs_dc.congr fun k => (Real.norm_of_nonneg (hg_nn k)).symm
 have hprod_sum:=summable_sum_mul_antidiagonal_of_summable_norm' hf_norm hf_sum hg_norm hs_dc
 have hprod_eq:=tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
 have hcongr:∀ n:ℕ,∑ x ∈ HasAntidiagonal.antidiagonal n,f x.1*g x.2=u1 n*z^n:=by
  intro n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,hu1 n,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro k hk;rw [mem_range] at hk
  have hpow:z^k*z^(n - k)=z^n:=by rw [← pow_add,show k+(n - k)=n by omega]
  dsimp only [f,g]
  calc
   (if k=0 then 0 else ph k)*z^k*(((n - k+1:ℕ):ℝ)*c (n - k+1)*z^(n - k))
    = (if k=0 then 0 else ph k)*(((n - k+1:ℕ):ℝ)*c (n - k+1))*(z^k*z^(n - k)):=by ring
   _=(if k=0 then 0 else ph k)*(((n - k+1:ℕ):ℝ)*c (n - k+1))*z^n:=by rw [hpow]
 refine ⟨hprod_sum.congr hcongr,?_⟩
 rw [← tsum_congr hcongr,← hprod_eq,hf_eq,heq_dc]
noncomputable def Qpoly:ℕ->Polynomial ℝ
 | 0 => 1
 | k+1 =>
  (1 - Polynomial.X)*(Qpoly k+Polynomial.X*Polynomial.derivative (Qpoly k)) +
  Polynomial.C ((2*(k:ℝ)+1)/2)*Polynomial.X*Qpoly k
lemma p_moment_Q_raw {c:ℕ->ℝ}
  (hc0:c 0=1) (hc_nn:∀ n,0<=c n) (hc_le:∀ n,c n<=(4:ℝ)^n)
  (hc_conv:∀ n,c (n+1)=∑ k ∈ range (n+1),c k*c (n - k)) :
  ∀ k:ℕ,∀ z ∈ Set.Ioo (0:ℝ) (1/4),
   Summable (fun s:ℕ => (s:ℝ)^(k+1)*(if s=0 then 0 else 2*c (s - 1))*z^s) ∧
   ∑' s:ℕ,(s:ℝ)^(k+1)*(if s=0 then 0 else 2*c (s - 1))*z^s =
    (Qpoly k).eval (4*z)*(2*z)/(Real.sqrt (1 - 4*z))^(2*k+1):=by
 let b:ℕ->ℝ:=fun s => if s=0 then 0 else 2*c (s - 1)
 have hb_nn:∀ s,0<=b s:=fun s => by dsimp only [b];split_ifs <;> [exact le_rfl;exact mul_nonneg (by norm_num) (hc_nn _)]
 have hb_le:∀ s,b s<=2*(4:ℝ)^s:=fun s => by
  dsimp only [b];split_ifs with hs
  ·
   positivity
  ·
   calc
    2*c (s - 1)<=2*(4:ℝ)^(s - 1):=mul_le_mul_of_nonneg_left (hc_le _) (by norm_num)
    _<=2*(4:ℝ)^s:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num:(1:ℝ)<=4) (Nat.sub_le s 1)) (by norm_num)
 have hdom:∀ (j:ℕ) (r:ℝ),0<=r->r < 1/4 →
   Summable (fun s:ℕ => (s:ℝ)*((s:ℝ)^j*b s)*r^(s - 1)):=by
  intro j r hr0 hr1
  have hs:=(summable_pow_mul_geom_pred (by linarith:0<=4*r) (by linarith:4*r < 1) (j+1)).mul_left 8
  refine Summable.of_nonneg_of_le (fun s => mul_nonneg (mul_nonneg (Nat.cast_nonneg s)
   (mul_nonneg (pow_nonneg (Nat.cast_nonneg s) j) (hb_nn s))) (pow_nonneg hr0 _)) ?_ hs
  intro s
  cases s with
  | zero => simp
  | succ m =>
   simp only [Nat.add_sub_cancel]
   calc
    ((m+1:ℕ):ℝ)*(((m+1:ℕ):ℝ)^j*b (m+1))*r^m
     ≤ ((m+1:ℕ):ℝ)*(((m+1:ℕ):ℝ)^j*(2*(4:ℝ)^(m+1)))*r^m:=by
      gcongr;exact hb_le _
    _=8*(((m+1:ℕ):ℝ)^(j+1)*(4*r)^m):=by rw [pow_succ',pow_succ',mul_pow];ring
 have hsum_k:∀ (j:ℕ) (z:ℝ),0<=z->z < 1/4 →
   Summable (fun s:ℕ => (s:ℝ)^j*b s*z^s):=by
  intro j z hz0 hz1
  have hs:=(summable_pow_mul_geom (by linarith:0<=4*z) (by linarith:4*z < 1) j).mul_left 2
  refine Summable.of_nonneg_of_le (fun s => mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg s) j) (hb_nn s))
   (pow_nonneg hz0 s)) ?_ hs
  intro s
  calc
   (s:ℝ)^j*b s*z^s<=(s:ℝ)^j*(2*(4:ℝ)^s)*z^s:=by gcongr;exact hb_le s
   _=2*((s:ℝ)^j*(4*z)^s):=by rw [mul_pow];ring
 have hbase_eq:∀ z ∈ Set.Ioo (0:ℝ) (1/4),∑' s:ℕ,b s*z^s=1 - Real.sqrt (1 - 4*z):=by
  intro z hz
  have hsum0:=hsum_k 0 z hz.1.le hz.2
  simp only [pow_zero,one_mul] at hsum0
  rw [hsum0.tsum_eq_zero_add]
  simp only [b,Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,zero_mul,zero_add,Nat.add_sub_cancel]
  have hpull:(∑' n:ℕ,2*c n*z^(n+1))=(2*z)*∑' n:ℕ,c n*z^n:=by
   rw [← tsum_mul_left];congr 1;ext n;rw [pow_succ'];ring
  rw [hpull,(catalan_tsum_eq hc0 hc_nn hc_le hc_conv z ⟨hz.1.le,hz.2⟩).2]
  have h14:0 < 1 - 4*z:=by linarith [hz.2]
  have hden:1+Real.sqrt (1 - 4*z)≠0:=by positivity
  field_simp [hden]
  have hsq:Real.sqrt (1 - 4*z)^2=1 - 4*z:=Real.sq_sqrt h14.le
  rw [show 1 - z*4=1 - 4*z by ring]
  linear_combination hsq
 intro k
 induction k with
 | zero =>
  intro z hz
  refine ⟨by simpa [b] using hsum_k 1 z hz.1.le hz.2,?_⟩
  have h14:0 < 1 - 4*z:=by linarith [hz.2]
  have hs_pos:0 < Real.sqrt (1 - 4*z):=Real.sqrt_pos.mpr h14
  have hf:HasDerivAt (fun x:ℝ => 1 - Real.sqrt (1 - 4*x)) (2/Real.sqrt (1 - 4*z)) z:=by
   have h1:HasDerivAt (fun x:ℝ => 1 - 4*x) (-4) z:=by
    exact ((hasDerivAt_const z (1:ℝ)).fun_sub ((hasDerivAt_id z).const_mul 4)).congr_deriv (by ring)
   have h2:=h1.sqrt h14.ne'
   exact ((hasDerivAt_const z (1:ℝ)).fun_sub h2).congr_deriv (by field_simp [hs_pos.ne'];ring)
  have hstep:=hasDerivAt_tsum_pow_mul hb_nn (fun r hr0 hr1 => by simpa using hdom 0 r hr0 hr1) hz hbase_eq hf
  simpa [b,Qpoly,pow_one,mul_div_assoc',mul_comm z 2] using hstep
 | succ k ih =>
  intro z hz
  refine ⟨by simpa [b] using hsum_k (k+2) z hz.1.le hz.2,?_⟩
  have h14:0 < 1 - 4*z:=by linarith [hz.2]
  have hs_pos:0 < Real.sqrt (1 - 4*z):=Real.sqrt_pos.mpr h14
  have hsq:Real.sqrt (1 - 4*z)^2=1 - 4*z:=Real.sq_sqrt h14.le
  have hf:HasDerivAt (fun x:ℝ => (Qpoly k).eval (4*x)*(2*x)/(Real.sqrt (1 - 4*x))^(2*k+1))
    ((Qpoly (k+1)).eval (4*z)*2/(Real.sqrt (1 - 4*z))^(2*(k+1)+1)) z:=by
   have h4:HasDerivAt (fun x:ℝ => 4*x) 4 z:=by simpa using (hasDerivAt_id z).const_mul 4
   have hQ:HasDerivAt (fun x:ℝ => (Qpoly k).eval (4*x)) ((Polynomial.derivative (Qpoly k)).eval (4*z)*4) z :=
    ((Qpoly k).hasDerivAt (4*z)).comp z h4
   have h2x:HasDerivAt (fun x:ℝ => 2*x) 2 z:=by simpa using (hasDerivAt_id z).const_mul 2
   have hnum:=hQ.fun_mul h2x
   have h14d:HasDerivAt (fun x:ℝ => 1 - 4*x) (-4) z :=
    ((hasDerivAt_const z (1:ℝ)).fun_sub ((hasDerivAt_id z).const_mul 4)).congr_deriv (by ring)
   have hsqd:HasDerivAt (fun x:ℝ => Real.sqrt (1 - 4*x)) (-2/Real.sqrt (1 - 4*z)) z :=
    (h14d.sqrt h14.ne').congr_deriv (by field_simp [hs_pos.ne'];ring)
   have hden:HasDerivAt (fun x:ℝ => (Real.sqrt (1 - 4*x))^(2*k+1))
     (((2*k+1:ℕ):ℝ)*(Real.sqrt (1 - 4*z))^(2*k)*(-2/Real.sqrt (1 - 4*z))) z:=by
    simpa [Function.comp_def,Nat.add_sub_cancel] using
     (hasDerivAt_pow (2*k+1) (Real.sqrt (1 - 4*z))).comp z hsqd
   have hden_ne:(Real.sqrt (1 - 4*z))^(2*k+1)≠0:=pow_ne_zero _ hs_pos.ne'
   refine (hnum.fun_div hden hden_ne).congr_deriv ?_
   simp only [Qpoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
    Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_C]
   set s:=Real.sqrt (1 - 4*z)
   have hs_ne:s≠0:=hs_pos.ne'
   have hs_pow:s^(2*(k+1)+1)=s^(2*k+1)*s^2:=by
    rw [← pow_add,show 2*(k+1)+1=2*k+1+2 by omega]
   have hs_pow2:s^(2*k+1)=s^(2*k)*s:=by rw [pow_succ]
   have hsq_s:1 - 4*z=s^2:=hsq.symm
   have hcast:((2*k+1:ℕ):ℝ)=2*(k:ℝ)+1:=by push_cast;ring
   rw [hcast,hs_pow,hs_pow2,hsq_s]
   have hsk_ne:s^(2*k)≠0:=pow_ne_zero _ hs_ne
   field_simp [hs_ne,hsk_ne]
   ring
  have hstep:=hasDerivAt_tsum_pow_mul (a:=fun s => (s:ℝ)^(k+1)*b s)
   (fun s => mul_nonneg (pow_nonneg (Nat.cast_nonneg s) _) (hb_nn s))
   (hdom (k+1)) hz (fun x hx => (ih x hx).2) hf
  have heq_sum:(∑' s:ℕ,(s:ℝ)^(k+1+1)*b s*z^s) =
    ∑' s:ℕ,(s:ℝ)*((s:ℝ)^(k+1)*b s)*z^s:=by
   congr 1;ext s;rw [pow_succ'];ring
  change ∑' s:ℕ,(s:ℝ)^(k+1+1)*b s*z^s=_
  rw [heq_sum,hstep];ring
noncomputable def pWeight (c:ℕ->ℝ) (t:ℝ) (s:ℕ):ℝ :=
 if s=0 then 0 else 2*c (s - 1)*(t*(2 - t)/4)^s/t
lemma pWeight_nonneg {c:ℕ->ℝ} (hc_nn:∀ n,0<=c n) {t:ℝ} (ht0:0 < t) (ht1:t < 1) (s:ℕ) :
  0<=pWeight c t s:=by
 unfold pWeight;split_ifs
 ·
  exact le_rfl
 ·
  have h2t:0 < 2 - t:=by linarith
  have hz:0<=t*(2 - t)/4:=by positivity
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hc_nn _)) (pow_nonneg hz s)) ht0.le
lemma z_mem_Ioo {t:ℝ} (ht0:0 < t) (ht1:t < 1) :
  t*(2 - t)/4 ∈ Set.Ioo (0:ℝ) (1/4):=by
 constructor
 ·
  have:0 < 2 - t:=by linarith
  positivity
 ·
  nlinarith [sq_pos_of_pos (show 0 < 1 - t by linarith)]
lemma sqrt_one_sub_four_z {t:ℝ} (ht1:t<=1) :
  Real.sqrt (1 - 4*(t*(2 - t)/4))=1 - t:=by
 rw [show 1 - 4*(t*(2 - t)/4)=(1 - t)^2 by ring,Real.sqrt_sq (by linarith)]
lemma pWeight_tsum_one {c:ℕ->ℝ}
  (hc0:c 0=1) (hc_nn:∀ n,0<=c n) (hc_le:∀ n,c n<=(4:ℝ)^n)
  (hc_conv:∀ n,c (n+1)=∑ k ∈ range (n+1),c k*c (n - k))
  {t:ℝ} (ht0:0 < t) (ht1:t < 1) :
  Summable (pWeight c t)∧∑' s:ℕ,pWeight c t s=1:=by
 set z:=t*(2 - t)/4
 have hz:=z_mem_Ioo ht0 ht1
 obtain ⟨hsum_c,heq_c⟩:=catalan_tsum_eq hc0 hc_nn hc_le hc_conv z ⟨hz.1.le,hz.2⟩
 have hsum_p:Summable (pWeight c t):=by
  rw [← summable_nat_add_iff 1]
  have h:=hsum_c.mul_left (2*z/t)
  refine h.congr fun n => ?_
  unfold pWeight;simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,Nat.add_sub_cancel]
  rw [pow_succ'];ring
 refine ⟨hsum_p,?_⟩
 rw [hsum_p.tsum_eq_zero_add]
 have h0:pWeight c t 0=0:=by simp [pWeight]
 rw [h0,zero_add]
 have hpull:(∑' n:ℕ,pWeight c t (n+1))=(2*z/t)*∑' n:ℕ,c n*z^n:=by
  rw [← tsum_mul_left];congr 1;ext n
  unfold pWeight;simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,Nat.add_sub_cancel]
  rw [pow_succ'];ring
 rw [hpull,heq_c,sqrt_one_sub_four_z ht1.le]
 dsimp only [z]
 have h1t_eq:1+(1 - t)=2 - t:=by ring
 rw [h1t_eq]
 have h2t:2 - t≠0:=by linarith
 have ht_ne:t≠0:=ht0.ne'
 field_simp;norm_num
lemma pWeight_moment_Q {c:ℕ->ℝ}
  (hc0:c 0=1) (hc_nn:∀ n,0<=c n) (hc_le:∀ n,c n<=(4:ℝ)^n)
  (hc_conv:∀ n,c (n+1)=∑ k ∈ range (n+1),c k*c (n - k))
  (k:ℕ) {t:ℝ} (ht0:0 < t) (ht1:t < 1) :
  Summable (fun s:ℕ => (s:ℝ)^(k+1)*pWeight c t s) ∧
  ∑' s:ℕ,(s:ℝ)^(k+1)*pWeight c t s =
   (Qpoly k).eval (1 - (1 - t)^2)*((2 - t)/2)/(1 - t)^(2*k+1):=by
 set z:=t*(2 - t)/4
 have hz:=z_mem_Ioo ht0 ht1
 obtain ⟨hs,heq⟩:=p_moment_Q_raw hc0 hc_nn hc_le hc_conv k z hz
 have hcongr:∀ s:ℕ,(s:ℝ)^(k+1)*pWeight c t s =
   t⁻¹*((s:ℝ)^(k+1)*(if s=0 then 0 else 2*c (s - 1))*z^s):=fun s => by
  unfold pWeight;split_ifs <;> [simp;ring]
 refine ⟨(hs.mul_left t⁻¹).congr (fun s => (hcongr s).symm),?_⟩
 rw [tsum_congr hcongr,tsum_mul_left,heq,sqrt_one_sub_four_z ht1.le,
  show 4*z=1 - (1 - t)^2 by dsimp only [z];ring]
 dsimp only [z]
 have h1t:1 - t≠0:=by linarith
 field_simp [ht0.ne',h1t];ring
lemma pWeight_moment_1 {c:ℕ->ℝ}
  (hc0:c 0=1) (hc_nn:∀ n,0<=c n) (hc_le:∀ n,c n<=(4:ℝ)^n)
  (hc_conv:∀ n,c (n+1)=∑ k ∈ range (n+1),c k*c (n - k))
  {t:ℝ} (ht0:0 < t) (ht1:t < 1) :
  ∑' s:ℕ,(s:ℝ)*pWeight c t s=(1+(1 - t))/(2*(1 - t)):=by
 have h:=(pWeight_moment_Q hc0 hc_nn hc_le hc_conv 0 ht0 ht1).2
 simp only [pow_one,Qpoly,Polynomial.eval_one,mul_zero,zero_add] at h
 have h1t:1 - t≠0:=by linarith
 rw [h];field_simp;ring
lemma pWeight_moment_2 {c:ℕ->ℝ}
  (hc0:c 0=1) (hc_nn:∀ n,0<=c n) (hc_le:∀ n,c n<=(4:ℝ)^n)
  (hc_conv:∀ n,c (n+1)=∑ k ∈ range (n+1),c k*c (n - k))
  {t:ℝ} (ht0:0 < t) (ht1:t < 1) :
  ∑' s:ℕ,(s:ℝ)^2*pWeight c t s =
   (1+(1 - t))*(1+(1 - t)^2)/(4*(1 - t)^3):=by
 have h:=(pWeight_moment_Q hc0 hc_nn hc_le hc_conv 1 ht0 ht1).2
 simp only [Qpoly,Polynomial.derivative_one,mul_zero,add_zero,mul_one,
  Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,
  Polynomial.eval_mul,Polynomial.eval_C,Nat.cast_zero,zero_add] at h
 have h1t:1 - t≠0:=by linarith
 rw [h];field_simp;ring
lemma pWeight_moment_Astar {c ph u1:ℕ->ℝ}
  (hc0:c 0=1) (hc_nn:∀ n,0<=c n) (hc_le:∀ n,c n<=(4:ℝ)^n)
  (hc_pos:∀ n,0 < c n)
  (hc_conv:∀ n,c (n+1)=∑ k ∈ range (n+1),c k*c (n - k))
  (hp0:ph 0=1) (hp_nn:∀ n,0<=ph n) (hp_le:∀ n,ph n<=(4:ℝ)^n)
  (hp_sq:∀ n,∑ k ∈ range (n+1),ph k*ph (n - k)=(4:ℝ)^n)
  (hu1:∀ n,u1 n=∑ k ∈ range (n+1),(if k=0 then 0 else ph k)*(((n - k+1:ℕ):ℝ)*c (n - k+1)))
  {t:ℝ} (ht0:0 < t) (ht1:t < 1) :
  let Astar:ℕ->ℝ:=fun s => if s<=1 then 0 else ((s:ℝ) - 1)+u1 (s - 2)/c (s - 1)
  Summable (fun s:ℕ => Astar s*pWeight c t s) ∧
  ∑' s:ℕ,Astar s*pWeight c t s=(1 - (1 - t))/(2*(1 - t)^2):=by
 intro Astar
 set z:=t*(2 - t)/4
 set d:=1 - t
 have hz:=z_mem_Ioo ht0 ht1
 have hd_pos:0 < d:=by dsimp only [d];linarith
 have h1d_pos:0 < 1+d:=by linarith
 obtain ⟨hs_p,heq_p⟩:=pWeight_tsum_one hc0 hc_nn hc_le hc_conv ht0 ht1
 obtain ⟨hs_s,_⟩:=pWeight_moment_Q hc0 hc_nn hc_le hc_conv 0 ht0 ht1
 have hs_s1:Summable (fun s:ℕ => (s:ℝ)*pWeight c t s):=by simpa using hs_s
 have heq_s:=pWeight_moment_1 hc0 hc_nn hc_le hc_conv ht0 ht1
 obtain ⟨hs_u1,heq_u1⟩:=U1_tsum_eq hc0 hc_nn hc_le hc_conv hp0 hp_nn hp_le hp_sq hu1 z hz
 let f1:ℕ->ℝ:=fun s => if s=0 then 0 else ((s:ℝ) - 1)*pWeight c t s
 let f2:ℕ->ℝ:=fun s => if s<=1 then 0 else (u1 (s - 2)/c (s - 1))*pWeight c t s
 have hsplit:∀ s:ℕ,Astar s*pWeight c t s=f1 s+f2 s:=fun s => by
  dsimp only [Astar,f1,f2]
  rcases s with _ | _ | k
  ·
   simp [pWeight]
  ·
   simp
  ·
   simp only [show ¬ (k+1+1<=1) by omega,↓reduceIte,Nat.add_eq_zero_iff,one_ne_zero,and_false]
   ring
 have hf1_eq:∀ s:ℕ,f1 s=(s:ℝ)*pWeight c t s - pWeight c t s:=fun s => by
  dsimp only [f1];cases s with
  | zero => simp [pWeight]
  | succ k => simp only [Nat.succ_ne_zero,↓reduceIte];ring
 have hf1_sum:Summable f1:=(hs_s1.sub hs_p).congr (fun s => (hf1_eq s).symm)
 have hf1_val:∑' s:ℕ,f1 s=(1 - d)/(2*d):=by
  rw [tsum_congr hf1_eq,hs_s1.tsum_sub hs_p,heq_s,heq_p]
  change (1+d)/(2*d) - 1=(1 - d)/(2*d)
  field_simp [hd_pos.ne'];ring
 have hf2_shift:∀ k:ℕ,f2 (k+2)=(2*z^2/t)*(u1 k*z^k):=fun k => by
  dsimp only [f2]
  simp only [show ¬ (k+2<=1) by omega,↓reduceIte,Nat.add_sub_cancel]
  unfold pWeight
  simp only [show k+2≠0 by omega,↓reduceIte,show k+2 - 1=k+1 by omega]
  have hc_ne:c (k+1)≠0:=(hc_pos _).ne'
  have hpow:z^(k+2)=z^2*z^k:=by rw [← pow_add,add_comm]
  change (u1 k/c (k+1))*(2*c (k+1)*z^(k+2)/t)=_
  rw [hpow];field_simp [hc_ne,ht0.ne']
 have hf2_sum:Summable f2:=by
  rw [← summable_nat_add_iff 2]
  exact (hs_u1.mul_left (2*z^2/t)).congr (fun k => (hf2_shift k).symm)
 have hf2_val:∑' s:ℕ,f2 s=(1 - d)^2/(2*d^2):=by
  rw [hf2_sum.tsum_eq_zero_add,((summable_nat_add_iff 1).mpr hf2_sum).tsum_eq_zero_add]
  have h0:f2 0=0:=by simp [f2]
  have h1:f2 1=0:=by simp [f2]
  rw [h0,h1,zero_add,zero_add]
  have hcongr:(∑' k:ℕ,f2 (k+1+1))=(2*z^2/t)*∑' k:ℕ,u1 k*z^k:=by
   rw [← tsum_mul_left];congr 1;ext k;exact hf2_shift k
  rw [hcongr,heq_u1,sqrt_one_sub_four_z ht1.le]
  have ht_eq:t=1 - d:=by dsimp only [d];ring
  have hz_eq:z=(1 - d^2)/4:=by dsimp only [z,d];ring
  change (2*z^2/t)*((1/d - 1)*(4/(d*(1+d)^2)))=_
  rw [hz_eq,ht_eq]
  have h1d_ne:1 - d≠0:=by linarith
  field_simp [hd_pos.ne',h1d_pos.ne',h1d_ne]
  ring
 refine ⟨(hf1_sum.add hf2_sum).congr (fun s => (hsplit s).symm),?_⟩
 rw [tsum_congr hsplit,hf1_sum.tsum_add hf2_sum,hf1_val,hf2_val]
 field_simp [hd_pos.ne'];ring
lemma pWeight_u_moment_le {c:ℕ->ℝ}
  (hc0:c 0=1) (hc_nn:∀ n,0<=c n) (hc_le:∀ n,c n<=(4:ℝ)^n)
  (hc_conv:∀ n,c (n+1)=∑ k ∈ range (n+1),c k*c (n - k))
  (k:ℕ) (hk:1<=k) :
  ∃ C_k:ℝ,0 < C_k∧∀ t ∈ Set.Ioo (0:ℝ) 1,
   Summable (fun s:ℕ => ((s:ℝ)*(1 - t)^2)^k*pWeight c t s) ∧
   ∑' s:ℕ,((s:ℝ)*(1 - t)^2)^k*pWeight c t s<=C_k*(1 - t):=by
 let P:=Qpoly (k - 1)
 let B:ℝ:=1+∑ i ∈ range (P.natDegree+1),|P.coeff i|
 refine ⟨B,by positivity,?_⟩
 intro t ht
 obtain ⟨hs,heq⟩:=pWeight_moment_Q hc0 hc_nn hc_le hc_conv (k - 1) ht.1 ht.2
 have hk_eq:k - 1+1=k:=by omega
 rw [hk_eq] at hs heq
 have hcongr:∀ s:ℕ,((s:ℝ)*(1 - t)^2)^k*pWeight c t s =
   ((1 - t)^(2*k))*((s:ℝ)^k*pWeight c t s):=fun s => by
  rw [mul_pow,← pow_mul];ring
 refine ⟨(hs.mul_left _).congr (fun s => (hcongr s).symm),?_⟩
 rw [tsum_congr hcongr,tsum_mul_left,heq]
 set d:=1 - t
 have hd_pos:0 < d:=by dsimp only [d];linarith [ht.2]
 have hd_lt1:d < 1:=by dsimp only [d];linarith [ht.1]
 have hw0:0<=1 - d^2:=by nlinarith
 have hw1:1 - d^2<=1:=by nlinarith
 have hP_le:P.eval (1 - d^2)<=B:=by
  rw [Polynomial.eval_eq_sum_range]
  have h1:∑ i ∈ range (P.natDegree+1),P.coeff i*(1 - d^2)^i ≤
    ∑ i ∈ range (P.natDegree+1),|P.coeff i| := by
   apply Finset.sum_le_sum;intro i _
   calc
    P.coeff i*(1 - d^2)^i ≤ |P.coeff i*(1 - d^2)^i| := le_abs_self _
    _ = |P.coeff i| * (1 - d^2)^i:=by rw [abs_mul,abs_of_nonneg (pow_nonneg hw0 i)]
    _ ≤ |P.coeff i| * 1:=mul_le_mul_of_nonneg_left (pow_le_one₀ hw0 hw1) (abs_nonneg _)
    _ = |P.coeff i| := mul_one _
  dsimp only [B];linarith
 have h2t_le:(2 - t)/2<=1:=by linarith [ht.1]
 have hpow_rat:d^(2*k)/d^(2*(k - 1)+1)=d:=by
  have hexp:2*k=(2*(k - 1)+1)+1:=by omega
  rw [hexp,pow_succ,mul_div_cancel_left₀ _ (pow_ne_zero _ hd_pos.ne')]
 have hP_nn:0<=P.eval (1 - d^2)*((2 - t)/2)/d^(2*(k - 1)+1):=by
  rw [← heq]
  exact tsum_nonneg fun s => mul_nonneg (pow_nonneg (Nat.cast_nonneg s) k) (pWeight_nonneg hc_nn ht.1 ht.2 s)
 have hP_nn':0<=P.eval (1 - d^2):=by
  by_contra hlt;push Not at hlt
  have hneg:P.eval (1 - d^2)*((2 - t)/2)/d^(2*(k - 1)+1) < 0 :=
   div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlt (by linarith [ht.2])) (pow_pos hd_pos _)
  linarith
 change d^(2*k)*(P.eval (1 - d^2)*((2 - t)/2)/d^(2*(k - 1)+1))<=B*d
 calc
  d^(2*k)*(P.eval (1 - d^2)*((2 - t)/2)/d^(2*(k - 1)+1))
   = (P.eval (1 - d^2)*((2 - t)/2))*(d^(2*k)/d^(2*(k - 1)+1)):=by ring
  _=(P.eval (1 - d^2)*((2 - t)/2))*d:=by rw [hpow_rat]
  _<=(B*1)*d :=
    mul_le_mul_of_nonneg_right (mul_le_mul hP_le h2t_le (by linarith [ht.2]) (by positivity)) hd_pos.le
  _=B*d:=by ring
private noncomputable def Epoly:ℕ->Polynomial ℝ
 | 0 => 1
 | m+1 => Polynomial.X*(Polynomial.derivative (Epoly m)*(1 - Polynomial.X) +
   Polynomial.C ((m+1:ℕ):ℝ)*Epoly m)
lemma geom_moment_le (k:ℕ) :
  ∃ G_k:ℝ,0 < G_k∧∀ w:ℝ,0<=w->w < 1 →
   Summable (fun r:ℕ => ((r:ℝ)+3)^k*w^r) ∧
   ∑' r:ℕ,((r:ℝ)+3)^k*w^r<=G_k/(1 - w)^(k+1):=by
 suffices hpow:∀ j:ℕ,∃ C_j:ℝ,0 < C_j∧∀ w:ℝ,0<=w->w < 1 →
   Summable (fun r:ℕ => (r:ℝ)^j*w^r) ∧
   ∑' r:ℕ,(r:ℝ)^j*w^r<=C_j/(1 - w)^(j+1) by
  choose C hC_pos hC_bd using hpow
  refine ⟨(2:ℝ)^k*(C k+(3:ℝ)^k*C 0),by have:=hC_pos k;have:=hC_pos 0;positivity,?_⟩
  intro w hw0 hw1
  have h1w:0 < 1 - w:=by linarith
  have h1w_le:1 - w<=1:=by linarith
  have hs_k:=(hC_bd k w hw0 hw1).1
  have hs_0:=(hC_bd 0 w hw0 hw1).1
  have hdom:∀ r:ℕ,((r:ℝ)+3)^k*w^r ≤
    (2:ℝ)^k*((r:ℝ)^k*w^r)+(2:ℝ)^k*(3:ℝ)^k*((r:ℝ)^0*w^r):=fun r => by
   have hab:((r:ℝ)+3)^k<=(2:ℝ)^k*((r:ℝ)^k+(3:ℝ)^k):=by
    rcases le_total (r:ℝ) 3 with hle | hge
    ·
     calc
      ((r:ℝ)+3)^k<=(2*(3:ℝ))^k:=pow_le_pow_left₀ (by positivity) (by linarith) k
      _=(2:ℝ)^k*(3:ℝ)^k:=mul_pow 2 3 k
      _<=(2:ℝ)^k*((r:ℝ)^k+(3:ℝ)^k) :=
        mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) r) k]) (by positivity)
    ·
     calc
      ((r:ℝ)+3)^k<=(2*(r:ℝ))^k:=pow_le_pow_left₀ (by positivity) (by linarith) k
      _=(2:ℝ)^k*(r:ℝ)^k:=mul_pow 2 (r:ℝ) k
      _<=(2:ℝ)^k*((r:ℝ)^k+(3:ℝ)^k) :=
        mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (by norm_num:(0:ℝ)<=3) k]) (by positivity)
   have:=mul_le_mul_of_nonneg_right hab (pow_nonneg hw0 r)
   simp only [pow_zero,one_mul]
   linarith
  have hsum_rhs:=(hs_k.mul_left ((2:ℝ)^k)).add (hs_0.mul_left ((2:ℝ)^k*(3:ℝ)^k))
  have hsum_lhs:Summable (fun r:ℕ => ((r:ℝ)+3)^k*w^r) :=
   Summable.of_nonneg_of_le (fun r => mul_nonneg (by positivity) (pow_nonneg hw0 r)) hdom hsum_rhs
  refine ⟨hsum_lhs,?_⟩
  have hts:=hsum_lhs.tsum_le_tsum hdom hsum_rhs
  rw [(hs_k.mul_left _).tsum_add (hs_0.mul_left _),tsum_mul_left,tsum_mul_left] at hts
  have h1:=(hC_bd k w hw0 hw1).2
  have h0:=(hC_bd 0 w hw0 hw1).2
  have hpow_le:(1 - w)^(k+1)<=(1 - w)^1:=by
   rw [pow_one]
   exact pow_le_of_le_one h1w.le h1w_le (by omega)
  have h0':C 0/(1 - w)^(0+1)<=C 0/(1 - w)^(k+1) :=
   div_le_div_of_nonneg_left (hC_pos 0).le (pow_pos h1w _) hpow_le
  calc
   ∑' r:ℕ,((r:ℝ)+3)^k*w^r
    ≤ (2:ℝ)^k*(C k/(1 - w)^(k+1)) +
      (2:ℝ)^k*(3:ℝ)^k*(C 0/(1 - w)^(k+1)):=by
     have ha:=mul_le_mul_of_nonneg_left h1 (by positivity:(0:ℝ)<=(2:ℝ)^k)
     have hb:=mul_le_mul_of_nonneg_left (h0.trans h0') (by positivity:(0:ℝ)<=(2:ℝ)^k*(3:ℝ)^k)
     linarith
   _=(2:ℝ)^k*(C k+(3:ℝ)^k*C 0)/(1 - w)^(k+1):=by ring
 have hE_eq:∀ j:ℕ,∀ w ∈ Set.Ioo (0:ℝ) 1,
   ∑' r:ℕ,(r:ℝ)^j*w^r=(Epoly j).eval w/(1 - w)^(j+1):=by
  intro j
  induction j with
  | zero =>
   intro w hw
   simp only [Epoly,pow_zero,one_mul,Polynomial.eval_one,zero_add,pow_one]
   rw [tsum_geometric_of_lt_one hw.1.le hw.2,one_div]
  | succ j ih =>
   intro w hw
   have h1w:1 - w≠0:=by linarith [hw.2]
   have hf:HasDerivAt (fun x:ℝ => (Epoly j).eval x/(1 - x)^(j+1))
     (((Polynomial.derivative (Epoly j)).eval w*(1 - w)+((j+1:ℕ):ℝ)*(Epoly j).eval w)/(1 - w)^(j+2)) w:=by
    have h1:=(Epoly j).hasDerivAt w
    have h2:HasDerivAt (fun x:ℝ => (1 - x)^(j+1)) (-((j+1:ℕ):ℝ)*(1 - w)^j) w:=by
     have hs:HasDerivAt (fun x:ℝ => 1 - x) (-1) w:=by
      simpa using (hasDerivAt_const w (1:ℝ)).fun_sub (hasDerivAt_id w)
     exact ((hasDerivAt_pow (j+1) (1 - w)).comp w hs).congr_deriv (by simp;ring)
    refine (h1.fun_div h2 (pow_ne_zero _ h1w)).congr_deriv ?_
    have hp1:((1 - w)^(j+1))^2=(1 - w)^(j+2)*(1 - w)^j:=by
     rw [sq,← pow_add,← pow_add];congr 1;omega
    have hp2:(1 - w)^(j+1)=(1 - w)^j*(1 - w):=by rw [pow_succ]
    rw [hp1,hp2]
    field_simp [h1w,pow_ne_zero j h1w]
    ring
   have hstep:=hasDerivAt_tsum_pow_mul (a:=fun r:ℕ => (r:ℝ)^j) (R:=1)
    (fun r => pow_nonneg (Nat.cast_nonneg r) j)
    (fun r hr0 hr1 => by
     have:=summable_pow_mul_geom_pred hr0 hr1 (j+1)
     refine this.congr fun n => ?_;rw [pow_succ'])
    hw ih hf
   have heq_sum:(∑' r:ℕ,(r:ℝ)^(j+1)*w^r)=∑' r:ℕ,(r:ℝ)*(r:ℝ)^j*w^r:=by
    congr 1;ext r;rw [pow_succ']
   rw [heq_sum,hstep]
   simp only [Epoly,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_add,
    Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_C]
   ring
 intro j
 let B:ℝ:=1+∑ i ∈ range ((Epoly j).natDegree+1),|(Epoly j).coeff i|
 refine ⟨B,by positivity,?_⟩
 intro w hw0 hw1
 refine ⟨summable_pow_mul_geom hw0 hw1 j,?_⟩
 by_cases hwz:w=0
 ·
  subst hwz
  have hval:∑' r:ℕ,(r:ℝ)^j*(0:ℝ)^r=(0:ℝ)^j:=by
   rw [(summable_pow_mul_geom le_rfl (by norm_num) j).tsum_eq_zero_add]
   have htail:(∑' r:ℕ,((r+1:ℕ):ℝ)^j*(0:ℝ)^(r+1))=0:=by
    simp [zero_pow (Nat.succ_ne_zero _)]
   rw [htail,pow_zero,mul_one,add_zero,Nat.cast_zero]
  rw [hval,sub_zero,one_pow,div_one]
  have h01:(0:ℝ)^j<=1:=by cases j <;> simp
  dsimp only [B];linarith [Finset.sum_nonneg (s:=range ((Epoly j).natDegree+1)) (f:=fun i => |(Epoly j).coeff i|) (fun _ _ => abs_nonneg _)]
 ·
  have hw_pos:0 < w:=lt_of_le_of_ne hw0 (Ne.symm hwz)
  rw [hE_eq j w ⟨hw_pos,hw1⟩]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (by linarith) _)
  rw [Polynomial.eval_eq_sum_range]
  have h1:∑ i ∈ range ((Epoly j).natDegree+1),(Epoly j).coeff i*w^i ≤
    ∑ i ∈ range ((Epoly j).natDegree+1),|(Epoly j).coeff i| := by
   apply Finset.sum_le_sum;intro i _
   calc
    (Epoly j).coeff i*w^i ≤ |(Epoly j).coeff i*w^i| := le_abs_self _
    _ = |(Epoly j).coeff i| * w^i:=by rw [abs_mul,abs_of_nonneg (pow_nonneg hw0 i)]
    _ ≤ |(Epoly j).coeff i| * 1:=mul_le_mul_of_nonneg_left (pow_le_one₀ hw0 hw1.le) (abs_nonneg _)
    _ = |(Epoly j).coeff i| := mul_one _
  dsimp only [B];linarith
lemma markov_tail_10 {u X:ℝ} (hX:0 < X) (hu:X^((1:ℝ)/10) < u) :
  1<=u^10/X:=by
 have hu0:0<=u:=le_trans (Real.rpow_nonneg hX.le _) hu.le
 rw [one_le_div hX]
 have h1:=pow_le_pow_left₀ (Real.rpow_nonneg hX.le _) hu.le 10
 rw [← Real.rpow_natCast,← Real.rpow_mul hX.le] at h1
 norm_num at h1
 exact h1
lemma markov_tail_20 {u X:ℝ} (hX:0 < X) (hu:X^((1:ℝ)/10) < u) :
  1<=u^20/X^2:=by
 have h10:=markov_tail_10 hX hu
 have hsq:(1:ℝ)^2<=(u^10/X)^2:=pow_le_pow_left₀ (by norm_num) h10 2
 rw [div_pow,← pow_mul] at hsq
 simpa using hsq
end S4
namespace S5
open Finset Filter Real
theorem bulk_upper_abstract
  {bR:ℕ->ℕ->ℝ} {Wfun Xfun deltaFun:ℝ->ℝ->ℝ}
  {η C1 C_tail c0:ℝ} {K X0:ℝ} {Y:ℕ}
  (hη0:0 < η) (hη1:η < 1/4) (hC1:0 < C1) (hCtail:0 < C_tail)
  (hc0_pos:0 < c0) (_hc0_le:c0<=1/2)
  (hY:1<=Y) (hK_pos:0 < K) (hKX0:X0<=K)
  (hK_M:4*(2*C1+C_tail+1)/(c0*K)<=η)
  (hb_nn:∀ m y,0<=bR m y)
  (hW_pos:∀ m y:ℕ,1<=m->1<=y->0 < Wfun m y)
  (hδ_pos:∀ m y:ℕ,1<=m->1<=y->0 < deltaFun m y)
  (hX_pos_imp_m:∀ m y:ℕ,Y<=y->c0*K<=Xfun m y->2<=m)
  (hsplit:∀ m y:ℕ,2<=m →
   bR m y=(∑ s ∈ Icc 1 (m/2),2*(y:ℝ)*bR (s - 1) (y+1)*bR (m - s) (y+1)) +
    (if Odd m then (y:ℝ)*(bR (m/2) (y+1))^2 else 0))
  (hstep_X:∀ m y s:ℕ,2<=m->1<=y->1<=s->s<=m/2 →
   c0*Xfun m y<=Xfun (m - s:ℕ) (y+1:ℕ) ∧
   Xfun (m - s:ℕ) (y+1:ℕ)<=Xfun m y - (s:ℝ)*(deltaFun m y)^2)
  (hboundary:∀ m y:ℕ,Y<=y->c0*K<=Xfun m y->Xfun m y<=K →
   bR m y/Wfun m y<=1+η)
  (hlocal:∀ m y:ℕ,2<=m->Y<=y->X0<=Xfun m y →
   ∃ S:Finset ℕ,S ⊆ Icc 1 (m/2) ∧
    (∑ s ∈ S,2*(y:ℝ)*bR (s - 1) (y+1)*Wfun (m - s:ℕ) (y+1:ℕ)/Wfun m y) ≤
     1+C1*deltaFun m y/(Xfun m y)^2 ∧
    (1/4:ℝ)*deltaFun m y ≤
     ∑ s ∈ S,(2*(y:ℝ)*bR (s - 1) (y+1)*Wfun (m - s:ℕ) (y+1:ℕ)/Wfun m y) *
      ((s:ℝ)*(deltaFun m y)^2) ∧
    ((∀ k y':ℕ,k < m->Y<=y'->c0*K<=Xfun k y'->bR k y'<=2*Wfun k y') →
     ((∑ s ∈ (Icc 1 (m/2)) \ S,2*(y:ℝ)*bR (s - 1) (y+1)*bR (m - s) (y+1)) +
      (if Odd m then (y:ℝ)*(bR (m/2) (y+1))^2 else 0))/Wfun m y ≤
      C_tail*deltaFun m y/(Xfun m y)^2)) :
  ∀ m y:ℕ,Y<=y->c0*K<=Xfun m y →
   bR m y/Wfun m y<=1+2*η:=by
 let M:ℝ:=4*(2*C1+C_tail+1)
 let g:ℝ->ℝ:=fun X => η+M*((c0*K)⁻¹ - X⁻¹)
 have hg_le:∀ X:ℝ,c0*K<=X->g X<=2*η:=fun X hX => by
  dsimp only [g,M]
  have hX_pos:0 < X:=lt_of_lt_of_le (mul_pos hc0_pos hK_pos) hX
  have hinv_nn:0<=X⁻¹:=inv_nonneg.mpr hX_pos.le
  have h1:4*(2*C1+C_tail+1)*((c0*K)⁻¹ - X⁻¹)<=4*(2*C1+C_tail+1)*(c0*K)⁻¹ :=
   mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [← div_eq_mul_inv] at h1
  linarith
 have hg_ge:∀ X:ℝ,c0*K<=X->η<=g X:=fun X hX => by
  dsimp only [g,M]
  have hinv:X⁻¹<=(c0*K)⁻¹:=inv_anti₀ (mul_pos hc0_pos hK_pos) hX
  have:0<=4*(2*C1+C_tail+1)*((c0*K)⁻¹ - X⁻¹):=mul_nonneg (by positivity) (by linarith)
  linarith
 suffices hmain:∀ m:ℕ,∀ y:ℕ,Y<=y->c0*K<=Xfun m y →
   bR m y/Wfun m y<=1+g (Xfun m y) by
  intro m y hy hX
  exact (hmain m y hy hX).trans (by linarith [hg_le (Xfun m y) hX])
 intro m
 induction m using Nat.strong_induction_on with
 | h m ih =>
  intro y hy hX
  by_cases hXK:Xfun m y<=K
  ·
   exact (hboundary m y hy hX hXK).trans (by linarith [hg_ge (Xfun m y) hX])
  ·
   push Not at hXK
   have hm2:2<=m:=hX_pos_imp_m m y hy hX
   have hy1:1<=y:=le_trans hY hy
   have hX_pos:0 < Xfun m y:=lt_trans hK_pos hXK
   have hW_p:0 < Wfun m y:=hW_pos m y (by omega) hy1
   have hδ_p:0 < deltaFun m y:=hδ_pos m y (by omega) hy1
   obtain ⟨S,hS_sub,hloc1,hloc2,htail_fn⟩:=hlocal m y hm2 hy (hKX0.trans hXK.le)
   have hih_2:∀ k y':ℕ,k < m->Y<=y'->c0*K<=Xfun k y'->bR k y'<=2*Wfun k y':=by
    intro k y' hk hy' hXk
    have hk2:2<=k:=hX_pos_imp_m k y' hy' hXk
    have hWk:0 < Wfun k y':=hW_pos k y' (by omega) (le_trans hY hy')
    have h1:bR k y'/Wfun k y'<=1+2*η:=(ih k hk y' hy' hXk).trans (by linarith [hg_le (Xfun k y') hXk])
    have h2:bR k y'<=(1+2*η)*Wfun k y':=(div_le_iff₀ hWk).mp h1
    nlinarith
   have htail:=htail_fn hih_2
   have hsplit_eq:bR m y/Wfun m y =
     (∑ s ∈ S,(2*(y:ℝ)*bR (s - 1) (y+1)*Wfun (m - s:ℕ) (y+1:ℕ)/Wfun m y) *
      (bR (m - s) (y+1)/Wfun (m - s:ℕ) (y+1:ℕ))) +
     ((∑ s ∈ (Icc 1 (m/2)) \ S,2*(y:ℝ)*bR (s - 1) (y+1)*bR (m - s) (y+1)) +
      (if Odd m then (y:ℝ)*(bR (m/2) (y+1))^2 else 0))/Wfun m y:=by
    have hS_div:(∑ s ∈ S,2*(y:ℝ)*bR (s - 1) (y+1)*bR (m - s) (y+1))/Wfun m y =
      ∑ s ∈ S,(2*(y:ℝ)*bR (s - 1) (y+1)*Wfun (m - s:ℕ) (y+1:ℕ)/Wfun m y) *
       (bR (m - s) (y+1)/Wfun (m - s:ℕ) (y+1:ℕ)):=by
     rw [Finset.sum_div]
     apply Finset.sum_congr rfl;intro s hs
     have hs':=Finset.mem_Icc.mp (hS_sub hs)
     have hWs:Wfun (m - s:ℕ) (y+1:ℕ)≠0:=(hW_pos (m - s) (y+1) (by omega) (by omega)).ne'
     field_simp
    rw [hsplit m y hm2,← Finset.sum_sdiff hS_sub,
     show (∑ x ∈ Icc 1 (m/2) \ S,2*(y:ℝ)*bR (x - 1) (y+1)*bR (m - x) (y+1)) +
       (∑ x ∈ S,2*(y:ℝ)*bR (x - 1) (y+1)*bR (m - x) (y+1)) +
       (if Odd m then (y:ℝ)*bR (m/2) (y+1)^2 else 0) =
      (∑ x ∈ S,2*(y:ℝ)*bR (x - 1) (y+1)*bR (m - x) (y+1)) +
      ((∑ x ∈ Icc 1 (m/2) \ S,2*(y:ℝ)*bR (x - 1) (y+1)*bR (m - x) (y+1)) +
       (if Odd m then (y:ℝ)*bR (m/2) (y+1)^2 else 0)) by ring,
     add_div,hS_div]
   have hterm_ih:∀ s ∈ S,
     (2*(y:ℝ)*bR (s - 1) (y+1)*Wfun (m - s:ℕ) (y+1:ℕ)/Wfun m y) *
      (bR (m - s) (y+1)/Wfun (m - s:ℕ) (y+1:ℕ)) ≤
     (2*(y:ℝ)*bR (s - 1) (y+1)*Wfun (m - s:ℕ) (y+1:ℕ)/Wfun m y) *
      ((1+g (Xfun m y)) - M*((s:ℝ)*(deltaFun m y)^2)/(Xfun m y)^2):=by
    intro s hs
    have hs':=Finset.mem_Icc.mp (hS_sub hs)
    obtain ⟨hXs_lo,hXs_hi⟩:=hstep_X m y s hm2 hy1 hs'.1 hs'.2
    have hXs_ge:c0*K<=Xfun (m - s:ℕ) (y+1:ℕ) :=
     (mul_le_mul_of_nonneg_left hXK.le hc0_pos.le).trans hXs_lo
    have hXs_pos:0 < Xfun (m - s:ℕ) (y+1:ℕ):=lt_of_lt_of_le (mul_pos hc0_pos hK_pos) hXs_ge
    have hXs_le_X:Xfun (m - s:ℕ) (y+1:ℕ)<=Xfun m y:=by
     have:0<=(s:ℝ)*(deltaFun m y)^2:=by positivity
     linarith
    have hih:=ih (m - s) (by omega) (y+1) (by omega) hXs_ge
    have hK_nn:0<=2*(y:ℝ)*bR (s - 1) (y+1)*Wfun (m - s:ℕ) (y+1:ℕ)/Wfun m y :=
     div_nonneg (mul_nonneg (mul_nonneg (by positivity) (hb_nn (s - 1) (y+1)))
      (hW_pos (m - s) (y+1) (by omega) (by omega)).le) hW_p.le
    apply mul_le_mul_of_nonneg_left _ hK_nn
    refine hih.trans ?_
    have hdiff_inv:(s:ℝ)*(deltaFun m y)^2/(Xfun m y)^2 ≤
      (Xfun (m - s:ℕ) (y+1:ℕ))⁻¹ - (Xfun m y)⁻¹:=by
     have h1:(Xfun (m - s:ℕ) (y+1:ℕ))⁻¹ - (Xfun m y)⁻¹ =
       (Xfun m y - Xfun (m - s:ℕ) (y+1:ℕ))/(Xfun (m - s:ℕ) (y+1:ℕ)*Xfun m y):=by
      field_simp [hXs_pos.ne',hX_pos.ne']
     rw [h1]
     calc
      (s:ℝ)*(deltaFun m y)^2/(Xfun m y)^2
       ≤ (Xfun m y - Xfun (m - s:ℕ) (y+1:ℕ))/(Xfun m y)^2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _<=(Xfun m y - Xfun (m - s:ℕ) (y+1:ℕ))/(Xfun (m - s:ℕ) (y+1:ℕ)*Xfun m y):=by
        apply div_le_div_of_nonneg_left (by linarith) (mul_pos hXs_pos hX_pos)
        rw [sq];exact mul_le_mul_of_nonneg_right hXs_le_X hX_pos.le
    have hM_mul:=mul_le_mul_of_nonneg_left hdiff_inv (by positivity:0<=M)
    dsimp only [g]
    linarith [show M*((s:ℝ)*(deltaFun m y)^2/(Xfun m y)^2) =
     M*((s:ℝ)*(deltaFun m y)^2)/(Xfun m y)^2 by ring]
   have hsum_ih:=Finset.sum_le_sum hterm_ih
   have hexpand:∑ s ∈ S,
      (2*(y:ℝ)*bR (s - 1) (y+1)*Wfun (m - s:ℕ) (y+1:ℕ)/Wfun m y) *
       ((1+g (Xfun m y)) - M*((s:ℝ)*(deltaFun m y)^2)/(Xfun m y)^2) =
     (1+g (Xfun m y))*(∑ s ∈ S,2*(y:ℝ)*bR (s - 1) (y+1)*Wfun (m - s:ℕ) (y+1:ℕ)/Wfun m y) -
     (M/(Xfun m y)^2)*(∑ s ∈ S,(2*(y:ℝ)*bR (s - 1) (y+1)*Wfun (m - s:ℕ) (y+1:ℕ)/Wfun m y) *
      ((s:ℝ)*(deltaFun m y)^2)):=by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro s _;ring
   rw [hexpand] at hsum_ih
   have h1g_pos:0<=1+g (Xfun m y):=by linarith [hg_ge (Xfun m y) hX]
   have h1g_le2:1+g (Xfun m y)<=2:=by linarith [hg_le (Xfun m y) hX]
   have hpart1:(1+g (Xfun m y))*(∑ s ∈ S,2*(y:ℝ)*bR (s - 1) (y+1)*Wfun (m - s:ℕ) (y+1:ℕ)/Wfun m y) ≤
     (1+g (Xfun m y))*(1+C1*deltaFun m y/(Xfun m y)^2) :=
    mul_le_mul_of_nonneg_left hloc1 h1g_pos
   have hpart2:(M/(Xfun m y)^2)*((1/4:ℝ)*deltaFun m y) ≤
     (M/(Xfun m y)^2)*(∑ s ∈ S,(2*(y:ℝ)*bR (s - 1) (y+1)*Wfun (m - s:ℕ) (y+1:ℕ)/Wfun m y) *
      ((s:ℝ)*(deltaFun m y)^2)) :=
    mul_le_mul_of_nonneg_left hloc2 (by positivity)
   have hinc:(1+g (Xfun m y))*(1+C1*deltaFun m y/(Xfun m y)^2) ≤
     (1+g (Xfun m y))+2*C1*deltaFun m y/(Xfun m y)^2:=by
    have hnn:0<=C1*deltaFun m y/(Xfun m y)^2:=by positivity
    nlinarith [show 2*C1*deltaFun m y/(Xfun m y)^2=2*(C1*deltaFun m y/(Xfun m y)^2) by ring]
   have hwin:(2*C1+C_tail)*deltaFun m y/(Xfun m y)^2 ≤
     (M/(Xfun m y)^2)*((1/4:ℝ)*deltaFun m y):=by
    dsimp only [M]
    have hnn:0<=deltaFun m y/(Xfun m y)^2:=by positivity
    linarith [show 4*(2*C1+C_tail+1)/(Xfun m y)^2*((1/4:ℝ)*deltaFun m y) =
     (2*C1+C_tail+1)*(deltaFun m y/(Xfun m y)^2) by ring,
     show (2*C1+C_tail)*deltaFun m y/(Xfun m y)^2 =
     (2*C1+C_tail)*(deltaFun m y/(Xfun m y)^2) by ring]
   rw [hsplit_eq]
   linarith [show (2*C1+C_tail)*deltaFun m y/(Xfun m y)^2 =
    2*C1*deltaFun m y/(Xfun m y)^2+C_tail*deltaFun m y/(Xfun m y)^2 by ring]
private lemma choose_mono_half {n r j:ℕ} (hrj:r<=j) (hj:j<=n/2) :
  n.choose r<=n.choose j:=by
 induction j,hrj using Nat.le_induction with
 | base => exact le_rfl
 | succ k hrk ih =>
  have hstep:n.choose k<=n.choose (k+1):=by
   have hrec:=Nat.choose_succ_right_eq n k
   have hle:k+1<=n - k:=by omega
   nlinarith
  exact (ih (by omega)).trans hstep
private lemma choose_ge_of_Icc {n r j:ℕ} (hrj:r<=j) (hjr:j<=n - r) :
  n.choose r<=n.choose j:=by
 by_cases h:j<=n/2
 ·
  exact choose_mono_half hrj h
 ·
  rw [← Nat.choose_symm (by omega:j<=n)]
  exact choose_mono_half (by omega) (by omega)
private lemma pow_le_fact_mul_choose (n r:ℕ) :
  (n - r)^r<=r.factorial*n.choose r:=by
 rw [← Nat.descFactorial_eq_factorial_mul_choose]
 induction r with
 | zero => simp
 | succ r ih =>
  rw [Nat.descFactorial_succ,pow_succ']
  have h1:(n - (r+1))^r<=(n - r)^r:=Nat.pow_le_pow_left (by omega) r
  have h2:n - (r+1)<=n - r:=by omega
  exact Nat.mul_le_mul h2 (h1.trans ih)
set_option maxHeartbeats 800000 in
theorem descent_upper_abstract
  {bR:ℕ->ℕ->ℝ} {Wfun:ℝ->ℝ->ℝ}
  {η:ℝ} {Y:ℕ}
  (hη0:0 < η) (hη1:η < 1/4) (hY:1<=Y)
  (hb_nn:∀ m y,0<=bR m y)
  (hW_pos:∀ m y:ℕ,1<=m->1<=y->0 < Wfun m y)
  (hrec:∀ m y:ℕ,2<=m →
   bR m y=2*(y:ℝ)*bR (m - 1) (y+1) +
    (y:ℝ)*∑ j ∈ Icc 1 (m - 2),bR j (y+1)*bR (m - 1 - j) (y+1))
  (hW_one:Tendsto (fun m:ℕ => Wfun (m:ℝ) 1/((m.factorial:ℝ)*(8/3:ℝ)^m/Real.sqrt (m:ℝ)))
   atTop (nhds (4/Real.sqrt (6*Real.pi))))
  (hW_rat:∀ y:ℕ,1<=y →
   Tendsto (fun m:ℕ => 2*(y:ℝ)*Wfun ((m:ℝ) - 1) ((y:ℝ)+1)/Wfun (m:ℝ) (y:ℝ)) atTop (nhds 1))
  (hbase:∀ᶠ m:ℕ in atTop,bR m Y/Wfun m Y<=1+2*η) :
  ∀ᶠ m:ℕ in atTop,bR m 1/Wfun m 1<=1+3*η:=by
 have hW_asymp:∀ y:ℕ,1<=y->∃ c:ℝ,0 < c ∧
   Tendsto (fun m:ℕ => Wfun (m:ℝ) (y:ℝ)/((m.factorial:ℝ)*(8/3:ℝ)^m*(m:ℝ)^((y:ℝ) - 3/2)))
    atTop (nhds c):=by
  intro y hy
  induction y,hy using Nat.le_induction with
  | base =>
   refine ⟨4/Real.sqrt (6*Real.pi),by positivity,?_⟩
   refine hW_one.congr' ?_
   filter_upwards [eventually_gt_atTop 0] with m hm
   have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr hm
   simp only [Nat.cast_one]
   rw [show (1:ℝ) - 3/2 = -(1/2:ℝ) by norm_num,Real.rpow_neg hm_pos.le,← Real.sqrt_eq_rpow]
   field_simp [show Real.sqrt (m:ℝ)≠0 by positivity]
  | succ y hy ih =>
   obtain ⟨c,hc_pos,hlim⟩:=ih
   refine ⟨(4/(3*(y:ℝ)))*c,by positivity,?_⟩
   have hy_pos:(0:ℝ) < (y:ℝ):=Nat.cast_pos.mpr hy
   have hrat_shift:Tendsto (fun m:ℕ => 2*(y:ℝ)*Wfun (m:ℝ) ((y:ℝ)+1)/Wfun ((m+1:ℕ):ℝ) (y:ℝ))
     atTop (nhds 1):=by
    have h:=(hW_rat y hy).comp (tendsto_add_atTop_nat 1)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m _
    dsimp only [Function.comp_def]
    rw [Nat.cast_succ,add_sub_cancel_right]
   have hlim_shift:Tendsto (fun m:ℕ => Wfun ((m+1:ℕ):ℝ) (y:ℝ) /
     (((m+1).factorial:ℝ)*(8/3:ℝ)^(m+1)*((m+1:ℕ):ℝ)^((y:ℝ) - 3/2)))
     atTop (nhds c):=hlim.comp (tendsto_add_atTop_nat 1)
   have h1m:Tendsto (fun m:ℕ => (((m+1:ℕ):ℝ)/(m:ℝ))) atTop (nhds 1):=by
    have h0:Tendsto (fun m:ℕ => (1:ℝ)+((m:ℝ))⁻¹) atTop (nhds (1+0)) :=
     tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm_ne:(m:ℝ)≠0:=(Nat.cast_pos.mpr hm).ne'
    rw [Nat.cast_succ,add_div,div_self hm_ne,one_div]
   have hrpow:Tendsto (fun m:ℕ => (((m+1:ℕ):ℝ)/(m:ℝ))^((y:ℝ) - 3/2)) atTop (nhds 1):=by
    simpa only [Function.comp_def,Real.one_rpow] using
     (Real.continuousAt_rpow_const (1:ℝ) ((y:ℝ) - 3/2) (Or.inl one_ne_zero)).tendsto.comp h1m
   have hprod:=(((hrat_shift.mul hlim_shift).mul h1m).mul hrpow).const_mul (4/(3*(y:ℝ)))
   rw [one_mul,mul_one,mul_one] at hprod
   refine hprod.congr' ?_
   filter_upwards [eventually_gt_atTop 0] with m hm
   have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr hm
   have hm1_pos:(0:ℝ) < ((m+1:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
   have hfac:((m+1).factorial:ℝ)=((m+1:ℕ):ℝ)*(m.factorial:ℝ):=by
    rw [Nat.factorial_succ,Nat.cast_mul]
   have hpow83:(8/3:ℝ)^(m+1)=(8/3:ℝ)*(8/3:ℝ)^m:=by rw [pow_succ']
   have hrpow_div:(((m+1:ℕ):ℝ)/(m:ℝ))^((y:ℝ) - 3/2) =
     ((m+1:ℕ):ℝ)^((y:ℝ) - 3/2)/(m:ℝ)^((y:ℝ) - 3/2) :=
    Real.div_rpow hm1_pos.le hm_pos.le _
   have hm_y1:(m:ℝ)^(((y+1:ℕ):ℝ) - 3/2)=(m:ℝ)*(m:ℝ)^((y:ℝ) - 3/2):=by
    rw [Nat.cast_succ,show (y:ℝ)+1 - 3/2=1+((y:ℝ) - 3/2) by ring,
     Real.rpow_add hm_pos,Real.rpow_one]
   have hW_ne:Wfun ((m+1:ℕ):ℝ) (y:ℝ)≠0:=(hW_pos (m+1) y (by omega) hy).ne'
   rw [hrpow_div,hm_y1,hfac,hpow83,Nat.cast_succ y]
   have hne1:(m.factorial:ℝ)≠0:=by positivity
   have hne2:(8/3:ℝ)^m≠0:=by positivity
   have hne3:(m:ℝ)^((y:ℝ) - 3/2)≠0:=(Real.rpow_pos_of_pos hm_pos _).ne'
   have hne4:((m+1:ℕ):ℝ)^((y:ℝ) - 3/2)≠0:=(Real.rpow_pos_of_pos hm1_pos _).ne'
   have hy_ne:(y:ℝ)≠0:=hy_pos.ne'
   have hm_ne:(m:ℝ)≠0:=hm_pos.ne'
   have hm1_ne:((m+1:ℕ):ℝ)≠0:=hm1_pos.ne'
   field_simp
   ring
 have hinterior_zero:∀ y:ℕ,1<=y->(∀ᶠ m:ℕ in atTop,bR m (y+1)<=2*Wfun (m:ℝ) ((y+1:ℕ):ℝ)) →
   Tendsto (fun m:ℕ => ((y:ℝ)*∑ j ∈ Icc 1 (m - 2),bR j (y+1)*bR (m - 1 - j) (y+1))/Wfun (m:ℝ) (y:ℝ))
    atTop (nhds 0):=by
  intro y hy hbd_ev
  obtain ⟨c1,hc1_pos,hlim1⟩:=hW_asymp (y+1) (by omega)
  obtain ⟨c0,hc0_pos,hlim0⟩:=hW_asymp y hy
  have hb_glob:∃ A:ℝ,0 < A∧∀ j:ℕ,1<=j →
    bR j (y+1)<=A*(j.factorial:ℝ)*(8/3:ℝ)^j*(j:ℝ)^y:=by
   have hW_hi:∀ᶠ j:ℕ in atTop,Wfun (j:ℝ) ((y+1:ℕ):ℝ) ≤
     (2*c1)*((j.factorial:ℝ)*(8/3:ℝ)^j*(j:ℝ)^(((y+1:ℕ):ℝ) - 3/2)):=by
    filter_upwards [eventually_ge_atTop 1,hlim1.eventually (ge_mem_nhds (by linarith:c1 < 2*c1))] with j hj hle
    have hden:0 < (j.factorial:ℝ)*(8/3:ℝ)^j*(j:ℝ)^(((y+1:ℕ):ℝ) - 3/2):=by
     have:(0:ℝ) < (j:ℝ):=Nat.cast_pos.mpr hj;positivity
    exact (div_le_iff₀ hden).mp hle
   obtain ⟨N0,hN0⟩:=eventually_atTop.mp (hbd_ev.and hW_hi)
   let A0:ℝ:=4*c1+1+∑ j ∈ Icc 1 N0,bR j (y+1)
   have hA0_pos:0 < A0:=by
    dsimp only [A0]
    linarith [Finset.sum_nonneg (s:=Icc 1 N0) (f:=fun k => bR k (y+1)) (fun k _ => hb_nn k (y+1))]
   refine ⟨A0,hA0_pos,?_⟩
   intro j hj
   by_cases hjN:N0<=j
   ·
    obtain ⟨hb2,hW2⟩:=hN0 j hjN
    have hj1:(1:ℝ)<=(j:ℝ):=by exact_mod_cast hj
    have hrpow_le:(j:ℝ)^(((y+1:ℕ):ℝ) - 3/2)<=(j:ℝ)^y:=by
     rw [← Real.rpow_natCast]
     exact Real.rpow_le_rpow_of_exponent_le hj1 (by push_cast;linarith)
    have h4c1:4*c1<=A0:=by
     dsimp only [A0]
     linarith [Finset.sum_nonneg (s:=Icc 1 N0) (f:=fun k => bR k (y+1)) (fun k _ => hb_nn k (y+1))]
    calc
     bR j (y+1)<=2*Wfun (j:ℝ) ((y+1:ℕ):ℝ):=hb2
     _<=2*((2*c1)*((j.factorial:ℝ)*(8/3:ℝ)^j*(j:ℝ)^(((y+1:ℕ):ℝ) - 3/2))) :=
       mul_le_mul_of_nonneg_left hW2 (by norm_num)
     _=(4*c1)*(j.factorial:ℝ)*(8/3:ℝ)^j*(j:ℝ)^(((y+1:ℕ):ℝ) - 3/2):=by ring
     _<=A0*(j.factorial:ℝ)*(8/3:ℝ)^j*(j:ℝ)^y:=by
       have h1:(4*c1)*(j.factorial:ℝ)*(8/3:ℝ)^j<=A0*(j.factorial:ℝ)*(8/3:ℝ)^j:=by
        gcongr
       exact mul_le_mul h1 hrpow_le (by positivity) (by positivity)
   ·
    have hj_mem:j ∈ Icc 1 N0:=mem_Icc.mpr ⟨hj,by omega⟩
    have hle_sum:bR j (y+1)<=∑ k ∈ Icc 1 N0,bR k (y+1) :=
     Finset.single_le_sum (fun k _ => hb_nn k (y+1)) hj_mem
    have hle_A0:bR j (y+1)<=A0:=by dsimp only [A0];linarith
    have hfac1:(1:ℝ)<=(j.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos j
    have h83_1:(1:ℝ)<=(8/3:ℝ)^j:=one_le_pow₀ (by norm_num)
    have hjy_1:(1:ℝ)<=(j:ℝ)^y:=one_le_pow₀ (by exact_mod_cast hj)
    have h12:(1:ℝ)<=(j.factorial:ℝ)*(8/3:ℝ)^j:=by nlinarith
    have hprod1:(1:ℝ)<=(j.factorial:ℝ)*(8/3:ℝ)^j*(j:ℝ)^y:=by nlinarith
    calc
     bR j (y+1)<=A0*1:=by linarith
     _<=A0*((j.factorial:ℝ)*(8/3:ℝ)^j*(j:ℝ)^y) :=
       mul_le_mul_of_nonneg_left hprod1 hA0_pos.le
     _=A0*(j.factorial:ℝ)*(8/3:ℝ)^j*(j:ℝ)^y:=by ring
  obtain ⟨A,hA_pos,hA_bd⟩:=hb_glob
  have hW_lo:∀ᶠ m:ℕ in atTop,
    (c0/2)*((m.factorial:ℝ)*(8/3:ℝ)^m*(m:ℝ)^((y:ℝ) - 3/2))<=Wfun (m:ℝ) (y:ℝ):=by
   filter_upwards [eventually_ge_atTop 1,hlim0.eventually (le_mem_nhds (by linarith:c0/2 < c0))] with m hm hge
   have hden:0 < (m.factorial:ℝ)*(8/3:ℝ)^m*(m:ℝ)^((y:ℝ) - 3/2):=by
    have:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr hm;positivity
   exact (le_div_iff₀ hden).mp hge
  let r:ℕ:=y+3
  let C_s:ℝ:=(2*(y:ℝ)*A^2/c0)*(2*((r:ℝ)^y*2)+2*((r:ℝ)*(r:ℝ)^y*8) +
   ((r.factorial:ℝ)*(2:ℝ)^r))
  have hinv_sqrt:Tendsto (fun m:ℕ => C_s/Real.sqrt (m:ℝ)) atTop (nhds 0):=by
   have h0:Tendsto (fun m:ℕ => C_s*(Real.sqrt (m:ℝ))⁻¹) atTop (nhds (C_s*0)) :=
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C_s
   simpa [div_eq_mul_inv] using h0
  refine squeeze_zero' ?_ ?_ hinv_sqrt
  ·
   filter_upwards [eventually_ge_atTop 2] with m hm
   exact div_nonneg (mul_nonneg (Nat.cast_nonneg y)
    (Finset.sum_nonneg fun j _ => mul_nonneg (hb_nn j (y+1)) (hb_nn (m - 1 - j) (y+1))))
    (hW_pos m y (by omega) hy).le
  ·
   filter_upwards [eventually_ge_atTop (4*r+4),hW_lo] with m hm hWm
   have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
   have hm_sub_pos:(0:ℝ) < (m:ℝ) - 1:=by
    have:(4:ℝ)<=(m:ℝ):=by exact_mod_cast (by omega:4<=m)
    linarith
   have hterm_j:∀ j ∈ Icc 1 (m - 2),
     bR j (y+1)*bR (m - 1 - j) (y+1) /
      ((m.factorial:ℝ)*(8/3:ℝ)^m*(m:ℝ)^((y:ℝ) - 3/2)) ≤
     A^2*((j:ℝ)^y*((m - 1 - j:ℕ):ℝ)^y) /
      ((m:ℝ)*(((m - 1).choose j:ℕ):ℝ)*(m:ℝ)^((y:ℝ) - 3/2)):=by
    intro j hj;rw [mem_Icc] at hj
    have h1:=hA_bd j hj.1
    have h2:=hA_bd (m - 1 - j) (by omega)
    have hmul:=mul_le_mul h1 h2 (hb_nn _ _) (by positivity)
    have hpow83:(8/3:ℝ)^j*(8/3:ℝ)^(m - 1 - j)=(3/8:ℝ)*(8/3:ℝ)^m:=by
     rw [← pow_add,show j+(m - 1 - j)=m - 1 by omega]
     have hm1:(8/3:ℝ)^m=(8/3:ℝ)*(8/3:ℝ)^(m - 1):=by
      conv_lhs => rw [show m=(m - 1)+1 by omega,pow_succ']
     rw [hm1];ring
    have hchoose:((j.factorial:ℝ)*((m - 1 - j).factorial:ℝ))/(m.factorial:ℝ) =
      1/((m:ℝ)*(((m - 1).choose j:ℕ):ℝ)):=by
     have hch:=Nat.choose_mul_factorial_mul_factorial (show j<=m - 1 by omega)
     have hfm:m.factorial=m*(m - 1).factorial:=by
      conv_lhs => rw [show m=(m - 1)+1 by omega,Nat.factorial_succ]
      rw [show m - 1+1=m by omega]
     have hch_r:(((m - 1).choose j:ℕ):ℝ)*(j.factorial:ℝ)*((m - 1 - j).factorial:ℝ) =
       ((m - 1).factorial:ℝ):=by exact_mod_cast hch
     have hfm_r:(m.factorial:ℝ)=(m:ℝ)*((m - 1).factorial:ℝ):=by exact_mod_cast hfm
     rw [hfm_r,← hch_r]
     have hch_pos:(0:ℝ) < (((m - 1).choose j:ℕ):ℝ):=Nat.cast_pos.mpr (Nat.choose_pos (by omega))
     field_simp [hm_pos.ne',hch_pos.ne',show (j.factorial:ℝ)≠0 by positivity,
      show ((m - 1 - j).factorial:ℝ)≠0 by positivity]
    have hden_pos:0 < (m.factorial:ℝ)*(8/3:ℝ)^m*(m:ℝ)^((y:ℝ) - 3/2):=by positivity
    refine (div_le_div_of_nonneg_right hmul hden_pos.le).trans ?_
    have hre:A*(j.factorial:ℝ)*(8/3:ℝ)^j*(j:ℝ)^y *
      (A*((m - 1 - j).factorial:ℝ)*(8/3:ℝ)^(m - 1 - j)*((m - 1 - j:ℕ):ℝ)^y) /
      ((m.factorial:ℝ)*(8/3:ℝ)^m*(m:ℝ)^((y:ℝ) - 3/2)) =
      (3/8:ℝ)*(A^2*((j:ℝ)^y*((m - 1 - j:ℕ):ℝ)^y) /
       ((m:ℝ)*(((m - 1).choose j:ℕ):ℝ)*(m:ℝ)^((y:ℝ) - 3/2))):=by
     have h83_ne:(8/3:ℝ)^m≠0:=by positivity
     calc
      A*(j.factorial:ℝ)*(8/3:ℝ)^j*(j:ℝ)^y *
        (A*((m - 1 - j).factorial:ℝ)*(8/3:ℝ)^(m - 1 - j)*((m - 1 - j:ℕ):ℝ)^y) /
        ((m.factorial:ℝ)*(8/3:ℝ)^m*(m:ℝ)^((y:ℝ) - 3/2))
       = A^2*(((j.factorial:ℝ)*((m - 1 - j).factorial:ℝ))/(m.factorial:ℝ)) *
         (((8/3:ℝ)^j*(8/3:ℝ)^(m - 1 - j))/(8/3:ℝ)^m) *
         ((j:ℝ)^y*((m - 1 - j:ℕ):ℝ)^y/(m:ℝ)^((y:ℝ) - 3/2)):=by ring
      _=A^2*(1/((m:ℝ)*(((m - 1).choose j:ℕ):ℝ)))*(3/8:ℝ) *
         ((j:ℝ)^y*((m - 1 - j:ℕ):ℝ)^y/(m:ℝ)^((y:ℝ) - 3/2)):=by
         rw [hchoose,hpow83,mul_div_cancel_right₀ _ h83_ne]
      _=_:=by ring
    rw [hre]
    have hnn:0<=A^2*((j:ℝ)^y*((m - 1 - j:ℕ):ℝ)^y) /
      ((m:ℝ)*(((m - 1).choose j:ℕ):ℝ)*(m:ℝ)^((y:ℝ) - 3/2)):=by positivity
    linarith
   have hm_y32:(m:ℝ)^y/(m:ℝ)^((y:ℝ) - 3/2)=(m:ℝ)*Real.sqrt (m:ℝ):=by
    rw [← Real.rpow_natCast,← Real.rpow_sub hm_pos,show (y:ℝ) - ((y:ℝ) - 3/2)=1+1/2 by ring,
     Real.rpow_add hm_pos,Real.rpow_one,← Real.sqrt_eq_rpow]
   have hterm_end:∀ j ∈ Icc 1 (m - 2),(j=1∨j=m - 2) →
     ((j:ℝ)^y*((m - 1 - j:ℕ):ℝ)^y) /
      ((m:ℝ)*(((m - 1).choose j:ℕ):ℝ)*(m:ℝ)^((y:ℝ) - 3/2)) ≤
     ((r:ℝ)^y*2)/Real.sqrt (m:ℝ):=by
    intro j hj h12
    have hch:((m - 1:ℕ):ℝ)<=(((m - 1).choose j:ℕ):ℝ):=by
     rcases h12 with rfl | rfl
     ·
      rw [Nat.choose_one_right]
     ·
      rw [← Nat.choose_symm (by omega:m - 2<=m - 1),show m - 1 - (m - 2)=1 by omega,
       Nat.choose_one_right]
    have hm2_le:(m:ℝ)/2<=(m:ℝ) - 1:=by
     have:(2:ℝ)<=(m:ℝ):=by exact_mod_cast (by omega:2<=m)
     linarith
    have hnum:(j:ℝ)^y*((m - 1 - j:ℕ):ℝ)^y<=(r:ℝ)^y*(m:ℝ)^y:=by
     rcases h12 with rfl | rfl
     ·
      simp only [Nat.cast_one]
      have h1r:(1:ℝ)<=(r:ℝ):=by exact_mod_cast (by omega:1<=r)
      have hm2m:((m - 1 - 1:ℕ):ℝ)<=(m:ℝ):=by exact_mod_cast (by omega:m - 1 - 1<=m)
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) h1r y) (pow_le_pow_left₀ (by positivity) hm2m y)
       (by positivity) (by positivity)
     ·
      have h1r:((m - 1 - (m - 2):ℕ):ℝ)<=(r:ℝ):=by exact_mod_cast (by omega:m - 1 - (m - 2)<=r)
      have hm2m:((m - 2:ℕ):ℝ)<=(m:ℝ):=by exact_mod_cast (by omega:m - 2<=m)
      rw [mul_comm]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1r y) (pow_le_pow_left₀ (by positivity) hm2m y)
       (by positivity) (by positivity)
    have hden_ge:(m:ℝ)*((m:ℝ)/2)*(m:ℝ)^((y:ℝ) - 3/2) ≤
      (m:ℝ)*(((m - 1).choose j:ℕ):ℝ)*(m:ℝ)^((y:ℝ) - 3/2):=by
     have hch':(m:ℝ)/2<=(((m - 1).choose j:ℕ):ℝ):=by
      have hc_eq:((m - 1:ℕ):ℝ)=(m:ℝ) - 1:=by rw [Nat.cast_sub (by omega:1<=m)];simp
      linarith [hc_eq ▸ hch]
     gcongr
    calc
     ((j:ℝ)^y*((m - 1 - j:ℕ):ℝ)^y) /
       ((m:ℝ)*(((m - 1).choose j:ℕ):ℝ)*(m:ℝ)^((y:ℝ) - 3/2))
      ≤ ((r:ℝ)^y*(m:ℝ)^y)/((m:ℝ)*((m:ℝ)/2)*(m:ℝ)^((y:ℝ) - 3/2)) :=
       div_le_div₀ (by positivity) hnum (by positivity) hden_ge
     _=((r:ℝ)^y*2)*((m:ℝ)^y/(m:ℝ)^((y:ℝ) - 3/2))/(m:ℝ)^2:=by ring
     _=((r:ℝ)^y*2)*((m:ℝ)*Real.sqrt (m:ℝ))/(m:ℝ)^2:=by rw [hm_y32]
     _=((r:ℝ)^y*2)/Real.sqrt (m:ℝ):=by
       have hsq:Real.sqrt (m:ℝ)^2=(m:ℝ):=Real.sq_sqrt hm_pos.le
       field_simp [hm_pos.ne',show Real.sqrt (m:ℝ)≠0 by positivity]
       rw [hsq]
   have hterm_near:∀ j ∈ Icc 1 (m - 2),(2<=j∧j < r∨m - r<=j∧j<=m - 3) →
     ((j:ℝ)^y*((m - 1 - j:ℕ):ℝ)^y) /
      ((m:ℝ)*(((m - 1).choose j:ℕ):ℝ)*(m:ℝ)^((y:ℝ) - 3/2)) ≤
     ((r:ℝ)^y*8)/Real.sqrt (m:ℝ):=by
    intro j hj hnear
    have hch2:(m - 1).choose 2<=(m - 1).choose j:=choose_ge_of_Icc (by omega) (by omega)
    have hch_ge:(m:ℝ)^2/8<=(((m - 1).choose j:ℕ):ℝ):=by
     have h1:=pow_le_fact_mul_choose (m - 1) 2
     have h1r:(((m - 1 - 2:ℕ):ℝ))^2<=((2:ℕ).factorial:ℝ)*(((m - 1).choose 2:ℕ):ℝ):=by
      exact_mod_cast h1
     have h2r:(((m - 1).choose 2:ℕ):ℝ)<=(((m - 1).choose j:ℕ):ℝ):=by exact_mod_cast hch2
     have hm3:(m:ℝ)/2<=((m - 1 - 2:ℕ):ℝ):=by
      have:(6:ℝ)<=(m:ℝ):=by exact_mod_cast (by omega:6<=m)
      rw [Nat.cast_sub (by omega:2<=m - 1),Nat.cast_sub (by omega:1<=m)];push_cast;linarith
     have hsq:(m:ℝ)^2/4<=(((m - 1 - 2:ℕ):ℝ))^2:=by nlinarith
     norm_num [Nat.factorial] at h1r
     linarith
    have hnum:(j:ℝ)^y*((m - 1 - j:ℕ):ℝ)^y<=(r:ℝ)^y*(m:ℝ)^y:=by
     rcases hnear with ⟨_,hjr⟩ | ⟨hjr,_⟩
     ·
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hjr.le) y)
       (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega:m - 1 - j<=m)) y)
       (by positivity) (by positivity)
     ·
      rw [mul_comm]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega:m - 1 - j<=r)) y)
       (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega:j<=m)) y)
       (by positivity) (by positivity)
    have hm1:(1:ℝ)<=(m:ℝ):=by exact_mod_cast (by omega:1<=m)
    calc
     ((j:ℝ)^y*((m - 1 - j:ℕ):ℝ)^y) /
       ((m:ℝ)*(((m - 1).choose j:ℕ):ℝ)*(m:ℝ)^((y:ℝ) - 3/2))
      ≤ ((r:ℝ)^y*(m:ℝ)^y)/((m:ℝ)*((m:ℝ)^2/8)*(m:ℝ)^((y:ℝ) - 3/2)) :=
       div_le_div₀ (by positivity) hnum (by positivity) (by gcongr)
     _=((r:ℝ)^y*8)*((m:ℝ)^y/(m:ℝ)^((y:ℝ) - 3/2))/(m:ℝ)^3:=by ring
     _=((r:ℝ)^y*8)*((m:ℝ)*Real.sqrt (m:ℝ))/(m:ℝ)^3:=by rw [hm_y32]
     _<=((r:ℝ)^y*8)*((m:ℝ)*Real.sqrt (m:ℝ))/(m:ℝ)^2:=by
       apply div_le_div_of_nonneg_left (by positivity) (by positivity)
       nlinarith
     _=((r:ℝ)^y*8)/Real.sqrt (m:ℝ):=by
       have hsq:Real.sqrt (m:ℝ)^2=(m:ℝ):=Real.sq_sqrt hm_pos.le
       field_simp [hm_pos.ne',show Real.sqrt (m:ℝ)≠0 by positivity]
       rw [hsq]
   have hterm_mid:∀ j ∈ Icc r (m - 1 - r),
     ((j:ℝ)^y*((m - 1 - j:ℕ):ℝ)^y) /
      ((m:ℝ)*(((m - 1).choose j:ℕ):ℝ)*(m:ℝ)^((y:ℝ) - 3/2)) ≤
     ((r.factorial:ℝ)*(2:ℝ)^r)/((m:ℝ)*Real.sqrt (m:ℝ)):=by
    intro j hj;rw [mem_Icc] at hj
    have hchr:(m - 1).choose r<=(m - 1).choose j:=choose_ge_of_Icc hj.1 hj.2
    have hch_ge:((m:ℝ)/2)^r/(r.factorial:ℝ)<=(((m - 1).choose j:ℕ):ℝ):=by
     have h1:=pow_le_fact_mul_choose (m - 1) r
     have h1r:(((m - 1 - r:ℕ):ℝ))^r<=(r.factorial:ℝ)*(((m - 1).choose r:ℕ):ℝ):=by
      exact_mod_cast h1
     have h2r:(((m - 1).choose r:ℕ):ℝ)<=(((m - 1).choose j:ℕ):ℝ):=by exact_mod_cast hchr
     have hmr:(m:ℝ)/2<=((m - 1 - r:ℕ):ℝ):=by
      have:(2*(r:ℝ)+2)<=(m:ℝ):=by exact_mod_cast (by omega:2*r+2<=m)
      rw [Nat.cast_sub (by omega:r<=m - 1),Nat.cast_sub (by omega:1<=m)];push_cast;linarith
     have hpow:((m:ℝ)/2)^r<=(((m - 1 - r:ℕ):ℝ))^r:=pow_le_pow_left₀ (by positivity) hmr r
     rw [div_le_iff₀ (by positivity)]
     calc
      ((m:ℝ)/2)^r<=(r.factorial:ℝ)*(((m - 1).choose r:ℕ):ℝ):=hpow.trans h1r
      _<=(r.factorial:ℝ)*(((m - 1).choose j:ℕ):ℝ):=mul_le_mul_of_nonneg_left h2r (by positivity)
      _=(((m - 1).choose j:ℕ):ℝ)*(r.factorial:ℝ):=mul_comm _ _
    have hnum:(j:ℝ)^y*((m - 1 - j:ℕ):ℝ)^y<=(m:ℝ)^y*(m:ℝ)^y :=
     mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega:j<=m)) y)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega:m - 1 - j<=m)) y)
      (by positivity) (by positivity)
    have hm1:(1:ℝ)<=(m:ℝ):=by exact_mod_cast (by omega:1<=m)
    have hm_pow_r:(m:ℝ)^r=(m:ℝ)^y*(m:ℝ)^3:=by
     dsimp only [r];rw [pow_add]
    calc
     ((j:ℝ)^y*((m - 1 - j:ℕ):ℝ)^y) /
       ((m:ℝ)*(((m - 1).choose j:ℕ):ℝ)*(m:ℝ)^((y:ℝ) - 3/2))
      ≤ ((m:ℝ)^y*(m:ℝ)^y)/((m:ℝ)*(((m:ℝ)/2)^r/(r.factorial:ℝ))*(m:ℝ)^((y:ℝ) - 3/2)) :=
       div_le_div₀ (by positivity) hnum (by positivity) (by gcongr)
     _=((r.factorial:ℝ)*(2:ℝ)^r)*((m:ℝ)^y/(m:ℝ)^((y:ℝ) - 3/2)) *
        ((m:ℝ)^y/((m:ℝ)*(m:ℝ)^r)):=by
       rw [div_pow];field_simp [hm_pos.ne',show (r.factorial:ℝ)≠0 by positivity,
        show (m:ℝ)^r≠0 by positivity,show (2:ℝ)^r≠0 by positivity]
     _=((r.factorial:ℝ)*(2:ℝ)^r)*((m:ℝ)*Real.sqrt (m:ℝ))/(m:ℝ)^4:=by
       rw [hm_y32,hm_pow_r];field_simp [hm_pos.ne',show (m:ℝ)^y≠0 by positivity]
     _<=((r.factorial:ℝ)*(2:ℝ)^r)*((m:ℝ)*Real.sqrt (m:ℝ))/(m:ℝ)^3:=by
       apply div_le_div_of_nonneg_left (by positivity) (by positivity)
       have h34:(m:ℝ)^3<=(m:ℝ)^4:=by
        rw [pow_succ (m:ℝ) 3];nlinarith [pow_pos hm_pos 3]
       exact h34
     _=((r.factorial:ℝ)*(2:ℝ)^r)/((m:ℝ)*Real.sqrt (m:ℝ)):=by
       have hsq:Real.sqrt (m:ℝ)^2=(m:ℝ):=Real.sq_sqrt hm_pos.le
       field_simp [hm_pos.ne',show Real.sqrt (m:ℝ)≠0 by positivity]
       rw [hsq]
   let f:ℕ->ℝ:=fun j => ((j:ℝ)^y*((m - 1 - j:ℕ):ℝ)^y) /
     ((m:ℝ)*(((m - 1).choose j:ℕ):ℝ)*(m:ℝ)^((y:ℝ) - 3/2))
   have hf_nn:∀ j:ℕ,0<=f j:=fun j => by dsimp only [f];positivity
   have hsum_union_le:∀ s₁ s₂:Finset ℕ,∑ j ∈ s₁ ∪ s₂,f j<=(∑ j ∈ s₁,f j)+∑ j ∈ s₂,f j:=fun s₁ s₂ => by
    have h:=Finset.sum_union_inter (s₁:=s₁) (s₂:=s₂) (f:=f)
    have hnn:0<=∑ j ∈ s₁ ∩ s₂,f j:=Finset.sum_nonneg fun j _ => hf_nn j
    linarith
   have hpart:Icc 1 (m - 2) ⊆ ({1,m - 2}:Finset ℕ) ∪ (Icc 2 (r - 1) ∪ Icc (m - r) (m - 3)) ∪ Icc r (m - 1 - r):=by
    intro j hj;simp only [mem_Icc,mem_union,mem_insert,mem_singleton] at hj ⊢;omega
   have hsum_f:∑ j ∈ Icc 1 (m - 2),f j ≤
     (2*((r:ℝ)^y*2)+2*((r:ℝ)*(r:ℝ)^y*8)+((r.factorial:ℝ)*(2:ℝ)^r))/Real.sqrt (m:ℝ):=by
    have h1:=Finset.sum_le_sum_of_subset_of_nonneg hpart (fun j _ _ => hf_nn j)
    have h2:=hsum_union_le (({1,m - 2}:Finset ℕ) ∪ (Icc 2 (r - 1) ∪ Icc (m - r) (m - 3))) (Icc r (m - 1 - r))
    have h3:=hsum_union_le ({1,m - 2}:Finset ℕ) (Icc 2 (r - 1) ∪ Icc (m - r) (m - 3))
    have h4:=hsum_union_le (Icc 2 (r - 1)) (Icc (m - r) (m - 3))
    have hs_end:∑ j ∈ ({1,m - 2}:Finset ℕ),f j<=2*(((r:ℝ)^y*2)/Real.sqrt (m:ℝ)):=by
     have hcard:(({1,m - 2}:Finset ℕ).card:ℝ)<=2:=by exact_mod_cast Finset.card_le_two
     calc
      ∑ j ∈ ({1,m - 2}:Finset ℕ),f j
       ≤ ∑ _j ∈ ({1,m - 2}:Finset ℕ),((r:ℝ)^y*2)/Real.sqrt (m:ℝ):=by
        apply Finset.sum_le_sum;intro j hj
        simp only [mem_insert,mem_singleton] at hj
        exact hterm_end j (mem_Icc.mpr ⟨by omega,by omega⟩) hj
      _=(({1,m - 2}:Finset ℕ).card:ℝ)*(((r:ℝ)^y*2)/Real.sqrt (m:ℝ)):=by
        rw [Finset.sum_const,nsmul_eq_mul]
      _<=2*(((r:ℝ)^y*2)/Real.sqrt (m:ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    have hs_n1:∑ j ∈ Icc 2 (r - 1),f j<=(r:ℝ)*(((r:ℝ)^y*8)/Real.sqrt (m:ℝ)):=by
     have hcard:((Icc 2 (r - 1)).card:ℝ)<=(r:ℝ):=by
      rw [Nat.card_Icc];exact_mod_cast (by omega:r - 1+1 - 2<=r)
     calc
      ∑ j ∈ Icc 2 (r - 1),f j
       ≤ ∑ _j ∈ Icc 2 (r - 1),((r:ℝ)^y*8)/Real.sqrt (m:ℝ):=by
        apply Finset.sum_le_sum;intro j hj;rw [mem_Icc] at hj
        exact hterm_near j (mem_Icc.mpr ⟨by omega,by omega⟩) (Or.inl ⟨hj.1,by omega⟩)
      _=((Icc 2 (r - 1)).card:ℝ)*(((r:ℝ)^y*8)/Real.sqrt (m:ℝ)):=by
        rw [Finset.sum_const,nsmul_eq_mul]
      _<=(r:ℝ)*(((r:ℝ)^y*8)/Real.sqrt (m:ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    have hs_n2:∑ j ∈ Icc (m - r) (m - 3),f j<=(r:ℝ)*(((r:ℝ)^y*8)/Real.sqrt (m:ℝ)):=by
     have hcard:((Icc (m - r) (m - 3)).card:ℝ)<=(r:ℝ):=by
      rw [Nat.card_Icc];exact_mod_cast (by omega:m - 3+1 - (m - r)<=r)
     calc
      ∑ j ∈ Icc (m - r) (m - 3),f j
       ≤ ∑ _j ∈ Icc (m - r) (m - 3),((r:ℝ)^y*8)/Real.sqrt (m:ℝ):=by
        apply Finset.sum_le_sum;intro j hj;rw [mem_Icc] at hj
        exact hterm_near j (mem_Icc.mpr ⟨by omega,by omega⟩) (Or.inr ⟨by omega,hj.2⟩)
      _=((Icc (m - r) (m - 3)).card:ℝ)*(((r:ℝ)^y*8)/Real.sqrt (m:ℝ)):=by
        rw [Finset.sum_const,nsmul_eq_mul]
      _<=(r:ℝ)*(((r:ℝ)^y*8)/Real.sqrt (m:ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    have hs_mid:∑ j ∈ Icc r (m - 1 - r),f j<=((r.factorial:ℝ)*(2:ℝ)^r)/Real.sqrt (m:ℝ):=by
     have hcard:((Icc r (m - 1 - r)).card:ℝ)<=(m:ℝ):=by
      rw [Nat.card_Icc];exact_mod_cast (by omega:m - 1 - r+1 - r<=m)
     calc
      ∑ j ∈ Icc r (m - 1 - r),f j
       ≤ ∑ _j ∈ Icc r (m - 1 - r),((r.factorial:ℝ)*(2:ℝ)^r)/((m:ℝ)*Real.sqrt (m:ℝ)) :=
        Finset.sum_le_sum hterm_mid
      _=((Icc r (m - 1 - r)).card:ℝ)*(((r.factorial:ℝ)*(2:ℝ)^r)/((m:ℝ)*Real.sqrt (m:ℝ))):=by
        rw [Finset.sum_const,nsmul_eq_mul]
      _<=(m:ℝ)*(((r.factorial:ℝ)*(2:ℝ)^r)/((m:ℝ)*Real.sqrt (m:ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _=((r.factorial:ℝ)*(2:ℝ)^r)/Real.sqrt (m:ℝ):=by
        field_simp [hm_pos.ne']
    linarith [show (2*((r:ℝ)^y*2)+2*((r:ℝ)*(r:ℝ)^y*8)+((r.factorial:ℝ)*(2:ℝ)^r))/Real.sqrt (m:ℝ) =
     2*(((r:ℝ)^y*2)/Real.sqrt (m:ℝ)) +
     (r:ℝ)*(((r:ℝ)^y*8)/Real.sqrt (m:ℝ)) +
     (r:ℝ)*(((r:ℝ)^y*8)/Real.sqrt (m:ℝ)) +
     ((r.factorial:ℝ)*(2:ℝ)^r)/Real.sqrt (m:ℝ) by ring]
   have hsum_terms:(∑ j ∈ Icc 1 (m - 2),bR j (y+1)*bR (m - 1 - j) (y+1)) /
      ((m.factorial:ℝ)*(8/3:ℝ)^m*(m:ℝ)^((y:ℝ) - 3/2)) ≤
     A^2*∑ j ∈ Icc 1 (m - 2),f j:=by
    rw [Finset.sum_div,Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have h:=hterm_j j hj
    dsimp only [f];linarith [show A^2*(((j:ℝ)^y*((m - 1 - j:ℕ):ℝ)^y) /
     ((m:ℝ)*(((m - 1).choose j:ℕ):ℝ)*(m:ℝ)^((y:ℝ) - 3/2))) =
     A^2*((j:ℝ)^y*((m - 1 - j:ℕ):ℝ)^y) /
     ((m:ℝ)*(((m - 1).choose j:ℕ):ℝ)*(m:ℝ)^((y:ℝ) - 3/2)) by ring]
   have hdiv_W:((y:ℝ)*∑ j ∈ Icc 1 (m - 2),bR j (y+1)*bR (m - 1 - j) (y+1))/Wfun (m:ℝ) (y:ℝ) ≤
     ((y:ℝ)*∑ j ∈ Icc 1 (m - 2),bR j (y+1)*bR (m - 1 - j) (y+1)) /
      ((c0/2)*((m.factorial:ℝ)*(8/3:ℝ)^m*(m:ℝ)^((y:ℝ) - 3/2))) :=
    div_le_div_of_nonneg_left
     (mul_nonneg (Nat.cast_nonneg y) (Finset.sum_nonneg fun j _ => mul_nonneg (hb_nn _ _) (hb_nn _ _)))
     (by positivity) hWm
   refine hdiv_W.trans ?_
   have hre:((y:ℝ)*∑ j ∈ Icc 1 (m - 2),bR j (y+1)*bR (m - 1 - j) (y+1)) /
      ((c0/2)*((m.factorial:ℝ)*(8/3:ℝ)^m*(m:ℝ)^((y:ℝ) - 3/2))) =
     (2*(y:ℝ)/c0)*((∑ j ∈ Icc 1 (m - 2),bR j (y+1)*bR (m - 1 - j) (y+1)) /
      ((m.factorial:ℝ)*(8/3:ℝ)^m*(m:ℝ)^((y:ℝ) - 3/2))):=by ring
   rw [hre]
   calc
    (2*(y:ℝ)/c0)*_
     ≤ (2*(y:ℝ)/c0)*(A^2*∑ j ∈ Icc 1 (m - 2),f j) :=
      mul_le_mul_of_nonneg_left hsum_terms (by positivity)
    _<=(2*(y:ℝ)/c0)*(A^2*((2*((r:ℝ)^y*2)+2*((r:ℝ)*(r:ℝ)^y*8) +
      ((r.factorial:ℝ)*(2:ℝ)^r))/Real.sqrt (m:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_f (by positivity)) (by positivity)
    _=C_s/Real.sqrt (m:ℝ):=by dsimp only [C_s];ring
 have hY_pos:(0:ℝ) < (Y:ℝ):=Nat.cast_pos.mpr (by omega)
 suffices ∀ k:ℕ,k<=Y - 1 →
   ∀ᶠ m:ℕ in atTop,bR m (Y - k)/Wfun (m:ℝ) ((Y - k:ℕ):ℝ) ≤
    1+2*η+(k:ℝ)*(η/(Y:ℝ)) by
  have hfinal:=this (Y - 1) le_rfl
  rw [show Y - (Y - 1)=1 by omega] at hfinal
  filter_upwards [hfinal] with m hm
  simp only [Nat.cast_one] at hm
  have hle:((Y - 1:ℕ):ℝ)*(η/(Y:ℝ))<=η:=by
   rw [mul_div_assoc',div_le_iff₀ hY_pos]
   have hY1:((Y - 1:ℕ):ℝ)<=(Y:ℝ):=by exact_mod_cast Nat.sub_le Y 1
   nlinarith
  linarith
 intro k
 induction k with
 | zero =>
  intro _;simpa using hbase
 | succ k ih =>
  intro hk
  have hprev:=ih (by omega)
  set y:=Y - (k+1)
  have hy1:1<=y:=by omega
  have hy_succ:y+1=Y - k:=by omega
  rw [← hy_succ] at hprev
  have hk_le_Y:(k:ℝ)*(η/(Y:ℝ))<=η:=by
   rw [mul_div_assoc',div_le_iff₀ hY_pos]
   have:(k:ℝ)<=(Y:ℝ):=by exact_mod_cast (by omega:k<=Y)
   nlinarith
  have hprev_2:∀ᶠ m:ℕ in atTop,bR m (y+1)<=2*Wfun (m:ℝ) ((y+1:ℕ):ℝ):=by
   filter_upwards [eventually_ge_atTop 1,hprev] with m hm hle
   have hWp:=hW_pos m (y+1) hm (by omega)
   have h1:bR m (y+1)/Wfun (m:ℝ) ((y+1:ℕ):ℝ)<=2:=by linarith
   exact (div_le_iff₀ hWp).mp h1
  have hint_zero:=hinterior_zero y hy1 hprev_2
  let δ:ℝ:=η/(4*(Y:ℝ))
  have hδ_pos:0 < δ:=by positivity
  have hprev_shift:∀ᶠ m:ℕ in atTop,
    bR (m - 1) (y+1)/Wfun ((m - 1:ℕ):ℝ) ((y+1:ℕ):ℝ)<=1+2*η+(k:ℝ)*(η/(Y:ℝ)):=by
   obtain ⟨M,hM⟩:=eventually_atTop.mp hprev
   exact eventually_atTop.mpr ⟨M+1,fun m hm => hM (m - 1) (by omega)⟩
  have hrat_ev:∀ᶠ m:ℕ in atTop,
    2*(y:ℝ)*Wfun ((m:ℝ) - 1) ((y:ℝ)+1)/Wfun (m:ℝ) (y:ℝ)<=1+δ :=
   (hW_rat y hy1).eventually (ge_mem_nhds (by linarith))
  have hint_ev:∀ᶠ m:ℕ in atTop,
    ((y:ℝ)*∑ j ∈ Icc 1 (m - 2),bR j (y+1)*bR (m - 1 - j) (y+1))/Wfun (m:ℝ) (y:ℝ)<=δ :=
   hint_zero.eventually (ge_mem_nhds hδ_pos)
  filter_upwards [eventually_ge_atTop 2,hprev_shift,hrat_ev,hint_ev] with m hm hp hr hi
  have hW_p:0 < Wfun m y:=hW_pos m y (by omega) hy1
  have hW_prev_p:0 < Wfun ((m - 1:ℕ):ℝ) ((y+1:ℕ):ℝ):=hW_pos (m - 1) (y+1) (by omega) (by omega)
  have hcast_m:((m - 1:ℕ):ℝ)=(m:ℝ) - 1:=by rw [Nat.cast_sub (by omega:1<=m)];simp
  have hcast_y:((y+1:ℕ):ℝ)=(y:ℝ)+1:=by push_cast;rfl
  rw [hcast_m,hcast_y] at hp hW_prev_p
  rw [hrec m y hm,add_div]
  have hfirst:2*(y:ℝ)*bR (m - 1) (y+1)/Wfun (m:ℝ) (y:ℝ) =
    (2*(y:ℝ)*Wfun ((m:ℝ) - 1) ((y:ℝ)+1)/Wfun (m:ℝ) (y:ℝ)) *
     (bR (m - 1) (y+1)/Wfun ((m:ℝ) - 1) ((y:ℝ)+1)):=by
   field_simp [hW_prev_p.ne',hW_p.ne']
  rw [hfirst]
  have hmul:(2*(y:ℝ)*Wfun ((m:ℝ) - 1) ((y:ℝ)+1)/Wfun (m:ℝ) (y:ℝ)) *
     (bR (m - 1) (y+1)/Wfun ((m:ℝ) - 1) ((y:ℝ)+1)) ≤
    (1+δ)*(1+2*η+(k:ℝ)*(η/(Y:ℝ))) :=
   mul_le_mul hr hp (div_nonneg (hb_nn _ _) hW_prev_p.le) (by positivity)
  have hbound:(1+δ)*(1+2*η+(k:ℝ)*(η/(Y:ℝ)))+δ ≤
    1+2*η+((k+1:ℕ):ℝ)*(η/(Y:ℝ)):=by
   push_cast
   have h1:1+2*η+(k:ℝ)*(η/(Y:ℝ))<=2:=by linarith
   dsimp only [δ]
   nlinarith [show ((k:ℝ)+1)*(η/(Y:ℝ))=(k:ℝ)*(η/(Y:ℝ))+4*(η/(4*(Y:ℝ))) by ring]
  linarith
theorem disproof_of_upper_abstract
  {a:ℕ->ℕ} {bR:ℕ->ℕ->ℝ} {Wfun:ℝ->ℝ->ℝ} {η:ℝ}
  (ha_eq_b:∀ n:ℕ,(a n:ℝ)=bR n 1)
  (hW_one:Tendsto (fun n:ℕ => Wfun (n:ℝ) 1/((n.factorial:ℝ)*(8/3:ℝ)^n/Real.sqrt (n:ℝ)))
   atTop (nhds (4/Real.sqrt (6*Real.pi))))
  (hupper:∀ᶠ n:ℕ in atTop,bR n 1/Wfun (n:ℝ) 1<=1+3*η)
  (hW_pos:∀ n:ℕ,1<=n->0 < Wfun (n:ℝ) 1)
  (hconst:(1+3*η)*(4/Real.sqrt (6*Real.pi)) < 1) :
  ¬ Tendsto (fun n:ℕ => (a n:ℝ)/((n.factorial:ℝ)*(8/3:ℝ)^n/Real.sqrt (n:ℝ)))
   atTop (nhds 1):=by
 intro hmain
 have hW_scaled:Tendsto (fun n:ℕ => ((1+3*η)*Wfun (n:ℝ) 1) /
   ((n.factorial:ℝ)*(8/3:ℝ)^n/Real.sqrt (n:ℝ)))
   atTop (nhds ((1+3*η)*(4/Real.sqrt (6*Real.pi)))) :=
  (hW_one.const_mul (1+3*η)).congr (fun n => by ring)
 have hle_ev:∀ᶠ n:ℕ in atTop,
   (a n:ℝ)/((n.factorial:ℝ)*(8/3:ℝ)^n/Real.sqrt (n:ℝ)) ≤
   ((1+3*η)*Wfun (n:ℝ) 1)/((n.factorial:ℝ)*(8/3:ℝ)^n/Real.sqrt (n:ℝ)):=by
  filter_upwards [eventually_ge_atTop 1,hupper] with n hn hup
  have hn_pos:(0:ℝ) < (n:ℝ):=Nat.cast_pos.mpr hn
  have hden_pos:0 < (n.factorial:ℝ)*(8/3:ℝ)^n/Real.sqrt (n:ℝ):=by positivity
  apply div_le_div_of_nonneg_right _ hden_pos.le
  rw [ha_eq_b n]
  exact (div_le_iff₀ (hW_pos n hn)).mp hup
 have hlim_le:1<=(1+3*η)*(4/Real.sqrt (6*Real.pi)) :=
  le_of_tendsto_of_tendsto hmain hW_scaled hle_ev
 linarith
end S5
namespace S6
open Finset Filter Real
open S1 (b)
open S3 (Wfun Xfun phi tOfQ deltaOfQ Bfun epsFun)
open S4 (pWeight)
private noncomputable abbrev Ucoeff (j n:ℕ):ℝ:=(S1.U_ps j).coeff n
private noncomputable abbrev cSeq (n:ℕ):ℝ:=Ucoeff 0 n
private noncomputable abbrev phSeq (n:ℕ):ℝ:=(S1.P (1/2)).coeff n
private noncomputable abbrev u1Seq (n:ℕ):ℝ:=Ucoeff 1 n
private lemma Xfun_eq (m y:ℝ):Xfun m y=m*deltaOfQ (m/y)^2:=rfl
private lemma Xfun_le_m {m y:ℝ} (hm:0<=m) (hy:0<=y):Xfun m y<=m:=by
 rw [Xfun_eq]
 have hq:0<=m/y:=div_nonneg hm hy
 have hd1:deltaOfQ (m/y)<=1:=(S3.deltaOfQ_lt_one hq).le
 have hd0:0<=deltaOfQ (m/y):=by
  have:=(S3.delta_bounds_of_q hq).1
  linarith [div_nonneg hq (by linarith:(0:ℝ)<=1+m/y)]
 have hsq:deltaOfQ (m/y)^2<=1:=by nlinarith
 nlinarith
private lemma rf_half_le_fact (n:ℕ) :
  S1.rf (1/2) n<=(n.factorial:ℝ):=by
 induction n with
 | zero => simp [S1.rf_zero]
 | succ n ih =>
  rw [S1.rf_succ,Nat.factorial_succ,Nat.cast_mul,mul_comm ((n+1:ℕ):ℝ)]
  have hnn:0<=S1.rf (1/2) n:=S1.rf_nonneg (by norm_num) n
  have hle:(1/2:ℝ)+(n:ℝ)<=((n+1:ℕ):ℝ):=by push_cast;linarith
  exact mul_le_mul ih hle (by positivity) (by positivity)
private lemma rf_half_pos (n:ℕ):0 < S1.rf (1/2) n:=by
 induction n with
 | zero => simp [S1.rf_zero]
 | succ n ih => rw [S1.rf_succ];positivity
private lemma rf_one_eq_fact (n:ℕ) :
  S1.rf 1 n=(n.factorial:ℝ):=by
 induction n with
 | zero => simp [S1.rf_zero]
 | succ n ih =>
  rw [S1.rf_succ,ih,Nat.factorial_succ,Nat.cast_mul]
  push_cast;ring
private lemma cSeq_eq (n:ℕ) :
  cSeq n=(4:ℝ)^n*S2.rf (1/2) n/(n.factorial:ℝ)/((n:ℝ)+1):=by
 dsimp only [cSeq,Ucoeff]
 rw [S1.U_ps_zero_coeff_eq_P_half,S1.P_coeff]
 rfl
private lemma cSeq_zero:cSeq 0=1:=by
 rw [cSeq_eq];simp [S2.rf]
private lemma cSeq_pos (n:ℕ):0 < cSeq n:=by
 rw [cSeq_eq]
 have hr:0 < S2.rf (1/2) n:=rf_half_pos n
 positivity
private lemma cSeq_nn (n:ℕ):0<=cSeq n:=(cSeq_pos n).le
private lemma phSeq_zero:phSeq 0=1:=S1.P_coeff_zero (1/2)
private lemma phSeq_nn (n:ℕ):0<=phSeq n:=S1.P_nonneg (by norm_num) n
private lemma phSeq_le (n:ℕ):phSeq n<=(4:ℝ)^n:=by
 dsimp only [phSeq]
 rw [S1.P_coeff,mul_div_assoc]
 have h1:S1.rf (1/2) n/(n.factorial:ℝ)<=1 :=
  (div_le_one (by positivity)).mpr (rf_half_le_fact n)
 calc
  (4:ℝ)^n*(S1.rf (1/2) n/(n.factorial:ℝ))
   ≤ (4:ℝ)^n*1:=mul_le_mul_of_nonneg_left h1 (by positivity)
  _=(4:ℝ)^n:=mul_one _
private lemma cSeq_le (n:ℕ):cSeq n<=(4:ℝ)^n:=by
 dsimp only [cSeq,Ucoeff]
 rw [S1.U_ps_zero_coeff_eq_P_half]
 exact (div_le_self (phSeq_nn n) (by linarith [Nat.cast_nonneg (α:=ℝ) n])).trans (phSeq_le n)
private lemma cSeq_conv (n:ℕ) :
  cSeq (n+1)=∑ k ∈ range (n+1),cSeq k*cSeq (n - k):=by
 dsimp only [cSeq,Ucoeff]
 conv_lhs => rw [S1.U_ps_zero_eq]
 rw [map_add,PowerSeries.coeff_one,if_neg (Nat.succ_ne_zero n),zero_add,
  PowerSeries.coeff_succ_X_mul,pow_two,PowerSeries.coeff_mul,
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
private lemma phSeq_sq (n:ℕ) :
  ∑ k ∈ range (n+1),phSeq k*phSeq (n - k)=(4:ℝ)^n:=by
 have hm:(S1.P (1/2)*S1.P (1/2)).coeff n =
   (S1.P 1).coeff n:=by
  rw [S1.P_mul];congr 2;norm_num
 rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hm
 rw [hm,S1.P_coeff,rf_one_eq_fact,mul_div_cancel_right₀ _ (by positivity)]
private lemma u1Seq_eq (n:ℕ) :
  u1Seq n=∑ k ∈ range (n+1),
   (if k=0 then 0 else phSeq k)*(((n - k+1:ℕ):ℝ)*cSeq (n - k+1)):=by
 dsimp only [u1Seq,Ucoeff]
 rw [S1.U_ps_functional 1 le_rfl]
 simp only [Nat.sub_self,show Icc 1 0=∅ by decide,sum_empty,mul_zero,add_zero,
  show Icc 1 1={1} by decide,sum_singleton,Nat.factorial_one,Nat.cast_one,inv_one,
  map_one,one_mul,Function.iterate_one]
 rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 apply Finset.sum_congr rfl;intro k _
 have h1:(S1.P (1/2) - 1).coeff k=if k=0 then 0 else phSeq k:=by
  rw [map_sub,PowerSeries.coeff_one]
  split_ifs with hk
  ·
   subst hk;rw [S1.P_coeff_zero,sub_self]
  ·
   rw [sub_zero]
 rw [h1,PowerSeries.coeff_derivative]
 dsimp only [cSeq,Ucoeff];push_cast;ring
private lemma u1Seq_zero:u1Seq 0=0:=by
 rw [u1Seq_eq];simp
private lemma Ucoeff_le (j n:ℕ) (hj:1<=j) :
  Ucoeff j n ≤
   (2:ℝ)^(j+1)*S1.A j *
    ((4:ℝ)^n*S2.rf ((3*(j:ℝ) - 1)/2) n/(n.factorial:ℝ)) +
   (1/25:ℝ)*(100:ℝ)^j*((j - 1).factorial:ℝ) *
    ((4:ℝ)^n*S2.rf ((3*(j:ℝ) - 2)/2) n/(n.factorial:ℝ)):=by
 have h:=(S1.U_V_ps_le j hj).1 n
 simp only [map_add,PowerSeries.coeff_C_mul,S1.P_coeff] at h
 exact h
private lemma bR_split (m y:ℕ) (hm:2<=m) :
  b m y=(∑ s ∈ Icc 1 (m/2),2*(y:ℝ)*b (s - 1) (y+1)*b (m - s) (y+1)) +
   (if Odd m then (y:ℝ)*(b (m/2) (y+1))^2 else 0):=by
 rw [S1.b_split m y hm,Finset.mul_sum]
 congr 1
 ·
  apply Finset.sum_congr rfl;intro s _;ring
 ·
  split_ifs with ho
  ·
   obtain ⟨k,rfl⟩:=ho
   have h1:(2*k+1 - 1)/2=(2*k+1)/2:=by omega
   rw [h1]
  ·
   rfl
private lemma bR_rec (m y:ℕ) (hm:2<=m) :
  b m y=2*(y:ℝ)*b (m - 1) (y+1) +
   (y:ℝ)*∑ j ∈ Icc 1 (m - 2),b j (y+1)*b (m - 1 - j) (y+1):=by
 obtain ⟨r,rfl⟩:∃ r,m=r+2:=⟨m - 2,by omega⟩
 rw [show r+2=(r+1)+1 by omega,S1.b_succ]
 rw [Finset.sum_range_succ',Finset.sum_range_succ]
 simp only [Nat.sub_zero,S1.b_zero,one_mul,mul_one,
  show r+1 - (r+1)=0 by omega,show r+1+1 - 1=r+1 by omega,
  show r+1+1 - 2=r by omega]
 have hre:∑ k ∈ range r,b (k+1) (y+1)*b (r+1 - (k+1)) (y+1) =
   ∑ j ∈ Icc 1 r,b j (y+1)*b (r+1 - j) (y+1):=by
  refine Finset.sum_nbij (fun k => k+1) ?_ ?_ ?_ ?_
  ·
   intro k hk;rw [mem_range] at hk;rw [mem_Icc];omega
  ·
   intro k1 _ k2 _ h;dsimp only at h;omega
  ·
   intro j hj;simp only [Finset.mem_coe,mem_Icc] at hj
   exact ⟨j - 1,Finset.mem_coe.mpr (mem_range.mpr (by omega)),by dsimp only;omega⟩
  ·
   intro _ _;rfl
 rw [hre];ring
private lemma bR_one (y:ℕ):b 1 y=(y:ℝ):=by
 rw [S1.b_succ 0 y];simp [S1.b_zero]
private lemma bR_ge_catalan (m y:ℕ) :
  (y:ℝ)^m*cSeq m<=b m (y+1):=by
 rw [S1.b_eq_sum_U,Finset.sum_range_succ']
 simp only [Nat.sub_zero]
 have hrest:0<=∑ j ∈ range m,((y+1:ℕ):ℝ)^(m - (j+1))*Ucoeff (j+1) (m - (j+1)) :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (S1.U_ps_nonneg _ _)
 have hpow:(y:ℝ)^m<=((y+1:ℕ):ℝ)^m :=
  pow_le_pow_left₀ (Nat.cast_nonneg y) (by exact_mod_cast Nat.le_succ y) m
 have h0:(y:ℝ)^m*cSeq m<=((y+1:ℕ):ℝ)^m*cSeq m :=
  mul_le_mul_of_nonneg_right hpow (cSeq_nn m)
 linarith
private lemma Astar_le {s:ℕ} (hs:2<=s) :
  ((s:ℝ) - 1)+u1Seq (s - 2)/cSeq (s - 1)<=5*(s:ℝ)^(3/2:ℝ):=by
 have hs_pos:(0:ℝ) < (s:ℝ):=Nat.cast_pos.mpr (by omega)
 have hu1:=Ucoeff_le 1 (s - 2) le_rfl
 simp only [Nat.reduceAdd,pow_one,Nat.sub_self,Nat.factorial_zero,Nat.cast_one,mul_one,
  S1.A] at hu1
 have h1:(3 - 1:ℝ)/2=1:=by norm_num
 have h2:(3 - 2:ℝ)/2=1/2:=by norm_num
 rw [h1,h2] at hu1
 have hrf1:S2.rf 1 (s - 2)=((s - 2).factorial:ℝ):=rf_one_eq_fact (s - 2)
 have hrf2:S2.rf (1/2) (s - 2)<=((s - 2).factorial:ℝ):=rf_half_le_fact (s - 2)
 have hfac_pos:(0:ℝ) < ((s - 2).factorial:ℝ):=by positivity
 have hu1_le:u1Seq (s - 2)<=8*(4:ℝ)^(s - 2):=by
  have ha:(4:ℝ)^(s - 2)*S2.rf 1 (s - 2)/((s - 2).factorial:ℝ)=(4:ℝ)^(s - 2):=by
   rw [hrf1,mul_div_cancel_right₀ _ hfac_pos.ne']
  have hb:(4:ℝ)^(s - 2)*S2.rf (1/2) (s - 2)/((s - 2).factorial:ℝ)<=(4:ℝ)^(s - 2):=by
   rw [mul_div_assoc]
   exact (mul_le_mul_of_nonneg_left ((div_le_one hfac_pos).mpr hrf2) (by positivity)).trans (by rw [mul_one])
  dsimp only [u1Seq];linarith
 have hc_lo:2*(4:ℝ)^(s - 2)/(s:ℝ)^(3/2:ℝ)<=cSeq (s - 1):=by
  rw [cSeq_eq]
  have hcl:=S2.catalan_lower (s - 1)
  have hs_eq:((s - 1:ℕ):ℝ)+1=(s:ℝ):=by
   have:s - 1+1=s:=by omega
   exact_mod_cast this
  rw [hs_eq] at hcl ⊢
  have h4:(4:ℝ)^(s - 1)=4*(4:ℝ)^(s - 2):=by
   rw [show s - 1=(s - 2)+1 by omega,pow_succ']
  rw [h4]
  calc
   2*(4:ℝ)^(s - 2)/(s:ℝ)^(3/2:ℝ)
    = (4*(4:ℝ)^(s - 2))*((1/2:ℝ)/(s:ℝ)^(3/2:ℝ)):=by ring
   _<=(4*(4:ℝ)^(s - 2))*(S2.rf (1/2) (s - 1)/((s - 1).factorial:ℝ)/(s:ℝ)) :=
     mul_le_mul_of_nonneg_left hcl (by positivity)
   _=4*(4:ℝ)^(s - 2)*S2.rf (1/2) (s - 1)/((s - 1).factorial:ℝ)/(s:ℝ):=by ring
 have hdiv_le:u1Seq (s - 2)/cSeq (s - 1)<=4*(s:ℝ)^(3/2:ℝ):=by
  rw [div_le_iff₀ (cSeq_pos (s - 1))]
  have h1:=mul_le_mul_of_nonneg_left hc_lo (by positivity:(0:ℝ)<=4*(s:ℝ)^(3/2:ℝ))
  have hne:(s:ℝ)^(3/2:ℝ)≠0:=(Real.rpow_pos_of_pos hs_pos _).ne'
  have h2:4*(s:ℝ)^(3/2:ℝ)*(2*(4:ℝ)^(s - 2)/(s:ℝ)^(3/2:ℝ))=8*(4:ℝ)^(s - 2):=by
   field_simp [hne];ring
  linarith
 have hs_le:(s:ℝ) - 1<=(s:ℝ)^(3/2:ℝ):=by
  have hs1:(1:ℝ)<=(s:ℝ):=by exact_mod_cast (by omega:1<=s)
  have h3:(s:ℝ)<=(s:ℝ)^(3/2:ℝ):=by
   conv_lhs => rw [← Real.rpow_one (s:ℝ)]
   exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
  linarith
 linarith
private lemma pow_le_fact_mul_exp {x:ℝ} (hx:0<=x) (n:ℕ) :
  x^n<=(n.factorial:ℝ)*Real.exp x:=by
 have h:=Real.sum_le_exp_of_nonneg hx (n+1)
 have hsingle:x^n/(n.factorial:ℝ)<=∑ i ∈ range (n+1),x^i/(i.factorial:ℝ) :=
  Finset.single_le_sum (f:=fun i => x^i/(i.factorial:ℝ)) (fun i _ => by positivity)
   (mem_range.mpr (Nat.lt_succ_self n))
 have hle:=(div_le_iff₀ (by positivity:(0:ℝ) < (n.factorial:ℝ))).mp (hsingle.trans h)
 linarith [mul_comm (Real.exp x) (n.factorial:ℝ)]
private lemma exp_le_quad {x:ℝ} (hx : |x| ≤ 1/2) :
  Real.exp x<=1+x+x^2:=by
 have h:=Real.exp_bound (show |x| ≤ 1 by linarith) (show 0 < 2 by norm_num)
 simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,pow_zero,
  Nat.factorial_zero,Nat.cast_one,div_one,pow_one,Nat.factorial_one,Nat.factorial_two,
  Nat.cast_ofNat] at h
 have h1:=(abs_le.mp h).2
 rw [sq_abs] at h1
 nlinarith [sq_nonneg x]
private lemma exp_ge_one_add (x:ℝ):1+x<=Real.exp x:=by
 linarith [Real.add_one_le_exp x]
private lemma t_div_y_le {m y:ℝ} (hm:0 < m) (hy:0 < y) :
  tOfQ (m/y)/y<=(3/2:ℝ)*deltaOfQ (m/y)^3/Xfun m y:=by
 have hq:0 < m/y:=div_pos hm hy
 set d:=deltaOfQ (m/y)
 set t:=tOfQ (m/y)
 have hd0:0 < d:=S3.deltaOfQ_pos hq
 have hd1:d < 1:=S3.deltaOfQ_lt_one hq.le
 have ht0:0 < t:=S3.tOfQ_pos hq
 have hqeq:=S3.q_eq_delta_formula hq
 have h1d2:1 - d^2=t*(1+d):=by dsimp only [d,t,S3.deltaOfQ];ring
 change m/y=d*(2+d)/(2*(1 - d^2)) at hqeq
 rw [h1d2] at hqeq
 have hty:t/y=d*(2+d)/(2*(1+d)*m):=by
  have hne1:2*(t*(1+d))≠0:=by positivity
  field_simp [hy.ne',hm.ne',ht0.ne',(show 1+d≠0 by linarith)] at hqeq ⊢
  linarith
 rw [hty,Xfun_eq]
 change d*(2+d)/(2*(1+d)*m)<=(3/2:ℝ)*d^3/(m*d^2)
 rw [div_le_div_iff₀ (by positivity) (by positivity)]
 have h2d:2+d<=3*(1+d):=by linarith
 have hmd:0 < m*d^3:=by positivity
 calc
  d*(2+d)*(m*d^2)=(2+d)*(m*d^3):=by ring
  _<=(3*(1+d))*(m*d^3):=mul_le_mul_of_nonneg_right h2d hmd.le
  _=(3/2:ℝ)*d^3*(2*(1+d)*m):=by ring
private lemma delta_cube_le {m y K:ℝ} (hm:0 < m) (hy:0 < y) (hX:Xfun m y<=K) :
  deltaOfQ (m/y)^3<=4*K/y:=by
 have hq:0 < m/y:=div_pos hm hy
 set d:=deltaOfQ (m/y)
 have hd0:0 < d:=S3.deltaOfQ_pos hq
 have hq_ge:d/2<=m/y:=by
  have h:=(S3.delta_bounds_of_q hq.le).2
  rw [le_div_iff₀ (by positivity)] at h
  have:d<=2*(m/y):=by nlinarith
  linarith
 have hm_ge:y*d/2<=m:=by linarith [(le_div_iff₀ hy).mp hq_ge]
 have hX_ge:y*d^3/2<=Xfun m y:=by
  rw [Xfun_eq]
  have h:=mul_le_mul_of_nonneg_right hm_ge (sq_nonneg d)
  linarith [show y*d/2*d^2=y*d^3/2 by ring]
 rw [le_div_iff₀ hy]
 have hK0:0<=K:=by linarith [show 0<=y*d^3/2 by positivity]
 linarith [mul_comm (d^3) y]
private lemma q_le_d_mul {q:ℝ} (hq:0 < q) (hd:deltaOfQ q<=1/4) :
  q<=deltaOfQ q*(1+2*deltaOfQ q)∧q<=2*deltaOfQ q:=by
 set d:=deltaOfQ q
 have hd0:0 < d:=S3.deltaOfQ_pos hq
 have hqeq:=S3.q_eq_delta_formula hq
 change q=d*(2+d)/(2*(1 - d^2)) at hqeq
 have hden:0 < 2*(1 - d^2):=by nlinarith
 rw [hqeq]
 constructor
 ·
  rw [div_le_iff₀ hden]
  have hd2:4*d^2<=1:=by nlinarith
  have hd3:4*d^3<=d:=by
   have:=mul_le_mul_of_nonneg_right hd2 hd0.le
   linarith [show 4*d^2*d=4*d^3 by ring]
  have h1:2+d<=(1+2*d)*(2*(1 - d^2)):=by nlinarith
  calc
   d*(2+d)<=d*((1+2*d)*(2*(1 - d^2))):=mul_le_mul_of_nonneg_left h1 hd0.le
   _=d*(1+2*d)*(2*(1 - d^2)):=by ring
 ·
  rw [div_le_iff₀ hden]
  have h1:2+d<=2*(2*(1 - d^2)):=by nlinarith
  calc
   d*(2+d)<=d*(2*(2*(1 - d^2))):=mul_le_mul_of_nonneg_left h1 hd0.le
   _=2*d*(2*(1 - d^2)):=by ring
set_option maxHeartbeats 800000 in
private lemma boundary_and_small_env {K:ℝ} (hK:(32:ℝ)*10^10<=K) :
  ∃ Y:ℕ,100<=Y ∧
   (∀ m y:ℕ,Y<=y->1<=m->K/32<=Xfun m y->Xfun m y<=K →
    b m y/Wfun m y<=1+(1/50:ℝ)) ∧
   (∀ r y:ℕ,Y<=y->1<=r->Xfun r y<=K/32 →
    b r y<=(10^24:ℝ)*((1+Xfun r y)/(r:ℝ)^(3/2:ℝ))*Real.exp (phi r y)):=by
 have hK_pos:0 < K:=by linarith
 have hKlo_pos:0 < K/32:=by linarith
 obtain ⟨Yw,hYw1,hYw⟩:=S3.W_boundary_lower hKlo_pos (show K/32<=K by linarith) (by norm_num:(0:ℝ) < 1/400) (by norm_num)
 let E_K:ℝ:=Real.exp (20000*K)
 let d0:ℝ:=min (1/4:ℝ) (1/((10^8:ℝ)*(K+1)*E_K))
 have hd0_pos:0 < d0:=lt_min (by norm_num) (by positivity)
 let Y:ℕ:=max (max Yw 100) (Nat.ceil (4*K/d0^3)+1)
 have hY100:100<=Y:=le_trans (le_max_right Yw 100) (le_max_left _ _)
 have hY_Yw:Yw<=Y:=le_trans (le_max_left Yw 100) (le_max_left _ _)
 have hY_d:∀ m y:ℕ,Y<=y->1<=m->Xfun m y<=K->deltaOfQ ((m:ℝ)/(y:ℝ))<=d0:=by
  intro m y hy hm hXK
  have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr hm
  have hy_pos:(0:ℝ) < (y:ℝ):=Nat.cast_pos.mpr (by omega)
  have hcube:=delta_cube_le hm_pos hy_pos hXK
  have hy_ge:4*K/d0^3<=(y:ℝ):=by
   have h1:Nat.ceil (4*K/d0^3)+1<=y:=le_trans (le_max_right _ _) hy
   have h2:(Nat.ceil (4*K/d0^3):ℝ)<=(y:ℝ):=by exact_mod_cast (by omega:Nat.ceil (4*K/d0^3)<=y)
   exact (Nat.le_ceil _).trans h2
  have hd3:deltaOfQ ((m:ℝ)/(y:ℝ))^3<=d0^3:=by
   refine hcube.trans ?_
   rw [div_le_iff₀ hy_pos]
   have:=(div_le_iff₀ (pow_pos hd0_pos 3)).mp hy_ge;linarith
  by_contra hgt;push Not at hgt
  linarith [pow_lt_pow_left₀ hgt hd0_pos.le (by norm_num:3≠0)]
 have hmaster_prep:∀ m y:ℕ,Y<=y->1<=m->Xfun m y<=K →
   let X:=Xfun (m:ℝ) (y:ℝ)
   let z:=(m:ℝ)^(3/2:ℝ)/(y:ℝ)
   z^2<=X+1/20000∧z^2<=(1+1/10000)*X ∧
   Real.exp (z^2/3)<=(1+1/10000)*Real.exp (X/3) ∧
   Real.sqrt Real.pi*((m:ℝ)/(y:ℝ))*(100*(1+100*z)*Real.exp ((100*z)^2))<=1/1000:=by
  intro m y hy hm hXK
  dsimp only
  set X:=Xfun (m:ℝ) (y:ℝ)
  set z:=(m:ℝ)^(3/2:ℝ)/(y:ℝ)
  set d:=deltaOfQ ((m:ℝ)/(y:ℝ))
  have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr hm
  have hy_pos:(0:ℝ) < (y:ℝ):=Nat.cast_pos.mpr (by omega)
  have hq_pos:0 < (m:ℝ)/(y:ℝ):=div_pos hm_pos hy_pos
  have hd0_p:0 < d:=S3.deltaOfQ_pos hq_pos
  have hd_le:d<=d0:=hY_d m y hy hm hXK
  have hd_q:d<=1/4:=hd_le.trans (min_le_left _ _)
  have hd_small:d<=1/((10^8:ℝ)*(K+1)*E_K):=hd_le.trans (min_le_right _ _)
  obtain ⟨hq1,hq2⟩:=q_le_d_mul hq_pos hd_q
  have hz2_eq:z^2=(m:ℝ)*((m:ℝ)/(y:ℝ))^2:=by
   dsimp only [z];rw [div_pow,← Real.rpow_natCast ((m:ℝ)^(3/2:ℝ)),← Real.rpow_mul hm_pos.le]
   norm_num;ring
  have hX_eq:X=(m:ℝ)*d^2:=rfl
  have hz2_le_mul:z^2<=(1+5*d)*X:=by
   rw [hz2_eq,hX_eq]
   have hsq:((m:ℝ)/(y:ℝ))^2<=(d*(1+2*d))^2 :=
    pow_le_pow_left₀ hq_pos.le hq1 2
   have h15:(1+2*d)^2<=1+5*d:=by nlinarith
   calc
    (m:ℝ)*((m:ℝ)/(y:ℝ))^2
     ≤ (m:ℝ)*(d*(1+2*d))^2:=mul_le_mul_of_nonneg_left hsq hm_pos.le
    _=(1+2*d)^2*((m:ℝ)*d^2):=by ring
    _<=(1+5*d)*((m:ℝ)*d^2):=mul_le_mul_of_nonneg_right h15 (by positivity)
  have hE_ge1:(1:ℝ)<=E_K:=Real.one_le_exp (by positivity)
  have h5d_K:5*d*K<=1/20000:=by
   have h1:d*(K+1)<=1/(10^8:ℝ):=by
    have h2:=(le_div_iff₀ (by positivity:0 < (10^8:ℝ)*(K+1)*E_K)).mp hd_small
    rw [le_div_iff₀ (by norm_num:(0:ℝ) < 10^8)]
    nlinarith [mul_nonneg hd0_p.le (by positivity:0<=K+1)]
   nlinarith [hd0_p]
  have h5d:5*d<=1/10000:=by
   have:1<=K:=by linarith
   nlinarith [hd0_p]
  have hX_nn:0<=X:=by rw [hX_eq];positivity
  have hz2_add:z^2<=X+1/20000:=by nlinarith
  have hz2_mul:z^2<=(1+1/10000)*X:=by nlinarith
  have hexp_rat:Real.exp (z^2/3)<=(1+1/10000)*Real.exp (X/3):=by
   have h1:Real.exp (z^2/3)<=Real.exp (X/3+1/60000):=Real.exp_le_exp.mpr (by linarith)
   rw [Real.exp_add] at h1
   have h2:Real.exp (1/60000:ℝ)<=1+1/10000:=by
    have:=exp_le_quad (x:=1/60000) (by rw [abs_of_pos (by norm_num)];norm_num)
    linarith
   exact h1.trans (by rw [mul_comm];exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  have hz_nn:0<=z:=by dsimp only [z];positivity
  have hz2_2K:z^2<=2*K:=by linarith
  have hz_le_2K:z<=2*K:=by
   by_cases hz1:z<=1
   ·
    linarith
   ·
    push Not at hz1;nlinarith
  have hexp_z:Real.exp ((100*z)^2)<=E_K :=
   Real.exp_le_exp.mpr (by show (100*z)^2<=20000*K;nlinarith)
  have hpi_le:Real.sqrt Real.pi<=2:=by
   rw [Real.sqrt_le_iff];exact ⟨by norm_num,by linarith [Real.pi_lt_four]⟩
  have herr:Real.sqrt Real.pi*((m:ℝ)/(y:ℝ))*(100*(1+100*z)*Real.exp ((100*z)^2))<=1/1000:=by
   have ha:Real.sqrt Real.pi*((m:ℝ)/(y:ℝ))<=4*d:=by nlinarith [hq2,hpi_le,hq_pos]
   have hb:100*(1+100*z)*Real.exp ((100*z)^2)<=20000*(K+1)*E_K:=by
    have h1:100*(1+100*z)<=20000*(K+1):=by linarith
    exact mul_le_mul h1 hexp_z (Real.exp_pos _).le (by positivity)
   have hc:=mul_le_mul ha hb (by positivity) (by positivity)
   have hd_prod:d*((K+1)*E_K)<=1/(10^8:ℝ):=by
    have h2:=(le_div_iff₀ (by positivity:0 < (10^8:ℝ)*(K+1)*E_K)).mp hd_small
    rw [le_div_iff₀ (by norm_num:(0:ℝ) < 10^8)];linarith
   have:4*d*(20000*(K+1)*E_K)=80000*(d*((K+1)*E_K)):=by ring
   have hnum:(80000:ℝ)*(1/(10^8:ℝ))<=1/1000:=by norm_num
   linarith
  exact ⟨hz2_add,hz2_mul,hexp_rat,herr⟩
 refine ⟨Y,hY100,?_,?_⟩
 ·
  intro m y hy hm hXlo hXhi
  have hy1:1<=y:=by omega
  have hbm:=S2.b_master_upper S1.b_eq_sum_U cSeq_eq Ucoeff_le
   (by simp [S1.A]) S1.A_nonneg S1.A_le_sharp m y hm hy1
  obtain ⟨hz2_add,hz2_mul,hexp_rat,herr⟩:=hmaster_prep m y hy hm hXhi
  have hWl:=hYw m y (le_trans hY_Yw hy) hm hXlo hXhi
  set X:=Xfun (m:ℝ) (y:ℝ)
  set z:=(m:ℝ)^(3/2:ℝ)/(y:ℝ)
  have hX_ge:(10^10:ℝ)<=X:=by linarith
  have hX_pos:0 < X:=by linarith
  have hz_nn:0<=z:=by dsimp only [z];positivity
  have hz2_le2X:z^2<=2*X:=by linarith
  have hz_le2X:z<=2*X:=by
   by_cases h1:z<=1
   ·
    linarith
   ·
    push Not at h1;nlinarith
  have hpoly:1+Real.sqrt Real.pi*z+(∑ j ∈ Icc 2 24,S2.M_coeff j*z^j)+1/1000 ≤
    (1/1000:ℝ)*(4*X*Real.exp (X/3)):=by
   have hexp16:(X/3)^16<=((16:ℕ).factorial:ℝ)*Real.exp (X/3) :=
    pow_le_fact_mul_exp (by positivity) 16
   have hX12_le:X^12<=(10^(-18:ℤ):ℝ)*(X*Real.exp (X/3)):=by
    have hfac:((16:ℕ).factorial:ℝ)*(3:ℝ)^16<=10^22:=by norm_num [Nat.factorial]
    have hX5:(10^50:ℝ)<=X^5:=by
     have:=pow_le_pow_left₀ (by norm_num:(0:ℝ)<=10^10) hX_ge 5
     rw [← pow_mul] at this;exact this
    have h1:X^16<=(10^22:ℝ)*Real.exp (X/3):=by
     rw [div_pow] at hexp16
     have:=(div_le_iff₀ (by norm_num:(0:ℝ) < (3:ℝ)^16)).mp hexp16
     nlinarith [Real.exp_pos (X/3)]
    have hX5_mul:X^12*(10^50:ℝ)<=X^17:=by
     have:X^17=X^12*X^5:=by ring
     rw [this];exact mul_le_mul_of_nonneg_left hX5 (by positivity)
    have h17:X^17<=(10^22:ℝ)*(X*Real.exp (X/3)):=by
     have:X^17=X*X^16:=by ring
     rw [this];nlinarith [hX_pos]
    have hcomb:X^12*(10^50:ℝ)<=(10^22:ℝ)*(X*Real.exp (X/3)):=hX5_mul.trans h17
    norm_num;nlinarith [Real.exp_pos (X/3)]
   have hsum_le:∑ j ∈ Icc 2 24,S2.M_coeff j*z^j<=(10^13:ℝ)*X^12:=by
    have hterm:∀ j ∈ Icc 2 24,S2.M_coeff j*z^j<=(2*(2:ℝ)^24)*((2*X)^12):=by
     intro j hj;rw [mem_Icc] at hj
     have hM:=(S2.M_coeff_le_pow hj.1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num:(3/2:ℝ)<=2) j) (by norm_num))
     have hM2:S2.M_coeff j<=2*(2:ℝ)^24 :=
      hM.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num:(1:ℝ)<=2) hj.2) (by norm_num))
     have hzj:z^j<=(2*X)^12:=by
      have h2X1:(1:ℝ)<=2*X:=by linarith
      have hz_le_sqrt:z^j<=(max 1 z)^24 :=
       (pow_le_pow_left₀ hz_nn (le_max_right 1 z) j).trans (pow_le_pow_right₀ (le_max_left 1 z) hj.2)
      have hmax2:(max 1 z)^2<=2*X:=by
       rcases le_total 1 z with h1z | hz1
       ·
        rw [max_eq_right h1z];exact hz2_le2X
       ·
        rw [max_eq_left hz1];norm_num;linarith
      calc
       z^j<=(max 1 z)^24:=hz_le_sqrt
       _=((max 1 z)^2)^12:=by ring
       _<=(2*X)^12:=pow_le_pow_left₀ (by positivity) hmax2 12
     exact mul_le_mul hM2 hzj (pow_nonneg hz_nn j) (by positivity)
    have hs:=Finset.sum_le_sum hterm
    rw [Finset.sum_const,show (Icc 2 24).card=23 by decide,nsmul_eq_mul] at hs
    push_cast at hs
    refine hs.trans ?_
    rw [mul_pow]
    have hconst:(23:ℝ)*(2*(2:ℝ)^24)*(2:ℝ)^12<=10^13:=by norm_num
    calc
     (23:ℝ)*(2*(2:ℝ)^24*((2:ℝ)^12*X^12))
      = ((23:ℝ)*(2*(2:ℝ)^24)*(2:ℝ)^12)*X^12:=by ring
     _<=(10^13:ℝ)*X^12:=mul_le_mul_of_nonneg_right hconst (pow_nonneg hX_pos.le 12)
   have h1_le:1+Real.sqrt Real.pi*z+1/1000<=(10^13:ℝ)*X^12:=by
    have hpi:Real.sqrt Real.pi<=2:=by rw [Real.sqrt_le_iff];exact ⟨by norm_num,by linarith [Real.pi_lt_four]⟩
    have hX12_big:X<=X^12:=by
     conv_lhs => rw [← pow_one X]
     exact pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith [hz_le2X,hpi,hX_ge]
   have htot:=add_le_add h1_le hsum_le
   have hnum:(2*(10^13:ℝ))*(10^(-18:ℤ):ℝ)<=4/1000:=by norm_num
   have hXE_pos:0 < X*Real.exp (X/3):=by positivity
   calc
    1+Real.sqrt Real.pi*z+(∑ j ∈ Icc 2 24,S2.M_coeff j*z^j)+1/1000
     = (1+Real.sqrt Real.pi*z+1/1000)+(∑ j ∈ Icc 2 24,S2.M_coeff j*z^j):=by ring
    _<=2*(10^13:ℝ)*X^12:=by linarith
    _<=2*(10^13:ℝ)*((10^(-18:ℤ):ℝ)*(X*Real.exp (X/3))) :=
      mul_le_mul_of_nonneg_left hX12_le (by positivity)
    _=(2*(10^13:ℝ)*(10^(-18:ℤ):ℝ))*(X*Real.exp (X/3)):=by ring
    _<=(4/1000:ℝ)*(X*Real.exp (X/3)):=mul_le_mul_of_nonneg_right hnum hXE_pos.le
    _=(1/1000:ℝ)*(4*X*Real.exp (X/3)):=by ring
  have hmain_term:(101/100:ℝ)*4*z^2*Real.exp (z^2/3) ≤
    (1011/1000:ℝ)*(4*X*Real.exp (X/3)):=by
   have h1:=mul_le_mul hz2_mul hexp_rat (Real.exp_pos _).le (by positivity)
   have h2:(101/100:ℝ)*((1+1/10000)*(1+1/10000))<=1011/1000:=by norm_num
   have hXE:0<=4*X*Real.exp (X/3):=by positivity
   calc
    (101/100:ℝ)*4*z^2*Real.exp (z^2/3)
     = (101/100:ℝ)*4*(z^2*Real.exp (z^2/3)):=by ring
    _<=(101/100:ℝ)*4*(((1+1/10000)*X)*((1+1/10000)*Real.exp (X/3))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _=((101/100:ℝ)*((1+1/10000)*(1+1/10000)))*(4*X*Real.exp (X/3)):=by ring
    _<=(1011/1000:ℝ)*(4*X*Real.exp (X/3)):=mul_le_mul_of_nonneg_right h2 hXE
  have hpref_nn:0<=(4*(y:ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ)):=by positivity
  have hb_le:b m y<=((4*(y:ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
    ((1012/1000:ℝ)*(4*X*Real.exp (X/3))):=by
   refine hbm.trans (mul_le_mul_of_nonneg_left ?_ hpref_nn)
   linarith
  have hW_pos:0 < Wfun (m:ℝ) (y:ℝ):=S3.Wfun_pos (Nat.cast_pos.mpr hy1)
  rw [div_le_iff₀ hW_pos]
  have hratio:(1012/1000:ℝ)<=(1+1/50:ℝ)*(1 - 1/400:ℝ):=by norm_num
  calc
   b m y
    ≤ (1012/1000:ℝ)*(((4*(y:ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
      (4*X*Real.exp (X/3))):=by linarith
   _<=((1+1/50:ℝ)*(1 - 1/400:ℝ))*(((4*(y:ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
      (4*X*Real.exp (X/3))):=mul_le_mul_of_nonneg_right hratio (by positivity)
   _=(1+1/50:ℝ)*((1 - 1/400:ℝ)*((4*(y:ℝ))^m/(Real.sqrt Real.pi*(m:ℝ)^(3/2:ℝ))) *
      (4*X*Real.exp (X/3))):=by ring
   _<=(1+1/50:ℝ)*Wfun (m:ℝ) (y:ℝ):=mul_le_mul_of_nonneg_left hWl (by norm_num)
 ·
  intro r y hy hr hXle
  have hy1:1<=y:=by omega
  have hr_pos:(0:ℝ) < (r:ℝ):=Nat.cast_pos.mpr hr
  have hy_pos:(0:ℝ) < (y:ℝ):=Nat.cast_pos.mpr hy1
  have hXK:Xfun (r:ℝ) (y:ℝ)<=K:=hXle.trans (by linarith)
  have hbm:=S2.b_master_upper S1.b_eq_sum_U cSeq_eq Ucoeff_le
   (by simp [S1.A]) S1.A_nonneg S1.A_le_sharp r y hr hy1
  obtain ⟨hz2_add,hz2_mul,hexp_rat,herr⟩:=hmaster_prep r y hy hr hXK
  set X:=Xfun (r:ℝ) (y:ℝ)
  set z:=(r:ℝ)^(3/2:ℝ)/(y:ℝ)
  have hz_nn:0<=z:=by dsimp only [z];positivity
  have hX_nn:0<=X:=by dsimp only [X];rw [Xfun_eq];positivity
  have hphi_exp:(4*(y:ℝ))^r*Real.exp (X/3)<=Real.exp (phi (r:ℝ) (y:ℝ)):=by
   have h:=Real.exp_le_exp.mpr (S3.phi_ge_X_div_three hr_pos hy_pos)
   rwa [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by positivity:0 < 4*(y:ℝ))] at h
  have hexp_z2:Real.exp (z^2/3)<=2*Real.exp (X/3):=by linarith [Real.exp_pos (X/3)]
  have hz24_le:z^24<=(3*10^14:ℝ)*Real.exp (z^2/3):=by
   have h12:=pow_le_fact_mul_exp (x:=z^2/3) (by positivity) 12
   rw [div_pow,show (z^2)^12=z^24 by ring] at h12
   have h2:=(div_le_iff₀ (by norm_num:(0:ℝ) < (3:ℝ)^12)).mp h12
   have hnum:((12:ℕ).factorial:ℝ)*(3:ℝ)^12<=3*10^14:=by norm_num [Nat.factorial]
   nlinarith [Real.exp_pos (z^2/3)]
  have hsum_le:∑ j ∈ Icc 2 24,S2.M_coeff j*z^j ≤
    (3*10^23:ℝ)*Real.exp (z^2/3):=by
   have hterm:∀ j ∈ Icc 2 24,S2.M_coeff j*z^j ≤
     (2*(2:ℝ)^24)*(1+z^24):=by
    intro j hj;rw [mem_Icc] at hj
    have hM:=((S2.M_coeff_le_pow hj.1).trans
     (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num:(3/2:ℝ)<=2) j) (by norm_num))).trans
     (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num:(1:ℝ)<=2) hj.2) (by norm_num))
    have hzj:z^j<=1+z^24:=by
     rcases le_total z 1 with hz1 | h1z
     ·
      have:z^j<=1:=pow_le_one₀ hz_nn hz1
      linarith [pow_nonneg hz_nn 24]
     ·
      have:z^j<=z^24:=pow_le_pow_right₀ h1z hj.2
      linarith
    exact mul_le_mul hM hzj (pow_nonneg hz_nn j) (by positivity)
   have hs:=Finset.sum_le_sum hterm
   rw [Finset.sum_const,show (Icc 2 24).card=23 by decide,nsmul_eq_mul] at hs
   have h1e:(1:ℝ)<=Real.exp (z^2/3):=Real.one_le_exp (by positivity)
   have hnum:(23:ℝ)*(2*(2:ℝ)^24)*(1+3*10^14)<=3*10^23:=by norm_num
   calc
    ∑ j ∈ Icc 2 24,S2.M_coeff j*z^j
     ≤ (23:ℝ)*(2*(2:ℝ)^24*(1+z^24)):=hs
    _<=(23:ℝ)*(2*(2:ℝ)^24*((1+3*10^14:ℝ)*Real.exp (z^2/3))):=by
      have:1+z^24<=(1+3*10^14)*Real.exp (z^2/3):=by linarith
      nlinarith
    _=((23:ℝ)*(2*(2:ℝ)^24)*(1+3*10^14))*Real.exp (z^2/3):=by ring
    _<=(3*10^23:ℝ)*Real.exp (z^2/3):=mul_le_mul_of_nonneg_right hnum (Real.exp_pos _).le
  have hbracket:1+Real.sqrt Real.pi*z+(101/100:ℝ)*4*z^2*Real.exp (z^2/3) +
    (∑ j ∈ Icc 2 24,S2.M_coeff j*z^j) +
    Real.sqrt Real.pi*((r:ℝ)/(y:ℝ))*(100*(1+100*z)*Real.exp ((100*z)^2)) ≤
    (10^24:ℝ)*(1+X)*Real.exp (X/3):=by
   have hpi:Real.sqrt Real.pi<=2:=by rw [Real.sqrt_le_iff];exact ⟨by norm_num,by linarith [Real.pi_lt_four]⟩
   have h1e:(1:ℝ)<=Real.exp (X/3):=Real.one_le_exp (by positivity)
   have hz_bd:z<=1+z^2:=by nlinarith
   have hpart1:1+Real.sqrt Real.pi*z<=10*(1+X)*Real.exp (X/3):=by
    have h1:1+Real.sqrt Real.pi*z<=1+2*(1+z^2):=by nlinarith
    nlinarith [hz2_add,h1e]
   have hpart2:(101/100:ℝ)*4*z^2*Real.exp (z^2/3)<=10*(1+X)*Real.exp (X/3):=by
    have h1:z^2<=1+X:=by linarith
    nlinarith [hexp_z2,Real.exp_pos (z^2/3),Real.exp_pos (X/3)]
   have hpart3:∑ j ∈ Icc 2 24,S2.M_coeff j*z^j<=(6*10^23:ℝ)*(1+X)*Real.exp (X/3):=by
    nlinarith [hsum_le,hexp_z2,hX_nn,Real.exp_pos (X/3)]
   have hpart4:Real.sqrt Real.pi*((r:ℝ)/(y:ℝ))*(100*(1+100*z)*Real.exp ((100*z)^2)) ≤
     (1+X)*Real.exp (X/3):=by nlinarith [herr,h1e]
   nlinarith [Real.exp_pos (X/3)]
  have hsp_ge1:(1:ℝ)<=Real.sqrt Real.pi:=by
   rw [Real.le_sqrt (by norm_num) Real.pi_pos.le];linarith [Real.pi_gt_three]
  have hpref_le:(4*(y:ℝ))^r/(Real.sqrt Real.pi*(r:ℝ)^(3/2:ℝ)) ≤
    (4*(y:ℝ))^r/(r:ℝ)^(3/2:ℝ):=by
   apply div_le_div_of_nonneg_left (by positivity) (by positivity)
   calc
    (r:ℝ)^(3/2:ℝ)=1*(r:ℝ)^(3/2:ℝ):=(one_mul _).symm
    _<=Real.sqrt Real.pi*(r:ℝ)^(3/2:ℝ):=mul_le_mul_of_nonneg_right hsp_ge1 (by positivity)
  calc
   b r y
    ≤ ((4*(y:ℝ))^r/(Real.sqrt Real.pi*(r:ℝ)^(3/2:ℝ))) *
      ((10^24:ℝ)*(1+X)*Real.exp (X/3)) :=
      hbm.trans (mul_le_mul_of_nonneg_left hbracket (by positivity))
   _<=((4*(y:ℝ))^r/(r:ℝ)^(3/2:ℝ))*((10^24:ℝ)*(1+X)*Real.exp (X/3)) :=
      mul_le_mul_of_nonneg_right hpref_le (by positivity)
   _=(10^24:ℝ)*((1+X)/(r:ℝ)^(3/2:ℝ))*((4*(y:ℝ))^r*Real.exp (X/3)):=by ring
   _<=(10^24:ℝ)*((1+X)/(r:ℝ)^(3/2:ℝ))*Real.exp (phi (r:ℝ) (y:ℝ)) :=
      mul_le_mul_of_nonneg_left hphi_exp (by positivity)
private noncomputable def S_cut (m y:ℕ):Finset ℕ :=
 (Icc 1 (m/2)).filter (fun s =>
  (s:ℝ)*deltaOfQ ((m:ℝ)/(y:ℝ))^2<=(Xfun (m:ℝ) (y:ℝ))^((1:ℝ)/10) ∧
  (s:ℝ)^(3/2:ℝ)<=(y:ℝ))
private lemma pWeight_geom_le {t:ℝ} (ht0:0 < t) (ht1:t < 1) (s:ℕ) (hs:1<=s) :
  pWeight cSeq t s<=(1/2:ℝ)*(2 - t)*(t*(2 - t))^(s - 1):=by
 unfold pWeight
 rw [if_neg (by omega:s≠0)]
 have hc:=cSeq_le (s - 1)
 have h2t:0 < 2 - t:=by linarith
 have hz_nn:0<=t*(2 - t)/4:=by positivity
 calc
  2*cSeq (s - 1)*(t*(2 - t)/4)^s/t
   ≤ 2*(4:ℝ)^(s - 1)*(t*(2 - t)/4)^s/t:=by
    apply div_le_div_of_nonneg_right _ ht0.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (pow_nonneg hz_nn s)
  _=(1/2:ℝ)*(2 - t)*(t*(2 - t))^(s - 1):=by
    have h4s:(4:ℝ)^s=4*(4:ℝ)^(s - 1):=by
     conv_lhs => rw [show s=(s - 1)+1 by omega,pow_succ']
    have hts:(t*(2 - t))^s=(t*(2 - t))*(t*(2 - t))^(s - 1):=by
     conv_lhs => rw [show s=(s - 1)+1 by omega,pow_succ']
    rw [div_pow,h4s,hts]
    field_simp [ht0.ne',(show (4:ℝ)^(s - 1)≠0 by positivity)]
    ring
private lemma not_mem_S_cut_cases {m y s:ℕ} (hm:2<=m) (hy:100<=y)
  (hX:(10^20:ℝ)<=Xfun (m:ℝ) (y:ℝ)) (hs1:1<=s) (hnot:s ∉ S_cut m y) :
  let d:=deltaOfQ ((m:ℝ)/(y:ℝ))
  let t:=tOfQ ((m:ℝ)/(y:ℝ))
  let X:=Xfun (m:ℝ) (y:ℝ)
  X^((1:ℝ)/10) < (s:ℝ)*d^2 ∨
   ((s:ℝ)*d^2<=X^((1:ℝ)/10)∧(y:ℝ) < (s:ℝ)^(3/2:ℝ) ∧
    1/2 < d∧22<=s∧t<=12*X^(-(17/20:ℝ))):=by
 intro d t X
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
 have hy_pos:(0:ℝ) < (y:ℝ):=Nat.cast_pos.mpr (by omega)
 have hq_pos:0 < (m:ℝ)/(y:ℝ):=div_pos hm_pos hy_pos
 have hd0:0 < d:=S3.deltaOfQ_pos hq_pos
 have hd1:d < 1:=S3.deltaOfQ_lt_one hq_pos.le
 have ht0:0 < t:=S3.tOfQ_pos hq_pos
 have hX_pos:0 < X:=by linarith
 by_cases hu:X^((1:ℝ)/10) < (s:ℝ)*d^2
 ·
  exact Or.inl hu
 ·
  push Not at hu
  right
  have hs_le_half:s<=m/2:=by
   have hX10_lt:X^((1:ℝ)/10) < X/4:=by
    have h1:X^((1:ℝ)/10)<=X^((1:ℝ)/2) :=
     Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2:(X^((1:ℝ)/2))^2=X:=by
     rw [← Real.rpow_natCast,← Real.rpow_mul hX_pos.le];norm_num
    have h3:4*X^((1:ℝ)/2) < X:=by
     have:(4*X^((1:ℝ)/2))^2 < X^2:=by
      rw [mul_pow,h2];nlinarith
     nlinarith [Real.rpow_nonneg hX_pos.le (1/2:ℝ)]
    linarith
   have hsm:(s:ℝ) < (m:ℝ)/4:=by
    have h1:(s:ℝ)*d^2 < (m:ℝ)*d^2/4:=by
     change (s:ℝ)*d^2 < X/4;linarith
    nlinarith [sq_pos_of_pos hd0]
   have hsn:4*s < m:=by
    have:((4*s:ℕ):ℝ) < (m:ℝ):=by push_cast;linarith
    exact_mod_cast this
   omega
  have hy_lt:(y:ℝ) < (s:ℝ)^(3/2:ℝ):=by
   unfold S_cut at hnot
   rw [mem_filter,mem_Icc] at hnot
   push Not at hnot
   exact (hnot ⟨hs1,hs_le_half⟩) hu
  have hd_gt_half:1/2 < d:=by
   by_contra hle;push Not at hle
   have hq_le:(m:ℝ)/(y:ℝ)<=2*d:=by
    have hqeq:=S3.q_eq_delta_formula hq_pos
    change (m:ℝ)/(y:ℝ)=d*(2+d)/(2*(1 - d^2)) at hqeq
    rw [hqeq,div_le_iff₀ (by nlinarith)];nlinarith
   have hX_le_y:X<=2*(y:ℝ)*d^3:=by
    have hm_le:(m:ℝ)<=2*(y:ℝ)*d:=by
     have:=(div_le_iff₀ hy_pos).mp hq_le;linarith
    change (m:ℝ)*d^2<=2*(y:ℝ)*d^3
    nlinarith [sq_nonneg d]
   have hs32_le:(s:ℝ)^(3/2:ℝ)*d^3<=X^((3:ℝ)/20):=by
    have h1:((s:ℝ)*d^2)^(3/2:ℝ)<=(X^((1:ℝ)/10))^(3/2:ℝ) :=
     Real.rpow_le_rpow (by positivity) hu (by norm_num)
    rw [Real.mul_rpow (Nat.cast_nonneg s) (sq_nonneg d),
     ← Real.rpow_natCast d 2,← Real.rpow_mul hd0.le,← Real.rpow_mul hX_pos.le] at h1
    norm_num at h1;exact h1
   have hX320_lt:2*X^((3:ℝ)/20) < X:=by
    have h1:X^((3:ℝ)/20)<=X^((1:ℝ)/2) :=
     Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2:(X^((1:ℝ)/2))^2=X:=by
     rw [← Real.rpow_natCast,← Real.rpow_mul hX_pos.le];norm_num
    have:(2*X^((1:ℝ)/2))^2 < X^2:=by rw [mul_pow,h2];nlinarith
    nlinarith [Real.rpow_nonneg hX_pos.le (1/2:ℝ)]
   have hy_d3:(y:ℝ)*d^3 < (s:ℝ)^(3/2:ℝ)*d^3 :=
    mul_lt_mul_of_pos_right hy_lt (pow_pos hd0 3)
   linarith
  have hs22:22<=s:=by
   by_contra hlt;push Not at hlt
   have hs_le21:(s:ℝ)<=21:=by exact_mod_cast (by omega:s<=21)
   have h100:(100:ℝ)<=(y:ℝ):=by exact_mod_cast hy
   have h32:(s:ℝ)^(3/2:ℝ) < 100:=by
    have hsq:((s:ℝ)^(3/2:ℝ))^2=(s:ℝ)^3:=by
     rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg s)];norm_num
    have hc:(s:ℝ)^3<=21^3:=pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le21 3
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) s) (3/2:ℝ)]
   linarith
  have ht_le:t<=12*X^(-(17/20:ℝ)):=by
   have hty:=t_div_y_le hm_pos hy_pos
   have ht_y:t<=(3/2:ℝ)*(y:ℝ)/X:=by
    have h1:t/(y:ℝ)<=(3/2:ℝ)/X :=
     hty.trans (div_le_div_of_nonneg_right (by nlinarith [pow_le_one₀ hd0.le hd1.le (n:=3)]) hX_pos.le)
    have h2:=(div_le_iff₀ hy_pos).mp h1
    linarith [show (3/2:ℝ)/X*(y:ℝ)=(3/2:ℝ)*(y:ℝ)/X by ring]
   have hs_le:(s:ℝ)<=4*X^((1:ℝ)/10):=by
    have hd2:(1/4:ℝ)<=d^2:=by nlinarith
    have:(1/4:ℝ)*(s:ℝ)<=(s:ℝ)*d^2:=by
     rw [mul_comm];exact mul_le_mul_of_nonneg_left hd2 (Nat.cast_nonneg s)
    linarith
   have hs32:(s:ℝ)^(3/2:ℝ)<=8*X^((3:ℝ)/20):=by
    have h1:=Real.rpow_le_rpow (Nat.cast_nonneg s) hs_le (by norm_num:(0:ℝ)<=3/2)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hX_pos.le _),← Real.rpow_mul hX_pos.le] at h1
    have h4:(4:ℝ)^(3/2:ℝ)=8:=by
     rw [show (4:ℝ)=(2:ℝ)^(2:ℕ) by norm_num,← Real.rpow_natCast (2:ℝ) 2,
      ← Real.rpow_mul (by norm_num)];norm_num
    rw [h4] at h1;norm_num at h1;exact h1
   have hy_le:(y:ℝ)<=8*X^((3:ℝ)/20):=hy_lt.le.trans hs32
   calc
    t<=(3/2:ℝ)*(y:ℝ)/X:=ht_y
    _<=(3/2:ℝ)*(8*X^((3:ℝ)/20))/X :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le (by norm_num)) hX_pos.le
    _=12*X^(-(17/20:ℝ)):=by
      rw [show (3/2:ℝ)*(8*X^((3:ℝ)/20))/X=12*(X^((3:ℝ)/20)/X^(1:ℝ)) by
       rw [Real.rpow_one];ring,← Real.rpow_sub hX_pos]
      norm_num
  exact ⟨hu,hy_lt,hd_gt_half,hs22,ht_le⟩
private lemma pWeight_compl_moment_le (k:ℕ) :
  ∃ D_k:ℝ,0 < D_k∧∀ m y:ℕ,2<=m->100<=y->(10^20:ℝ)<=Xfun (m:ℝ) (y:ℝ) →
   let d:=deltaOfQ ((m:ℝ)/(y:ℝ))
   let t:=tOfQ ((m:ℝ)/(y:ℝ))
   let X:=Xfun (m:ℝ) (y:ℝ)
   Summable (fun s:ℕ => if s ∈ S_cut m y then 0 else ((s:ℝ)*d^2)^k*pWeight cSeq t s) ∧
   ∑' s:ℕ,(if s ∈ S_cut m y then 0 else ((s:ℝ)*d^2)^k*pWeight cSeq t s) ≤
    D_k*d/X^2:=by
 obtain ⟨Ck20,hCk20_pos,hCk20⟩:=S4.pWeight_u_moment_le cSeq_zero cSeq_nn cSeq_le cSeq_conv (k+20) (by omega)
 obtain ⟨Gk,hGk_pos,hGk⟩:=S4.geom_moment_le k
 refine ⟨Ck20+2*12^3*(4:ℝ)^(k+1)*Gk,by positivity,?_⟩
 intro m y hm hy hX
 dsimp only
 set d:=deltaOfQ ((m:ℝ)/(y:ℝ))
 set t:=tOfQ ((m:ℝ)/(y:ℝ))
 set X:=Xfun (m:ℝ) (y:ℝ)
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
 have hy_pos:(0:ℝ) < (y:ℝ):=Nat.cast_pos.mpr (by omega)
 have ht:=S3.tOfQ_mem (div_pos hm_pos hy_pos)
 have hd_eq:1 - t=d:=rfl
 have hX_pos:0 < X:=by linarith
 obtain ⟨hsum20,hbd20⟩:=hCk20 t ht
 rw [hd_eq] at hsum20 hbd20
 obtain ⟨hsumG,hbdG⟩:=hGk (3/4:ℝ) (by norm_num) (by norm_num)
 let g1:ℕ->ℝ:=fun s => ((s:ℝ)*d^2)^(k+20)*pWeight cSeq t s/X^2
 let g2:ℕ->ℝ:=fun s => if s < 3 then 0 else
  (2*12^3*d/X^2)*(((s - 3:ℕ):ℝ)+3)^k*(3/4:ℝ)^(s - 3)
 have hg1_sum:Summable g1:=hsum20.div_const (X^2)
 have hg2_sum:Summable g2:=by
  rw [← summable_nat_add_iff 3]
  have h:=hsumG.mul_left (2*12^3*d/X^2)
  refine h.congr fun r => ?_
  dsimp only [g2];rw [if_neg (by omega:¬ r+3 < 3),Nat.add_sub_cancel];ring
 have hle:∀ s:ℕ,(if s ∈ S_cut m y then 0 else ((s:ℝ)*d^2)^k*pWeight cSeq t s)<=g1 s+g2 s:=by
  intro s
  have hp_nn:=S4.pWeight_nonneg cSeq_nn ht.1 ht.2 s
  have hg1_nn:0<=g1 s:=div_nonneg (mul_nonneg (pow_nonneg (by positivity) _) hp_nn) (sq_nonneg X)
  have hg2_nn:0<=g2 s:=by
   dsimp only [g2];split_ifs
   ·
    exact le_rfl
   ·
    have hd0:0 < d:=S3.deltaOfQ_pos (div_pos hm_pos hy_pos);positivity
  by_cases hsS:s ∈ S_cut m y
  ·
   rw [if_pos hsS];linarith
  ·
   rw [if_neg hsS]
   by_cases hs0:s=0
   ·
    subst hs0;simp [pWeight];linarith
   ·
    rcases not_mem_S_cut_cases hm hy hX (by omega) hsS with hu | ⟨_,_,hd_half,hs22,ht_le⟩
    ·
     have hm20:=S4.markov_tail_20 hX_pos hu
     have h1:((s:ℝ)*d^2)^k*pWeight cSeq t s<=g1 s:=by
      dsimp only [g1]
      have hmul:=mul_le_mul_of_nonneg_left hm20
       (mul_nonneg (pow_nonneg (by positivity:0<=(s:ℝ)*d^2) k) hp_nn)
      rw [mul_one] at hmul
      refine hmul.trans (le_of_eq ?_)
      rw [pow_add];ring
     linarith
    ·
     have ht_half:t < 1/2:=by dsimp only [d,S3.deltaOfQ] at hd_half;linarith
     have ht2t:t*(2 - t)<=3/4:=by nlinarith
     have hp_bd:pWeight cSeq t s<=t^3*(3/4:ℝ)^(s - 3):=by
      have ht0:0 < t:=ht.1
      have h2t_pos:0 < 2 - t:=by linarith [ht.2]
      have h1:=pWeight_geom_le ht.1 ht.2 s (by omega)
      have h2':(t*(2 - t))^(s - 1)=(t*(2 - t))^4*(t*(2 - t))^(s - 5):=by
       rw [← pow_add,show 4+(s - 5)=s - 1 by omega]
      have h4':(t*(2 - t))^(s - 5)<=(3/4:ℝ)^(s - 5) :=
       pow_le_pow_left₀ (by positivity) ht2t (s - 5)
      have h5':(1/2:ℝ)*(2 - t)*(t*(2 - t))^4<=t^3*(3/4:ℝ)^2:=by
       have ht_tiny:t<=1/1000:=by
        have hX_pow:X^(-(17/20:ℝ))<=(10^20:ℝ)^(-(17/20:ℝ)) :=
         Real.rpow_le_rpow_of_nonpos (by norm_num) hX (by norm_num)
        have hnum:(10^20:ℝ)^(-(17/20:ℝ))=(10:ℝ)^(-17:ℝ):=by
         rw [show (10^20:ℝ)=(10:ℝ)^(20:ℝ) by norm_num,← Real.rpow_mul (by norm_num)];norm_num
        rw [hnum] at hX_pow
        have h10:(10:ℝ)^(-17:ℝ)<=1/10^6:=by
         rw [Real.rpow_neg (by norm_num),inv_le_comm₀ (by positivity) (by norm_num)]
         norm_num
        have h12:(12:ℝ)*(1/10^6)<=1/1000:=by norm_num
        linarith
       have h2t5:(2 - t)^5<=32:=by
        calc
         (2 - t)^5<=2^5:=pow_le_pow_left₀ h2t_pos.le (by linarith) 5
         _=32:=by norm_num
       have hcoef:(1/2:ℝ)*(2 - t)^5*t<=(3/4:ℝ)^2:=by nlinarith
       have heq:(1/2:ℝ)*(2 - t)*(t*(2 - t))^4=((1/2:ℝ)*(2 - t)^5*t)*t^3:=by ring
       rw [heq]
       calc
        ((1/2:ℝ)*(2 - t)^5*t)*t^3<=(3/4:ℝ)^2*t^3 :=
          mul_le_mul_of_nonneg_right hcoef (pow_nonneg ht0.le 3)
        _=t^3*(3/4:ℝ)^2:=mul_comm _ _
      have h6':(3/4:ℝ)^2*(3/4:ℝ)^(s - 5)=(3/4:ℝ)^(s - 3):=by
       rw [← pow_add,show 2+(s - 5)=s - 3 by omega]
      calc
       pWeight cSeq t s
        ≤ (1/2:ℝ)*(2 - t)*((t*(2 - t))^4*(t*(2 - t))^(s - 5)):=by rw [← h2'];exact h1
       _=((1/2:ℝ)*(2 - t)*(t*(2 - t))^4)*(t*(2 - t))^(s - 5):=by ring
       _<=(t^3*(3/4:ℝ)^2)*(3/4:ℝ)^(s - 5) :=
         mul_le_mul h5' h4' (by positivity) (by positivity)
       _=t^3*(3/4:ℝ)^(s - 3):=by rw [mul_assoc,h6']
     have ht3_le:t^3<=2*12^3*d/X^2:=by
      have h1:t^3<=(12*X^(-(17/20:ℝ)))^3:=pow_le_pow_left₀ ht.1.le ht_le 3
      rw [mul_pow,← Real.rpow_natCast (X^(-(17/20:ℝ))) 3,← Real.rpow_mul hX_pos.le] at h1
      have hX_dec:X^(-(17/20:ℝ)*3)<=X^(-2:ℝ) :=
       Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hX2:X^(-2:ℝ)=1/X^2:=by
       rw [Real.rpow_neg hX_pos.le,one_div];norm_cast
      rw [hX2] at hX_dec
      have hd2:1<=2*d:=by linarith
      calc
       t^3<=12^3*(1/X^2):=h1.trans (mul_le_mul_of_nonneg_left hX_dec (by positivity))
       _<=12^3*(2*d/X^2) :=
         mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (sq_nonneg X)) (by positivity)
       _=2*12^3*d/X^2:=by ring
     have hsd:((s:ℝ)*d^2)^k<=(((s - 3:ℕ):ℝ)+3)^k:=by
      apply pow_le_pow_left₀ (by positivity)
      have hd1:d^2<=1:=by
       have:=S3.deltaOfQ_lt_one (div_pos hm_pos hy_pos).le
       have:=S3.deltaOfQ_pos (div_pos hm_pos hy_pos)
       nlinarith
      have hse:((s - 3:ℕ):ℝ)+3=(s:ℝ):=by
       have:s - 3+3=s:=by omega
       exact_mod_cast this
      rw [hse];nlinarith [Nat.cast_nonneg (α:=ℝ) s]
     have h2:((s:ℝ)*d^2)^k*pWeight cSeq t s<=g2 s:=by
      dsimp only [g2];rw [if_neg (by omega:¬ s < 3)]
      calc
       ((s:ℝ)*d^2)^k*pWeight cSeq t s
        ≤ (((s - 3:ℕ):ℝ)+3)^k*(t^3*(3/4:ℝ)^(s - 3)) :=
         mul_le_mul hsd hp_bd hp_nn (by positivity)
       _<=(((s - 3:ℕ):ℝ)+3)^k*((2*12^3*d/X^2)*(3/4:ℝ)^(s - 3)) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht3_le (by positivity)) (by positivity)
       _=(2*12^3*d/X^2)*(((s - 3:ℕ):ℝ)+3)^k*(3/4:ℝ)^(s - 3):=by ring
     linarith
 have hnn:∀ s:ℕ,0<=(if s ∈ S_cut m y then 0 else ((s:ℝ)*d^2)^k*pWeight cSeq t s):=fun s => by
  split_ifs
  ·
   exact le_rfl
  ·
   exact mul_nonneg (pow_nonneg (by positivity) k) (S4.pWeight_nonneg cSeq_nn ht.1 ht.2 s)
 have hsum:Summable (fun s:ℕ => if s ∈ S_cut m y then 0 else ((s:ℝ)*d^2)^k*pWeight cSeq t s) :=
  Summable.of_nonneg_of_le hnn hle (hg1_sum.add hg2_sum)
 refine ⟨hsum,?_⟩
 have hts:∑' s:ℕ,(if s ∈ S_cut m y then 0 else ((s:ℝ)*d^2)^k*pWeight cSeq t s) ≤
   (∑' s:ℕ,g1 s)+(∑' s:ℕ,g2 s):=by
  rw [← hg1_sum.tsum_add hg2_sum]
  exact hsum.tsum_le_tsum hle (hg1_sum.add hg2_sum)
 have hg1_val:∑' s:ℕ,g1 s<=Ck20*d/X^2:=by
  dsimp only [g1];rw [tsum_div_const]
  exact div_le_div_of_nonneg_right hbd20 (sq_nonneg X)
 have hg2_val:∑' s:ℕ,g2 s<=2*12^3*(4:ℝ)^(k+1)*Gk*d/X^2:=by
  have hsplit:∑' s:ℕ,g2 s=∑' r:ℕ,g2 (r+3):=by
   have h0:g2 0=0:=by simp [g2]
   have h1:g2 1=0:=by simp [g2]
   have h2:g2 2=0:=by simp [g2]
   rw [hg2_sum.tsum_eq_zero_add,h0,zero_add,
    ((summable_nat_add_iff 1).mpr hg2_sum).tsum_eq_zero_add,h1,zero_add,
    ((summable_nat_add_iff 2).mpr hg2_sum).tsum_eq_zero_add,h2,zero_add]
  rw [hsplit]
  have hcongr:∀ r:ℕ,g2 (r+3)=(2*12^3*d/X^2)*(((r:ℝ)+3)^k*(3/4:ℝ)^r):=fun r => by
   dsimp only [g2];rw [if_neg (by omega:¬ r+3 < 3),Nat.add_sub_cancel];ring
  rw [tsum_congr hcongr,tsum_mul_left]
  have h14:(1 - (3/4:ℝ))^(k+1)=((4:ℝ)^(k+1))⁻¹:=by
   rw [show (1:ℝ) - 3/4=(4:ℝ)⁻¹ by norm_num,inv_pow]
  rw [h14,div_inv_eq_mul] at hbdG
  have hd0:0 < d:=S3.deltaOfQ_pos (div_pos hm_pos hy_pos)
  calc
   (2*12^3*d/X^2)*∑' r:ℕ,((r:ℝ)+3)^k*(3/4:ℝ)^r
    ≤ (2*12^3*d/X^2)*(Gk*(4:ℝ)^(k+1)) :=
     mul_le_mul_of_nonneg_left hbdG (by positivity)
   _=2*12^3*(4:ℝ)^(k+1)*Gk*d/X^2:=by ring
 linarith [show (Ck20+2*12^3*(4:ℝ)^(k+1)*Gk)*d/X^2 =
  Ck20*d/X^2+2*12^3*(4:ℝ)^(k+1)*Gk*d/X^2 by ring]
private lemma pWeight_div_t_moment_le (j:ℕ) (k:ℕ) (hj:1<=j) (hk:1<=k) :
  ∃ E_jk:ℝ,0 < E_jk∧∀ m y:ℕ,2<=m->1<=y →
   let d:=deltaOfQ ((m:ℝ)/(y:ℝ))
   let t:=tOfQ ((m:ℝ)/(y:ℝ))
   Summable (fun s:ℕ => if s<=j then 0 else
    (s:ℝ)^k*d^(2*k)/t^j*pWeight cSeq t s) ∧
   ∑' s:ℕ,(if s<=j then 0 else
    (s:ℝ)^k*d^(2*k)/t^j*pWeight cSeq t s) ≤
    E_jk*d:=by
 obtain ⟨Ck,hCk_pos,hCk⟩:=S4.pWeight_u_moment_le cSeq_zero cSeq_nn cSeq_le cSeq_conv k hk
 obtain ⟨Gk,hGk_pos,hGk⟩:=S4.geom_moment_le k
 refine ⟨(2:ℝ)^j*Ck+(2:ℝ)^(j+1)*((j+1:ℕ):ℝ)^k*(4:ℝ)^(k+1)*Gk,
  by positivity,?_⟩
 intro m y hm hy
 dsimp only
 set d:=deltaOfQ ((m:ℝ)/(y:ℝ))
 set t:=tOfQ ((m:ℝ)/(y:ℝ))
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
 have hy_pos:(0:ℝ) < (y:ℝ):=Nat.cast_pos.mpr hy
 have ht:=S3.tOfQ_mem (div_pos hm_pos hy_pos)
 have hd0:0 < d:=S3.deltaOfQ_pos (div_pos hm_pos hy_pos)
 have hd1:d < 1:=S3.deltaOfQ_lt_one (div_pos hm_pos hy_pos).le
 have hd_eq:1 - t=d:=rfl
 have hnn:∀ s:ℕ,0<=(if s<=j then 0 else (s:ℝ)^k*d^(2*k)/t^j*pWeight cSeq t s):=fun s => by
  split_ifs
  ·
   exact le_rfl
  ·
   exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg s) k) (pow_nonneg hd0.le _)) (pow_nonneg ht.1.le j))
    (S4.pWeight_nonneg cSeq_nn ht.1 ht.2 s)
 by_cases ht_half:1/2<=t
 ·
  have htj:1/t^j<=(2:ℝ)^j:=by
   rw [div_le_iff₀ (pow_pos ht.1 j)]
   calc
    (1:ℝ)=((1/2:ℝ)*2)^j:=by norm_num
    _=(1/2:ℝ)^j*(2:ℝ)^j:=mul_pow _ _ _
    _<=t^j*(2:ℝ)^j:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht_half j) (by positivity)
    _=(2:ℝ)^j*t^j:=mul_comm _ _
  obtain ⟨hsum_u,hbd_u⟩:=hCk t ht
  rw [hd_eq] at hsum_u hbd_u
  have hdom_sum:Summable (fun s:ℕ => (2:ℝ)^j*(((s:ℝ)*d^2)^k*pWeight cSeq t s)) :=
   hsum_u.mul_left _
  have hle:∀ s:ℕ,(if s<=j then 0 else (s:ℝ)^k*d^(2*k)/t^j*pWeight cSeq t s) ≤
    (2:ℝ)^j*(((s:ℝ)*d^2)^k*pWeight cSeq t s):=fun s => by
   have hp_nn:=S4.pWeight_nonneg cSeq_nn ht.1 ht.2 s
   split_ifs with hsj
   ·
    exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (by positivity) k) hp_nn)
   ·
    rw [mul_pow,← pow_mul]
    have heq:(s:ℝ)^k*d^(2*k)/t^j*pWeight cSeq t s =
      (1/t^j)*((s:ℝ)^k*d^(2*k)*pWeight cSeq t s):=by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right htj (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg s) k) (pow_nonneg hd0.le _)) hp_nn)
  have hsum_f:=Summable.of_nonneg_of_le hnn hle hdom_sum
  refine ⟨hsum_f,?_⟩
  have hts:=hsum_f.tsum_le_tsum hle hdom_sum
  rw [tsum_mul_left] at hts
  have h1:=hts.trans (mul_le_mul_of_nonneg_left hbd_u (by positivity))
  have h2:0<=(2:ℝ)^(j+1)*((j+1:ℕ):ℝ)^k*(4:ℝ)^(k+1)*Gk*d:=by positivity
  linarith
 ·
  push Not at ht_half
  have hd_half:1/2 < d:=by dsimp only [d,S3.deltaOfQ];linarith
  have ht2t:t*(2 - t)<=3/4:=by nlinarith
  obtain ⟨hsumG,hbdG⟩:=hGk (3/4:ℝ) (by norm_num) (by norm_num)
  let C0:ℝ:=(2:ℝ)^(j+1)*((j+1:ℕ):ℝ)^k*d
  let g:ℕ->ℝ:=fun s => if s<=j then 0 else
   C0*(((s - (j+1):ℕ):ℝ)+3)^k*(3/4:ℝ)^(s - (j+1))
  have hg_sum:Summable g:=by
   rw [← summable_nat_add_iff (j+1)]
   have h:=hsumG.mul_left C0
   refine h.congr fun r => ?_
   dsimp only [g];rw [if_neg (by omega:¬ r+(j+1)<=j),Nat.add_sub_cancel];ring
  have hle:∀ s:ℕ,(if s<=j then 0 else (s:ℝ)^k*d^(2*k)/t^j*pWeight cSeq t s)<=g s:=fun s => by
   dsimp only [g]
   split_ifs with hsj
   ·
    exact le_rfl
   ·
    have hs1:1<=s:=by omega
    have hp_bd:pWeight cSeq t s/t^j<=(2:ℝ)^(j+1)*d*(3/4:ℝ)^(s - (j+1)):=by
     have ht0:0 < t:=ht.1
     have h2t_pos:0 < 2 - t:=by linarith [ht.2]
     have h1:=pWeight_geom_le ht.1 ht.2 s hs1
     have hpow:(t*(2 - t))^(s - 1)=(t*(2 - t))^j*(t*(2 - t))^(s - (j+1)):=by
      rw [← pow_add,show j+(s - (j+1))=s - 1 by omega]
     have h2t_le:(2 - t)^(j+1)<=(2:ℝ)^(j+1) :=
      pow_le_pow_left₀ h2t_pos.le (by linarith) (j+1)
     have hgeom:(t*(2 - t))^(s - (j+1))<=(3/4:ℝ)^(s - (j+1)) :=
      pow_le_pow_left₀ (by positivity) ht2t _
     have hdiv_eq:(1/2:ℝ)*(2 - t)*((t*(2 - t))^j*(t*(2 - t))^(s - (j+1)))/t^j =
       (1/2:ℝ)*(2 - t)^(j+1)*(t*(2 - t))^(s - (j+1)):=by
      have htj:(t*(2 - t))^j/t^j=(2 - t)^j:=by
       rw [mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero j ht0.ne')]
      calc
       (1/2:ℝ)*(2 - t)*((t*(2 - t))^j*(t*(2 - t))^(s - (j+1)))/t^j
        = (1/2:ℝ)*(2 - t)*((t*(2 - t))^j/t^j)*(t*(2 - t))^(s - (j+1)):=by ring
       _=(1/2:ℝ)*(2 - t)*(2 - t)^j*(t*(2 - t))^(s - (j+1)):=by rw [htj]
       _=(1/2:ℝ)*(2 - t)^(j+1)*(t*(2 - t))^(s - (j+1)):=by rw [pow_succ'];ring
     have hd2:(1/2:ℝ)<=d:=hd_half.le
     calc
      pWeight cSeq t s/t^j
       ≤ (1/2:ℝ)*(2 - t)*(t*(2 - t))^(s - 1)/t^j:=div_le_div_of_nonneg_right h1 (pow_nonneg ht0.le j)
      _=(1/2:ℝ)*(2 - t)^(j+1)*(t*(2 - t))^(s - (j+1)):=by rw [hpow,hdiv_eq]
      _<=d*(2:ℝ)^(j+1)*(3/4:ℝ)^(s - (j+1)) :=
        mul_le_mul (mul_le_mul hd2 h2t_le (by positivity) hd0.le) hgeom (by positivity) (by positivity)
      _=(2:ℝ)^(j+1)*d*(3/4:ℝ)^(s - (j+1)):=by ring
    have hsd:(s:ℝ)^k*d^(2*k)<=((j+1:ℕ):ℝ)^k*(((s - (j+1):ℕ):ℝ)+3)^k:=by
     have hd2k:d^(2*k)<=1:=pow_le_one₀ hd0.le hd1.le
     have hs_le:(s:ℝ)<=((j+1:ℕ):ℝ)*(((s - (j+1):ℕ):ℝ)+3):=by
      have hse:(s:ℝ)=((s - (j+1):ℕ):ℝ)+((j+1:ℕ):ℝ):=by
       have:s=(s - (j+1))+(j+1):=by omega
       exact_mod_cast this
      have hj2:(2:ℝ)<=((j+1:ℕ):ℝ):=by exact_mod_cast (by omega:2<=j+1)
      rw [hse];nlinarith [Nat.cast_nonneg (α:=ℝ) (s - (j+1))]
     calc
      (s:ℝ)^k*d^(2*k)
       ≤ (s:ℝ)^k*1:=mul_le_mul_of_nonneg_left hd2k (pow_nonneg (Nat.cast_nonneg s) k)
      _=(s:ℝ)^k:=mul_one _
      _<=(((j+1:ℕ):ℝ)*(((s - (j+1):ℕ):ℝ)+3))^k:=pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le k
      _=((j+1:ℕ):ℝ)^k*(((s - (j+1):ℕ):ℝ)+3)^k:=mul_pow _ _ _
    have heq:(s:ℝ)^k*d^(2*k)/t^j*pWeight cSeq t s =
      ((s:ℝ)^k*d^(2*k))*(pWeight cSeq t s/t^j):=by ring
    rw [heq]
    calc
     ((s:ℝ)^k*d^(2*k))*(pWeight cSeq t s/t^j)
      ≤ (((j+1:ℕ):ℝ)^k*(((s - (j+1):ℕ):ℝ)+3)^k) *
       ((2:ℝ)^(j+1)*d*(3/4:ℝ)^(s - (j+1))) :=
       mul_le_mul hsd hp_bd (div_nonneg (S4.pWeight_nonneg cSeq_nn ht.1 ht.2 s) (pow_nonneg ht.1.le j)) (by positivity)
     _=C0*(((s - (j+1):ℕ):ℝ)+3)^k*(3/4:ℝ)^(s - (j+1)):=by dsimp only [C0];ring
  have hsum_f:=Summable.of_nonneg_of_le hnn hle hg_sum
  refine ⟨hsum_f,?_⟩
  have hts:=hsum_f.tsum_le_tsum hle hg_sum
  have hg_shift:∑' s:ℕ,g s=∑' r:ℕ,g (r+(j+1)):=by
   have hsub:∀ n:ℕ,n<=j+1->∑' s:ℕ,g s=∑' r:ℕ,g (r+n):=by
    intro n
    induction n with
    | zero => intro _;simp
    | succ n ih =>
     intro hn
     rw [ih (by omega)]
     have hs_n:Summable (fun r => g (r+n)):=(summable_nat_add_iff n).mpr hg_sum
     rw [hs_n.tsum_eq_zero_add]
     have h0:g (0+n)=0:=by dsimp only [g];rw [if_pos (by omega)]
     rw [h0,zero_add]
     congr 1;ext r;congr 1;omega
   exact hsub (j+1) le_rfl
  rw [hg_shift] at hts
  have hcongr:∀ r:ℕ,g (r+(j+1))=C0*(((r:ℝ)+3)^k*(3/4:ℝ)^r):=fun r => by
   dsimp only [g];rw [if_neg (by omega:¬ r+(j+1)<=j),Nat.add_sub_cancel];ring
  rw [tsum_congr hcongr,tsum_mul_left] at hts
  have h14:(1 - (3/4:ℝ))^(k+1)=((4:ℝ)^(k+1))⁻¹:=by
   rw [show (1:ℝ) - 3/4=(4:ℝ)⁻¹ by norm_num,inv_pow]
  rw [h14,div_inv_eq_mul] at hbdG
  have h1:C0*∑' r:ℕ,((r:ℝ)+3)^k*(3/4:ℝ)^r ≤
    (2:ℝ)^(j+1)*((j+1:ℕ):ℝ)^k*(4:ℝ)^(k+1)*Gk*d:=by
   calc
    C0*∑' r:ℕ,((r:ℝ)+3)^k*(3/4:ℝ)^r
     ≤ C0*(Gk*(4:ℝ)^(k+1)):=mul_le_mul_of_nonneg_left hbdG (by dsimp only [C0];positivity)
    _=(2:ℝ)^(j+1)*((j+1:ℕ):ℝ)^k*(4:ℝ)^(k+1)*Gk*d:=by dsimp only [C0];ring
  have h2:0<=(2:ℝ)^j*Ck*d:=by positivity
  linarith
private noncomputable def AstarFun (s:ℕ):ℝ :=
 if s<=1 then 0 else ((s:ℝ) - 1)+u1Seq (s - 2)/cSeq (s - 1)
set_option maxHeartbeats 400000 in
private lemma Astar_compl_bound :
  ∃ CA:ℝ,0 < CA∧∀ m y:ℕ,2<=m->100<=y->(10^20:ℝ)<=Xfun (m:ℝ) (y:ℝ) →
   let d:=deltaOfQ ((m:ℝ)/(y:ℝ))
   let t:=tOfQ ((m:ℝ)/(y:ℝ))
   let X:=Xfun (m:ℝ) (y:ℝ)
   Summable (fun s:ℕ => if s ∈ S_cut m y then 0 else AstarFun s/(y:ℝ)*pWeight cSeq t s) ∧
   ∑' s:ℕ,(if s ∈ S_cut m y then 0 else AstarFun s/(y:ℝ)*pWeight cSeq t s)<=CA*d/X^2:=by
 obtain ⟨E1_11,hE111_pos,hE1_11⟩:=pWeight_div_t_moment_le 1 11 (by omega) (by omega)
 obtain ⟨E1_12,hE112_pos,hE1_12⟩:=pWeight_div_t_moment_le 1 12 (by omega) (by omega)
 obtain ⟨G2,hG2_pos,hG2⟩:=S4.geom_moment_le 2
 refine ⟨(15/2:ℝ)*(E1_11+E1_12)+15*144*64*G2,by positivity,?_⟩
 intro m y hm hy hX20
 dsimp only
 set d:=deltaOfQ ((m:ℝ)/(y:ℝ))
 set t:=tOfQ ((m:ℝ)/(y:ℝ))
 set X:=Xfun (m:ℝ) (y:ℝ)
 have hX_pos:0 < X:=by linarith
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
 have hy_pos:(0:ℝ) < (y:ℝ):=Nat.cast_pos.mpr (by omega)
 have hy1:1<=y:=by omega
 have hq_pos:0 < (m:ℝ)/(y:ℝ):=div_pos hm_pos hy_pos
 have ht:=S3.tOfQ_mem hq_pos
 have ht0:0 < t:=ht.1
 have ht1:t < 1:=ht.2
 have h2t_pos:0 < 2 - t:=by linarith
 have hd0:0 < d:=S3.deltaOfQ_pos hq_pos
 have hd1:d < 1:=S3.deltaOfQ_lt_one hq_pos.le
 obtain ⟨hsum11,hbd11⟩:=hE1_11 m y hm hy1
 obtain ⟨hsum12,hbd12⟩:=hE1_12 m y hm hy1
 obtain ⟨hsumG2,hbdG2⟩:=hG2 (3/4:ℝ) (by norm_num) (by norm_num)
 let gA1:ℕ->ℝ:=fun s => ((15/2:ℝ)/X^2) *
  ((if s<=1 then 0 else (s:ℝ)^11*d^(2*11)/t^1*pWeight cSeq t s) +
   (if s<=1 then 0 else (s:ℝ)^12*d^(2*12)/t^1*pWeight cSeq t s))
 let gA2:ℕ->ℝ:=fun s => if s < 3 then 0 else
  (15*144*d/X^2)*(((s - 3:ℕ):ℝ)+3)^2*(3/4:ℝ)^(s - 3)
 have hgA1_sum:Summable gA1:=(hsum11.add hsum12).mul_left _
 have hgA2_sum:Summable gA2:=by
  rw [← summable_nat_add_iff 3]
  exact (hsumG2.mul_left (15*144*d/X^2)).congr fun r => by
   dsimp only [gA2];rw [if_neg (by omega:¬ r+3 < 3),Nat.add_sub_cancel];ring
 have hnnA:∀ s:ℕ,0<=(if s ∈ S_cut m y then 0 else AstarFun s/(y:ℝ)*pWeight cSeq t s):=fun s => by
  split_ifs
  ·
   exact le_rfl
  ·
   have hp_nn:=S4.pWeight_nonneg cSeq_nn ht0 ht1 s
   dsimp only [AstarFun];split_ifs
   ·
    simp
   ·
    have h1:(1:ℝ)<=(s:ℝ):=by exact_mod_cast (by omega:1<=s)
    have h2:0<=u1Seq (s - 2):=S1.U_ps_nonneg 1 (s - 2)
    have h3:0 < cSeq (s - 1):=cSeq_pos (s - 1)
    positivity
 have hleA:∀ s:ℕ,(if s ∈ S_cut m y then 0 else AstarFun s/(y:ℝ)*pWeight cSeq t s)<=gA1 s+gA2 s:=fun s => by
  have hg1_nn:0<=gA1 s:=by
   dsimp only [gA1]
   apply mul_nonneg (by positivity)
   have hp_nn:=S4.pWeight_nonneg cSeq_nn ht0 ht1 s
   apply add_nonneg <;> (split_ifs;exact le_rfl;exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg s) _) (pow_nonneg hd0.le _)) (pow_nonneg ht0.le _)) hp_nn)
  have hg2_nn:0<=gA2 s:=by dsimp only [gA2];split_ifs;exact le_rfl;positivity
  by_cases hsS:s ∈ S_cut m y
  ·
   rw [if_pos hsS];linarith
  ·
   rw [if_neg hsS]
   by_cases hs1:s<=1
   ·
    dsimp only [AstarFun];rw [if_pos hs1];simp;linarith
   ·
    have hs2:2<=s:=by omega
    have hp_nn:=S4.pWeight_nonneg cSeq_nn ht0 ht1 s
    have hAs_bd:AstarFun s<=5*(s:ℝ)^(3/2:ℝ):=by
     dsimp only [AstarFun];rw [if_neg hs1];exact Astar_le hs2
    have hty:t/(y:ℝ)<=(3/2:ℝ)*d^3/X:=t_div_y_le hm_pos hy_pos
    rcases not_mem_S_cut_cases hm hy hX20 (by omega) hsS with hu | ⟨_,_,hd_half,hs22,ht_le⟩
    ·
     have hm10:=S4.markov_tail_10 hX_pos hu
     set u:=(s:ℝ)*d^2
     have hu_nn:0<=u:=by positivity
     have hu32_eq:d^3*(s:ℝ)^(3/2:ℝ)=u^(3/2:ℝ):=by
      dsimp only [u];rw [Real.mul_rpow (Nat.cast_nonneg s) (sq_nonneg d),
       ← Real.rpow_natCast d 2,← Real.rpow_mul hd0.le];norm_num;ring
     have hu_split:u^(3/2:ℝ)*u^10<=u^11+u^12:=by
      have hle1:u^(3/2:ℝ)<=u+u^2:=by
       rcases le_total u 1 with hu1 | h1u
       ·
        have:u^(3/2:ℝ)<=u^(1:ℝ):=Real.rpow_le_rpow_of_exponent_ge' hu_nn hu1 (by norm_num) (by norm_num)
        rw [Real.rpow_one] at this;nlinarith
       ·
        have:u^(3/2:ℝ)<=u^(2:ℝ):=Real.rpow_le_rpow_of_exponent_le h1u (by norm_num)
        rw [show u^(2:ℝ)=u^2 by norm_cast] at this;linarith
      calc
       u^(3/2:ℝ)*u^10<=(u+u^2)*u^10:=mul_le_mul_of_nonneg_right hle1 (pow_nonneg hu_nn 10)
       _=u^11+u^12:=by ring
     have h1:AstarFun s/(y:ℝ)*pWeight cSeq t s<=gA1 s:=by
      dsimp only [gA1];rw [if_neg hs1,if_neg hs1,pow_one]
      have hstep1:AstarFun s/(y:ℝ)<=(15/2:ℝ)*(u^(3/2:ℝ)/(X*t)):=by
       calc
        AstarFun s/(y:ℝ)<=5*(s:ℝ)^(3/2:ℝ)/(y:ℝ):=div_le_div_of_nonneg_right hAs_bd hy_pos.le
        _=5*(t/(y:ℝ))*((s:ℝ)^(3/2:ℝ)/t):=by field_simp [hy_pos.ne',ht0.ne']
        _<=5*((3/2:ℝ)*d^3/X)*((s:ℝ)^(3/2:ℝ)/t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hty (by norm_num)) (by positivity)
        _=(15/2:ℝ)*((d^3*(s:ℝ)^(3/2:ℝ))/(X*t)):=by ring
        _=(15/2:ℝ)*(u^(3/2:ℝ)/(X*t)):=by rw [hu32_eq]
      have hstep2:u^(3/2:ℝ)/(X*t)<=(u^11+u^12)/(X^2*t):=by
       calc
        u^(3/2:ℝ)/(X*t)
         = (u^(3/2:ℝ)/(X*t))*1:=(mul_one _).symm
        _<=(u^(3/2:ℝ)/(X*t))*(u^10/X):=mul_le_mul_of_nonneg_left hm10 (by positivity)
        _=(u^(3/2:ℝ)*u^10)/(X^2*t):=by ring
        _<=(u^11+u^12)/(X^2*t):=div_le_div_of_nonneg_right hu_split (by positivity)
      have hu11:u^11=(s:ℝ)^11*d^(2*11):=by dsimp only [u];rw [mul_pow,← pow_mul]
      have hu12:u^12=(s:ℝ)^12*d^(2*12):=by dsimp only [u];rw [mul_pow,← pow_mul]
      calc
       AstarFun s/(y:ℝ)*pWeight cSeq t s
        ≤ ((15/2:ℝ)*((u^11+u^12)/(X^2*t)))*pWeight cSeq t s :=
         mul_le_mul_of_nonneg_right (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by norm_num))) hp_nn
       _=((15/2:ℝ)/X^2) *
         ((s:ℝ)^11*d^(2*11)/t*pWeight cSeq t s +
          (s:ℝ)^12*d^(2*12)/t*pWeight cSeq t s):=by rw [hu11,hu12];ring
     linarith
    ·
     have ht_half:t < 1/2:=by dsimp only [d,S3.deltaOfQ] at hd_half;linarith
     have ht2t:t*(2 - t)<=3/4:=by nlinarith
     have hp_div_t:pWeight cSeq t s/t<=t^2*(3/4:ℝ)^(s - 3):=by
      have h1:=pWeight_geom_le ht0 ht1 s (by omega)
      have h2':(t*(2 - t))^(s - 1)=(t*(2 - t))^4*(t*(2 - t))^(s - 5):=by
       rw [← pow_add,show 4+(s - 5)=s - 1 by omega]
      have h4':(t*(2 - t))^(s - 5)<=(3/4:ℝ)^(s - 5):=pow_le_pow_left₀ (by positivity) ht2t _
      have ht_tiny:t<=1/1000:=by
       have hX_pow:=Real.rpow_le_rpow_of_nonpos (by norm_num:(0:ℝ) < 10^20) hX20 (by norm_num : -(17/20:ℝ)<=0)
       have hnum:(10^20:ℝ)^(-(17/20:ℝ))=1/10^17:=by
        rw [show (10^20:ℝ)=(10:ℝ)^(20:ℝ) by norm_num,← Real.rpow_mul (by norm_num),
         show (20:ℝ) * -(17/20:ℝ) = -(17:ℝ) by norm_num,Real.rpow_neg (by norm_num),one_div];norm_num
       have h12:(12:ℝ)*(1/10^17)<=1/1000:=by norm_num
       have ht_le':t<=12*X^(-(17/20:ℝ)):=ht_le
       linarith
      have h5':(1/2:ℝ)*(2 - t)*(t*(2 - t))^4/t<=t^2*(3/4:ℝ)^2:=by
       have h2t5:(2 - t)^5<=32:=by
        calc
         (2 - t)^5<=2^5:=pow_le_pow_left₀ h2t_pos.le (by linarith) 5
         _=32:=by norm_num
       have hcoef:(1/2:ℝ)*(2 - t)^5*t<=(3/4:ℝ)^2:=by nlinarith
       have heq:(1/2:ℝ)*(2 - t)*(t*(2 - t))^4/t=((1/2:ℝ)*(2 - t)^5*t)*t^2:=by
        field_simp [ht0.ne']
       rw [heq]
       calc
        ((1/2:ℝ)*(2 - t)^5*t)*t^2<=(3/4:ℝ)^2*t^2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg t)
        _=t^2*(3/4:ℝ)^2:=mul_comm _ _
      have h6':(3/4:ℝ)^2*(3/4:ℝ)^(s - 5)=(3/4:ℝ)^(s - 3):=by
       rw [← pow_add,show 2+(s - 5)=s - 3 by omega]
      calc
       pWeight cSeq t s/t
        ≤ (1/2:ℝ)*(2 - t)*((t*(2 - t))^4*(t*(2 - t))^(s - 5))/t:=by
         rw [← h2'];exact div_le_div_of_nonneg_right h1 ht0.le
       _=((1/2:ℝ)*(2 - t)*(t*(2 - t))^4/t)*(t*(2 - t))^(s - 5):=by ring
       _<=(t^2*(3/4:ℝ)^2)*(3/4:ℝ)^(s - 5):=mul_le_mul h5' h4' (by positivity) (by positivity)
       _=t^2*(3/4:ℝ)^(s - 3):=by rw [mul_assoc,h6']
     have ht2_le:t^2/X<=144/X^2:=by
      have h1:t^2<=(12*X^(-(17/20:ℝ)))^2:=pow_le_pow_left₀ ht0.le ht_le 2
      rw [mul_pow,← Real.rpow_natCast (X^(-(17/20:ℝ))) 2,← Real.rpow_mul hX_pos.le] at h1
      push_cast at h1
      have h2:X^(-(17/20:ℝ)*2)<=X^(-1:ℝ) :=
       Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_neg_one] at h2
      have h3:t^2<=144*X⁻¹:=h1.trans (by
       have:=mul_le_mul_of_nonneg_left h2 (by norm_num:(0:ℝ)<=12^2)
       linarith [show (12:ℝ)^2=144 by norm_num])
      calc
       t^2/X<=144*X⁻¹/X:=div_le_div_of_nonneg_right h3 hX_pos.le
       _=144/X^2:=by field_simp [hX_pos.ne']
     have hs32_sq:(s:ℝ)^(3/2:ℝ)<=(((s - 3:ℕ):ℝ)+3)^2:=by
      have hse:((s - 3:ℕ):ℝ)+3=(s:ℝ):=by
       have:s - 3+3=s:=by omega
       exact_mod_cast this
      rw [hse,← Real.rpow_natCast (s:ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega:1<=s)) (by norm_num)
     have h2:AstarFun s/(y:ℝ)*pWeight cSeq t s<=gA2 s:=by
      dsimp only [gA2];rw [if_neg (by omega:¬ s < 3)]
      have hd3:d^3<=d:=by nlinarith [sq_nonneg d]
      calc
       AstarFun s/(y:ℝ)*pWeight cSeq t s
        ≤ (5*(s:ℝ)^(3/2:ℝ)/(y:ℝ))*pWeight cSeq t s :=
         mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hAs_bd hy_pos.le) hp_nn
       _=5*(t/(y:ℝ))*(s:ℝ)^(3/2:ℝ)*(pWeight cSeq t s/t):=by
         field_simp [hy_pos.ne',ht0.ne']
       _<=5*((3/2:ℝ)*d^3/X)*(((s - 3:ℕ):ℝ)+3)^2*(t^2*(3/4:ℝ)^(s - 3)):=by
         apply mul_le_mul _ hp_div_t (div_nonneg hp_nn ht0.le) (by positivity)
         exact mul_le_mul (mul_le_mul_of_nonneg_left hty (by norm_num)) hs32_sq (by positivity) (by positivity)
       _=(15/2:ℝ)*d^3*(t^2/X)*(((s - 3:ℕ):ℝ)+3)^2*(3/4:ℝ)^(s - 3):=by ring
       _<=(15*144*d/X^2)*(((s - 3:ℕ):ℝ)+3)^2*(3/4:ℝ)^(s - 3):=by
         apply mul_le_mul_of_nonneg_right _ (by positivity)
         apply mul_le_mul_of_nonneg_right _ (by positivity)
         calc
          (15/2:ℝ)*d^3*(t^2/X)
           ≤ (15/2:ℝ)*d*(144/X^2):=mul_le_mul (mul_le_mul_of_nonneg_left hd3 (by norm_num)) ht2_le (by positivity) (by positivity)
          _=(15/2:ℝ)*144*d/X^2:=by ring
          _<=15*144*d/X^2 :=
            div_le_div_of_nonneg_right (by linarith:(15/2:ℝ)*144*d<=15*144*d) (sq_nonneg X)
     linarith
 have hsumA:=Summable.of_nonneg_of_le hnnA hleA (hgA1_sum.add hgA2_sum)
 refine ⟨hsumA,?_⟩
 have hts:=hsumA.tsum_le_tsum hleA (hgA1_sum.add hgA2_sum)
 rw [hgA1_sum.tsum_add hgA2_sum] at hts
 have hg1_val:∑' s:ℕ,gA1 s<=(15/2:ℝ)*(E1_11+E1_12)*d/X^2:=by
  dsimp only [gA1];rw [tsum_mul_left,hsum11.tsum_add hsum12]
  calc
   ((15/2:ℝ)/X^2)*((∑' s:ℕ,_)+(∑' s:ℕ,_))
    ≤ ((15/2:ℝ)/X^2)*(E1_11*d+E1_12*d) :=
     mul_le_mul_of_nonneg_left (add_le_add hbd11 hbd12) (by positivity)
   _=(15/2:ℝ)*(E1_11+E1_12)*d/X^2:=by ring
 have hg2_val:∑' s:ℕ,gA2 s<=15*144*64*G2*d/X^2:=by
  have hsplit:∑' s:ℕ,gA2 s=∑' r:ℕ,gA2 (r+3):=by
   have h0:gA2 0=0:=by simp [gA2]
   have h1:gA2 1=0:=by simp [gA2]
   have h2:gA2 2=0:=by simp [gA2]
   rw [hgA2_sum.tsum_eq_zero_add,h0,zero_add,
    ((summable_nat_add_iff 1).mpr hgA2_sum).tsum_eq_zero_add,h1,zero_add,
    ((summable_nat_add_iff 2).mpr hgA2_sum).tsum_eq_zero_add,h2,zero_add]
  rw [hsplit]
  have hcongr:∀ r:ℕ,gA2 (r+3)=(15*144*d/X^2)*(((r:ℝ)+3)^2*(3/4:ℝ)^r):=fun r => by
   dsimp only [gA2];rw [if_neg (by omega:¬ r+3 < 3),Nat.add_sub_cancel];ring
  rw [tsum_congr hcongr,tsum_mul_left]
  have hbdG2':∑' r:ℕ,((r:ℝ)+3)^2*(3/4:ℝ)^r<=64*G2:=by
   have h64:(1 - (3/4:ℝ))^3=(64:ℝ)⁻¹:=by norm_num
   rw [h64,div_inv_eq_mul] at hbdG2;linarith
  calc
   (15*144*d/X^2)*∑' r:ℕ,((r:ℝ)+3)^2*(3/4:ℝ)^r
    ≤ (15*144*d/X^2)*(64*G2):=mul_le_mul_of_nonneg_left hbdG2' (by positivity)
   _=15*144*64*G2*d/X^2:=by ring
 linarith [show ((15/2:ℝ)*(E1_11+E1_12)+15*144*64*G2)*d/X^2 =
  (15/2:ℝ)*(E1_11+E1_12)*d/X^2+15*144*64*G2*d/X^2 by ring]
private lemma local_w_eq {m y s:ℕ} (hm:2<=m) (hy:1<=y) (hs:s ∈ S_cut m y) :
  2*(y:ℝ)*b (s - 1) (y+1)*Wfun ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ)/Wfun (m:ℝ) (y:ℝ) =
   pWeight cSeq (tOfQ ((m:ℝ)/(y:ℝ))) s *
    (b (s - 1) (y+1)/((y:ℝ)^(s - 1)*cSeq (s - 1))) *
    Real.exp (Bfun (m:ℝ) (y:ℝ) (s:ℝ)+epsFun (m:ℝ) (y:ℝ) (s:ℝ)):=by
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
 have hy_pos:(0:ℝ) < (y:ℝ):=Nat.cast_pos.mpr hy
 have ht:=S3.tOfQ_mem (div_pos hm_pos hy_pos)
 have hs_mem:=Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
 have hs_lt_m:(s:ℝ) < (m:ℝ):=by exact_mod_cast (by omega:s < m)
 have hcm:((m - s:ℕ):ℝ)=(m:ℝ) - (s:ℝ):=Nat.cast_sub (by omega)
 have hcy:((y+1:ℕ):ℝ)=(y:ℝ)+1:=by push_cast;rfl
 rw [mul_div_assoc,hcm,hcy,S3.W_ratio hm_pos hy_pos hs_lt_m]
 unfold pWeight S3.hstar S3.zFun
 rw [if_neg (by omega:s≠0)]
 have hy_pow_ne:(y:ℝ)^(s - 1)≠0:=pow_ne_zero _ hy_pos.ne'
 have hc_ne:cSeq (s - 1)≠0:=(cSeq_pos (s - 1)).ne'
 have hys:(y:ℝ)^s=(y:ℝ)*(y:ℝ)^(s - 1):=by
  conv_lhs => rw [show s=(s - 1)+1 by omega,pow_succ']
 rw [Real.rpow_natCast,div_pow,div_pow,hys]
 field_simp [hy_pos.ne',hy_pow_ne,hc_ne,ht.1.ne']
private lemma local_Beps_S {m y s:ℕ} (hm:2<=m) (hy:100<=y)
  (hX20:(10^20:ℝ)<=Xfun (m:ℝ) (y:ℝ)) (hs:s ∈ S_cut m y) :
  let u:=(s:ℝ)*deltaOfQ ((m:ℝ)/(y:ℝ))^2
  let X:=Xfun (m:ℝ) (y:ℝ)
  |Bfun (m:ℝ) (y:ℝ) (s:ℝ)| ≤ 33*(u+u^2)/X ∧
  |epsFun (m:ℝ) (y:ℝ) (s:ℝ)| ≤ 3000*(u^2+u^3)/X^2 ∧
  |Bfun (m:ℝ) (y:ℝ) (s:ℝ)| ≤ 1/1000 ∧
  |epsFun (m:ℝ) (y:ℝ) (s:ℝ)| ≤ 1/1000:=by
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
 have hy_pos:(0:ℝ) < (y:ℝ):=Nat.cast_pos.mpr (by omega)
 have hy1:1<=y:=by omega
 set d:=deltaOfQ ((m:ℝ)/(y:ℝ))
 set X:=Xfun (m:ℝ) (y:ℝ)
 have hX_pos:0 < X:=by linarith
 have hfilt:=Finset.mem_filter.mp hs
 have hs_mem:=Finset.mem_Icc.mp hfilt.1
 have hu_le:(s:ℝ)*d^2<=X^((1:ℝ)/10):=hfilt.2.1
 have hs1:(1:ℝ)<=(s:ℝ):=by exact_mod_cast hs_mem.1
 have hs2:(s:ℝ)<=(m:ℝ)/2:=by
  have:2*s<=m:=by omega
  have:(2:ℝ)*(s:ℝ)<=(m:ℝ):=by exact_mod_cast this
  linarith
 have hB:=S3.Bfun_bound hm_pos hy_pos hs1
 have he:=S3.epsFun_bound hm_pos (by exact_mod_cast hy1:(1:ℝ)<=(y:ℝ)) hs1 hs2
 set u:=(s:ℝ)*d^2
 have hu_nn:0<=u:=by positivity
 have hX10_le:X^((1:ℝ)/10)<=X^((1:ℝ)/5) :=
  Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
 have hu2_le:u^2<=X^((1:ℝ)/5):=by
  calc
   u^2<=(X^((1:ℝ)/10))^2:=pow_le_pow_left₀ hu_nn hu_le 2
   _=X^((1:ℝ)/5):=by rw [← Real.rpow_natCast,← Real.rpow_mul hX_pos.le];norm_num
 have hu3_le:u^3<=X^((3:ℝ)/10):=by
  calc
   u^3<=(X^((1:ℝ)/10))^3:=pow_le_pow_left₀ hu_nn hu_le 3
   _=X^((3:ℝ)/10):=by rw [← Real.rpow_natCast,← Real.rpow_mul hX_pos.le];norm_num
 have hB_small:33*(u+u^2)/X<=1/1000:=by
  have h1:u+u^2<=2*X^((1:ℝ)/5):=by linarith
  have h2:X^((1:ℝ)/5)/X<=1/10^16:=by
   rw [show X^((1:ℝ)/5)/X=X^(-(4/5:ℝ)) by
    rw [show X^((1:ℝ)/5)/X=X^((1:ℝ)/5)/X^(1:ℝ) by rw [Real.rpow_one],
     ← Real.rpow_sub hX_pos];norm_num]
   have h3:=Real.rpow_le_rpow_of_nonpos (by norm_num:(0:ℝ) < 10^20) hX20 (by norm_num : -(4/5:ℝ)<=0)
   have h4:(10^20:ℝ)^(-(4/5:ℝ))=1/10^16:=by
    rw [show (10^20:ℝ)=(10:ℝ)^(20:ℝ) by norm_num,← Real.rpow_mul (by norm_num),
     show (20:ℝ) * -(4/5:ℝ) = -(16:ℝ) by norm_num,Real.rpow_neg (by norm_num),one_div];norm_num
   linarith
  calc
   33*(u+u^2)/X<=66*(X^((1:ℝ)/5)/X):=by
     have hdiv:=div_le_div_of_nonneg_right h1 hX_pos.le
     linarith [show 33*(u+u^2)/X=33*((u+u^2)/X) by ring,
      show 2*X^((1:ℝ)/5)/X=2*(X^((1:ℝ)/5)/X) by ring]
   _<=66*(1/10^16):=mul_le_mul_of_nonneg_left h2 (by norm_num)
   _<=1/1000:=by norm_num
 have he_small:3000*(u^2+u^3)/X^2<=1/1000:=by
  have hX_le:X^((1:ℝ)/5)<=X^((3:ℝ)/10) :=
   Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h1:u^2+u^3<=2*X^((3:ℝ)/10):=by linarith
  have h2:X^((3:ℝ)/10)/X^2<=1/10^34:=by
   rw [show X^((3:ℝ)/10)/X^2=X^(-(17/10:ℝ)) by
    rw [← Real.rpow_natCast X 2,← Real.rpow_sub hX_pos];norm_num]
   have h3:=Real.rpow_le_rpow_of_nonpos (by norm_num:(0:ℝ) < 10^20) hX20 (by norm_num : -(17/10:ℝ)<=0)
   have h4:(10^20:ℝ)^(-(17/20:ℝ))=(10^20:ℝ)^(-(17/20:ℝ)):=rfl
   have h4':(10^20:ℝ)^(-(17/10:ℝ))=1/10^34:=by
    rw [show (10^20:ℝ)=(10:ℝ)^(20:ℝ) by norm_num,← Real.rpow_mul (by norm_num),
     show (20:ℝ) * -(17/10:ℝ) = -(34:ℝ) by norm_num,Real.rpow_neg (by norm_num),one_div];norm_num
   linarith
  calc
   3000*(u^2+u^3)/X^2<=6000*(X^((3:ℝ)/10)/X^2):=by
     have hdiv:=div_le_div_of_nonneg_right h1 (sq_nonneg X)
     linarith [show 3000*(u^2+u^3)/X^2=3000*((u^2+u^3)/X^2) by ring,
      show 2*X^((3:ℝ)/10)/X^2=2*(X^((3:ℝ)/10)/X^2) by ring]
   _<=6000*(1/10^34):=mul_le_mul_of_nonneg_left h2 (by norm_num)
   _<=1/1000:=by norm_num
 exact ⟨hB,he,hB.trans hB_small,he.trans he_small⟩
set_option maxHeartbeats 800000 in
private lemma local_drift_ge :
  ∃ X0:ℝ,(10^20:ℝ)<=X0 ∧
   ∀ m y:ℕ,2<=m->100<=y->X0<=Xfun (m:ℝ) (y:ℝ) →
    let d:=deltaOfQ ((m:ℝ)/(y:ℝ))
    (1/4:ℝ)*d ≤
     ∑ s ∈ S_cut m y,(2*(y:ℝ)*b (s - 1) (y+1)*Wfun ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ)/Wfun (m:ℝ) (y:ℝ)) *
      ((s:ℝ)*d^2):=by
 obtain ⟨D1,hD1_pos,hD1⟩:=pWeight_compl_moment_le 1
 refine ⟨max (10^20:ℝ) (12*D1+1),le_max_left _ _,?_⟩
 intro m y hm hy hX0
 dsimp only
 set d:=deltaOfQ ((m:ℝ)/(y:ℝ))
 set t:=tOfQ ((m:ℝ)/(y:ℝ))
 set X:=Xfun (m:ℝ) (y:ℝ)
 have hX20:(10^20:ℝ)<=X:=(le_max_left _ _).trans hX0
 have hX_pos:0 < X:=by linarith
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
 have hy_pos:(0:ℝ) < (y:ℝ):=Nat.cast_pos.mpr (by omega)
 have hy1:1<=y:=by omega
 have hq_pos:0 < (m:ℝ)/(y:ℝ):=div_pos hm_pos hy_pos
 have ht:=S3.tOfQ_mem hq_pos
 have hd0:0 < d:=S3.deltaOfQ_pos hq_pos
 have hd_eq:1 - t=d:=rfl
 obtain ⟨hs_s1,_⟩:=S4.pWeight_moment_Q cSeq_zero cSeq_nn cSeq_le cSeq_conv 0 ht.1 ht.2
 have hs_s1':Summable (fun s:ℕ => (s:ℝ)*pWeight cSeq t s):=by simpa using hs_s1
 have heq_s1:=S4.pWeight_moment_1 cSeq_zero cSeq_nn cSeq_le cSeq_conv ht.1 ht.2
 have hw_lo:∀ s ∈ S_cut m y,(3/4:ℝ)*(((s:ℝ)*d^2)*pWeight cSeq t s) ≤
   (2*(y:ℝ)*b (s - 1) (y+1)*Wfun ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ)/Wfun (m:ℝ) (y:ℝ)) *
    ((s:ℝ)*d^2):=by
  intro s hs
  have hs_mem:=Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
  rw [local_w_eq hm hy1 hs]
  obtain ⟨_,_,hB_sm,he_sm⟩:=local_Beps_S hm hy hX20 hs
  have hR1:1<=b (s - 1) (y+1)/((y:ℝ)^(s - 1)*cSeq (s - 1)):=by
   rw [one_le_div (mul_pos (pow_pos hy_pos _) (cSeq_pos _))]
   exact bR_ge_catalan (s - 1) y
  have hexp_lo:3/4<=Real.exp (Bfun (m:ℝ) (y:ℝ) (s:ℝ)+epsFun (m:ℝ) (y:ℝ) (s:ℝ)):=by
   have h1:=exp_ge_one_add (Bfun (m:ℝ) (y:ℝ) (s:ℝ)+epsFun (m:ℝ) (y:ℝ) (s:ℝ))
   have hBl:=(abs_le.mp hB_sm).1
   have hel:=(abs_le.mp he_sm).1
   linarith
  have hp_nn:=S4.pWeight_nonneg cSeq_nn ht.1 ht.2 s
  have h1:(3/4:ℝ)*pWeight cSeq t s<=pWeight cSeq t s *
    (b (s - 1) (y+1)/((y:ℝ)^(s - 1)*cSeq (s - 1))) *
    Real.exp (Bfun (m:ℝ) (y:ℝ) (s:ℝ)+epsFun (m:ℝ) (y:ℝ) (s:ℝ)):=by
   calc
    (3/4:ℝ)*pWeight cSeq t s=pWeight cSeq t s*1*(3/4:ℝ):=by ring
    _<=pWeight cSeq t s*(b (s - 1) (y+1)/((y:ℝ)^(s - 1)*cSeq (s - 1))) *
      Real.exp (Bfun (m:ℝ) (y:ℝ) (s:ℝ)+epsFun (m:ℝ) (y:ℝ) (s:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hR1 hp_nn) hexp_lo (by norm_num) (mul_nonneg hp_nn (by linarith))
  calc
   (3/4:ℝ)*(((s:ℝ)*d^2)*pWeight cSeq t s)
    = ((3/4:ℝ)*pWeight cSeq t s)*((s:ℝ)*d^2):=by ring
   _<=(pWeight cSeq t s*(b (s - 1) (y+1)/((y:ℝ)^(s - 1)*cSeq (s - 1))) *
      Real.exp (Bfun (m:ℝ) (y:ℝ) (s:ℝ)+epsFun (m:ℝ) (y:ℝ) (s:ℝ))) *
      ((s:ℝ)*d^2):=mul_le_mul_of_nonneg_right h1 (by positivity)
 have hsum_lo:=Finset.sum_le_sum hw_lo
 rw [← Finset.mul_sum] at hsum_lo
 obtain ⟨hD1_s,hD1_b⟩:=hD1 m y hm hy hX20
 have hu_tot:∑' s:ℕ,((s:ℝ)*d^2)*pWeight cSeq t s=(1+d)*d/2:=by
  have hc:∀ s:ℕ,((s:ℝ)*d^2)*pWeight cSeq t s=d^2*((s:ℝ)*pWeight cSeq t s):=fun s => by ring
  rw [tsum_congr hc,tsum_mul_left,heq_s1,hd_eq]
  field_simp [hd0.ne']
 have hsplit_u:∑ s ∈ S_cut m y,((s:ℝ)*d^2)*pWeight cSeq t s =
   (1+d)*d/2 - ∑' s:ℕ,(if s ∈ S_cut m y then 0 else ((s:ℝ)*d^2)^1*pWeight cSeq t s):=by
  let uS:ℕ->ℝ:=fun s => if s ∈ S_cut m y then ((s:ℝ)*d^2)*pWeight cSeq t s else 0
  let uC:ℕ->ℝ:=fun s => if s ∈ S_cut m y then 0 else ((s:ℝ)*d^2)^1*pWeight cSeq t s
  have huS_sum:Summable uS:=summable_of_ne_finset_zero (s:=S_cut m y) fun s hs => if_neg hs
  have huS_eq:∑' s:ℕ,uS s=∑ s ∈ S_cut m y,((s:ℝ)*d^2)*pWeight cSeq t s:=by
   rw [tsum_eq_sum (s:=S_cut m y) (fun s hs => if_neg hs)]
   exact Finset.sum_congr rfl fun s hs => if_pos hs
  have hadd:∑' s:ℕ,((s:ℝ)*d^2)*pWeight cSeq t s=(∑' s:ℕ,uS s)+∑' s:ℕ,uC s:=by
   rw [← huS_sum.tsum_add hD1_s]
   congr 1;ext s;dsimp only [uS,uC];split_ifs <;> simp [d,t]
  linarith [hu_tot,huS_eq]
 have hD1_small:D1*d/X^2<=d/12:=by
  have hX_ge_D1:12*D1<=X:=le_trans (by linarith:12*D1<=12*D1+1) ((le_max_right _ _).trans hX0)
  have hX2:X<=X^2:=by nlinarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hX_pos) (by norm_num)]
  nlinarith
 have hdrift_in:d/2 - d/12<=∑ s ∈ S_cut m y,((s:ℝ)*d^2)*pWeight cSeq t s:=by
  have h1:d/2<=(1+d)*d/2:=by nlinarith
  linarith [hsplit_u,hD1_b,hD1_small]
 linarith [hsum_lo,hdrift_in]
set_option maxHeartbeats 800000 in
private lemma local_sum_le :
  ∃ C1:ℝ,0 < C1 ∧
   ∀ m y:ℕ,2<=m->100<=y->(10^20:ℝ)<=Xfun (m:ℝ) (y:ℝ) →
    let d:=deltaOfQ ((m:ℝ)/(y:ℝ))
    let X:=Xfun (m:ℝ) (y:ℝ)
    (∑ s ∈ S_cut m y,2*(y:ℝ)*b (s - 1) (y+1)*Wfun ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ)/Wfun (m:ℝ) (y:ℝ)) ≤
     1+C1*d/X^2:=by
 obtain ⟨Cloc,hCloc_pos,hCloc⟩:=S2.b_local_R_upper S1.b_eq_sum_U cSeq_eq Ucoeff_le
  (fun n => S1.U_ps_nonneg 1 n) (by simp [S1.A]) S1.A_nonneg S1.A_le_sharp
 obtain ⟨D0,hD0_pos,hD0⟩:=pWeight_compl_moment_le 0
 obtain ⟨D1,hD1_pos,hD1⟩:=pWeight_compl_moment_le 1
 obtain ⟨D2,hD2_pos,hD2⟩:=pWeight_compl_moment_le 2
 obtain ⟨C2,hC2_pos,hC2⟩:=S4.pWeight_u_moment_le cSeq_zero cSeq_nn cSeq_le cSeq_conv 2 (by omega)
 obtain ⟨C3,hC3_pos,hC3⟩:=S4.pWeight_u_moment_le cSeq_zero cSeq_nn cSeq_le cSeq_conv 3 (by omega)
 obtain ⟨C4,hC4_pos,hC4⟩:=S4.pWeight_u_moment_le cSeq_zero cSeq_nn cSeq_le cSeq_conv 4 (by omega)
 obtain ⟨E12,hE12_pos,hE12⟩:=pWeight_div_t_moment_le 1 2 (by omega) (by omega)
 obtain ⟨E13,hE13_pos,hE13⟩:=pWeight_div_t_moment_le 1 3 (by omega) (by omega)
 obtain ⟨E14,hE14_pos,hE14⟩:=pWeight_div_t_moment_le 1 4 (by omega) (by omega)
 obtain ⟨E23,hE23_pos,hE23⟩:=pWeight_div_t_moment_le 2 3 (by omega) (by omega)
 obtain ⟨CA,hCA_pos,hCA⟩:=Astar_compl_bound
 let C1:ℝ:=(D0+33*(D1+D2)+CA)+66000*(C2+C3+C4) +
  (495/2:ℝ)*(E12+2*E13+E14)+(9/2:ℝ)*Cloc*E23
 refine ⟨C1,by positivity,?_⟩
 intro m y hm hy hX20
 dsimp only
 set d:=deltaOfQ ((m:ℝ)/(y:ℝ))
 set t:=tOfQ ((m:ℝ)/(y:ℝ))
 set X:=Xfun (m:ℝ) (y:ℝ)
 have hX_pos:0 < X:=by linarith
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
 have hy_pos:(0:ℝ) < (y:ℝ):=Nat.cast_pos.mpr (by omega)
 have hy1:1<=y:=by omega
 have hq_pos:0 < (m:ℝ)/(y:ℝ):=div_pos hm_pos hy_pos
 have ht:=S3.tOfQ_mem hq_pos
 have ht0:0 < t:=ht.1
 have ht1:t < 1:=ht.2
 have hd0:0 < d:=S3.deltaOfQ_pos hq_pos
 have hd1:d < 1:=S3.deltaOfQ_lt_one hq_pos.le
 have hd_eq:1 - t=d:=rfl
 let w:ℕ->ℝ:=fun s => 2*(y:ℝ)*b (s - 1) (y+1) *
  Wfun ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ)/Wfun (m:ℝ) (y:ℝ)
 let Rrat:ℕ->ℝ:=fun s => b (s - 1) (y+1)/((y:ℝ)^(s - 1)*cSeq (s - 1))
 let remR:ℕ->ℝ:=fun s => if s<=2 then 0 else Cloc*(s:ℝ)^3/(y:ℝ)^2
 have hR_le:∀ s ∈ S_cut m y,Rrat s<=1+AstarFun s/(y:ℝ)+remR s:=by
  intro s hs
  have hfilt:=Finset.mem_filter.mp hs
  have hs_mem:=Finset.mem_Icc.mp hfilt.1
  rcases show s=1∨s=2∨3<=s by omega with rfl | rfl | hs3
  ·
   dsimp only [Rrat,AstarFun,remR];simp [S1.b_zero,cSeq_zero]
  ·
   dsimp only [Rrat,AstarFun,remR]
   simp only [show ¬ (2<=1) by omega,show (2:ℕ)<=2 by omega,↓reduceIte,add_zero,
    Nat.sub_self,u1Seq_zero,zero_div]
   have hc1:cSeq 1=1:=by rw [cSeq_eq];norm_num [S2.rf]
   rw [show 2 - 1=1 by omega,bR_one,hc1,pow_one,mul_one]
   exact le_of_eq (by push_cast;field_simp [hy_pos.ne'];ring)
  ·
   dsimp only [Rrat,AstarFun,remR]
   rw [if_neg (by omega:¬ s<=1),if_neg (by omega:¬ s<=2)]
   exact hCloc s y (by omega) hy1 hfilt.2.2
 have hAstar_div_le5:∀ s ∈ S_cut m y,0<=AstarFun s/(y:ℝ)∧AstarFun s/(y:ℝ)<=5:=by
  intro s hs
  have hsy:=(Finset.mem_filter.mp hs).2.2
  dsimp only [AstarFun]
  split_ifs with hs1
  ·
   simp
  ·
   have hs2:2<=s:=by omega
   have hnn:0<=((s:ℝ) - 1)+u1Seq (s - 2)/cSeq (s - 1):=by
    have h1:(1:ℝ)<=(s:ℝ):=by exact_mod_cast (by omega:1<=s)
    have h2:0<=u1Seq (s - 2):=S1.U_ps_nonneg 1 (s - 2)
    have h3:0 < cSeq (s - 1):=cSeq_pos (s - 1)
    positivity
   refine ⟨div_nonneg hnn hy_pos.le,?_⟩
   rw [div_le_iff₀ hy_pos]
   exact (Astar_le hs2).trans (by linarith)
 obtain ⟨hs_p,heq_p⟩:=S4.pWeight_tsum_one cSeq_zero cSeq_nn cSeq_le cSeq_conv ht0 ht1
 obtain ⟨hs_s1,_⟩:=S4.pWeight_moment_Q cSeq_zero cSeq_nn cSeq_le cSeq_conv 0 ht0 ht1
 have hs_s1':Summable (fun s:ℕ => (s:ℝ)*pWeight cSeq t s):=by simpa using hs_s1
 have heq_s1:=S4.pWeight_moment_1 cSeq_zero cSeq_nn cSeq_le cSeq_conv ht0 ht1
 obtain ⟨hs_s2,_⟩:=S4.pWeight_moment_Q cSeq_zero cSeq_nn cSeq_le cSeq_conv 1 ht0 ht1
 have hs_s2':Summable (fun s:ℕ => (s:ℝ)^2*pWeight cSeq t s):=by simpa using hs_s2
 have heq_s2:=S4.pWeight_moment_2 cSeq_zero cSeq_nn cSeq_le cSeq_conv ht0 ht1
 obtain ⟨hs_As,heq_As⟩:=S4.pWeight_moment_Astar cSeq_zero cSeq_nn cSeq_le cSeq_pos cSeq_conv
  phSeq_zero phSeq_nn phSeq_le phSeq_sq u1Seq_eq ht0 ht1
 change Summable (fun s:ℕ => AstarFun s*pWeight cSeq t s) at hs_As
 change ∑' s:ℕ,AstarFun s*pWeight cSeq t s=_ at heq_As
 let f1:ℕ->ℝ:=fun s => (1+Bfun (m:ℝ) (y:ℝ) (s:ℝ)+AstarFun s/(y:ℝ))*pWeight cSeq t s
 have hf1_sum_eq:Summable f1∧∑' s:ℕ,f1 s=1:=by
  let P:=S3.Pfun (m:ℝ) d
  let c0 := -P*(d*(2+d)/2)*S3.Ffun d+(1/2:ℝ)*(P*(d*(2+2*d+d^2)/(2*(1+d))))
  let c1 := -P*(1 - d^2)*S3.Ffun d+1/(m:ℝ)+(1/2:ℝ)*(P*(-2*d*(1+d)))
  let c2:=(1/2:ℝ)*(P*(2*d^2))
  have hdec:∀ s:ℕ,f1 s=(1+c0)*pWeight cSeq t s+c1*((s:ℝ)*pWeight cSeq t s) +
    c2*((s:ℝ)^2*pWeight cSeq t s)+(1/(y:ℝ))*(AstarFun s*pWeight cSeq t s):=fun s => by
   dsimp only [f1];rw [S3.Bfun_poly_decomp (m:ℝ) (y:ℝ) (s:ℝ)]
   dsimp only [c0,c1,c2,P,d];ring
  have hs1:Summable (fun s:ℕ => (1+c0)*pWeight cSeq t s):=hs_p.mul_left _
  have hs2:Summable (fun s:ℕ => c1*((s:ℝ)*pWeight cSeq t s)):=hs_s1'.mul_left _
  have hs3:Summable (fun s:ℕ => c2*((s:ℝ)^2*pWeight cSeq t s)):=hs_s2'.mul_left _
  have hs4:Summable (fun s:ℕ => (1/(y:ℝ))*(AstarFun s*pWeight cSeq t s)):=hs_As.mul_left _
  refine ⟨(((hs1.add hs2).add hs3).add hs4).congr (fun s => (hdec s).symm),?_⟩
  rw [tsum_congr hdec,((hs1.add hs2).add hs3).tsum_add hs4,(hs1.add hs2).tsum_add hs3,hs1.tsum_add hs2,
   tsum_mul_left,tsum_mul_left,tsum_mul_left,tsum_mul_left,heq_p,heq_s1,heq_s2,heq_As]
  have hcancel:=S3.E_p_cancel_alg hm_pos hy_pos
  change c0+c1*((1+d)/(2*d))+c2*((1+d)*(1+d^2)/(4*d^3)) +
   (1 - d)/(2*d^2*(y:ℝ))=0 at hcancel
  rw [hd_eq]
  have h4:(1/(y:ℝ))*((1 - d)/(2*d^2))=(1 - d)/(2*d^2*(y:ℝ)):=by
   field_simp [hy_pos.ne',hd0.ne']
  rw [h4];linarith
 have hAstar_compl:=hCA m y hm hy hX20
 let eTerm:ℕ->ℝ:=fun s =>
  let u:=(s:ℝ)*d^2
  11000*(u^2+u^3+u^4)/X^2
 have hw_pt:∀ s ∈ S_cut m y,
   w s<=f1 s+6*eTerm s*pWeight cSeq t s +
    (AstarFun s/(y:ℝ)) * |Bfun (m:ℝ) (y:ℝ) (s:ℝ)| * pWeight cSeq t s +
    2*remR s*pWeight cSeq t s:=by
  intro s hs
  change 2*(y:ℝ)*b (s - 1) (y+1)*Wfun ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ)/Wfun (m:ℝ) (y:ℝ)<=_
  rw [local_w_eq hm hy1 hs]
  obtain ⟨hB,he,hB_sm,he_sm⟩:=local_Beps_S hm hy hX20 hs
  have hR:=hR_le s hs
  obtain ⟨hAs0,hAs5⟩:=hAstar_div_le5 s hs
  have hrem_nn:0<=remR s:=by dsimp only [remR];split_ifs;exact le_rfl;positivity
  have hp_nn:=S4.pWeight_nonneg cSeq_nn ht0 ht1 s
  have habs_sum : |Bfun (m:ℝ) (y:ℝ) (s:ℝ)+epsFun (m:ℝ) (y:ℝ) (s:ℝ)| ≤ 1/2:=by
   have:=abs_add_le (Bfun (m:ℝ) (y:ℝ) (s:ℝ)) (epsFun (m:ℝ) (y:ℝ) (s:ℝ));linarith
  have hexp:=exp_le_quad habs_sum
  have he_le:epsFun (m:ℝ) (y:ℝ) (s:ℝ)+(Bfun (m:ℝ) (y:ℝ) (s:ℝ)+epsFun (m:ℝ) (y:ℝ) (s:ℝ))^2<=eTerm s:=by
   set u:=(s:ℝ)*d^2
   have hu_nn:0<=u:=by positivity
   have hsq:(Bfun (m:ℝ) (y:ℝ) (s:ℝ)+epsFun (m:ℝ) (y:ℝ) (s:ℝ))^2 ≤
     2*Bfun (m:ℝ) (y:ℝ) (s:ℝ)^2+2*epsFun (m:ℝ) (y:ℝ) (s:ℝ)^2:=by
    nlinarith [sq_nonneg (Bfun (m:ℝ) (y:ℝ) (s:ℝ) - epsFun (m:ℝ) (y:ℝ) (s:ℝ))]
   have hB2:Bfun (m:ℝ) (y:ℝ) (s:ℝ)^2<=2178*(u^2+u^4)/X^2:=by
    have h1:Bfun (m:ℝ) (y:ℝ) (s:ℝ)^2<=(33*(u+u^2)/X)^2:=by
     rw [← sq_abs (Bfun _ _ _)];exact pow_le_pow_left₀ (abs_nonneg _) hB 2
    have h2:(u+u^2)^2<=2*(u^2+u^4):=by nlinarith [sq_nonneg (u - u^2)]
    rw [div_pow,mul_pow] at h1
    have h3:(33:ℝ)^2*(u+u^2)^2/X^2<=2178*(u^2+u^4)/X^2 :=
     div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg X)
    exact h1.trans h3
   dsimp only [eTerm]
   have he_tight:epsFun (m:ℝ) (y:ℝ) (s:ℝ)+2*epsFun (m:ℝ) (y:ℝ) (s:ℝ)^2 ≤
     2 * |epsFun (m:ℝ) (y:ℝ) (s:ℝ)| := by
    rw [← sq_abs (epsFun _ _ _)]
    nlinarith [abs_nonneg (epsFun (m:ℝ) (y:ℝ) (s:ℝ)),le_abs_self (epsFun (m:ℝ) (y:ℝ) (s:ℝ))]
   have hdiv2:2*(3000*(u^2+u^3)/X^2)+2*(2178*(u^2+u^4)/X^2) ≤
     11000*(u^2+u^3+u^4)/X^2:=by
    have hnn2:0<=u^2/X^2:=by positivity
    have hnn3:0<=u^3/X^2:=by positivity
    have hnn4:0<=u^4/X^2:=by positivity
    linarith [show 2*(3000*(u^2+u^3)/X^2)+2*(2178*(u^2+u^4)/X^2) =
     10356*(u^2/X^2)+6000*(u^3/X^2)+4356*(u^4/X^2) by ring,
     show 11000*(u^2+u^3+u^4)/X^2 =
     11000*(u^2/X^2)+11000*(u^3/X^2)+11000*(u^4/X^2) by ring]
   linarith
  have heTerm_nn:0<=eTerm s:=by dsimp only [eTerm];positivity
  have heTerm_le:eTerm s<=1/2:=by
   set u:=(s:ℝ)*d^2
   have hu_le:u<=X^((1:ℝ)/10):=(Finset.mem_filter.mp hs).2.1
   have hu_nn:0<=u:=by positivity
   have h2:u^2<=X^((2:ℝ)/5):=by
    have:=pow_le_pow_left₀ hu_nn hu_le 2
    rw [← Real.rpow_natCast (X^((1:ℝ)/10)),← Real.rpow_mul hX_pos.le] at this
    exact this.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
   have h3:u^3<=X^((2:ℝ)/5):=by
    have:=pow_le_pow_left₀ hu_nn hu_le 3
    rw [← Real.rpow_natCast (X^((1:ℝ)/10)),← Real.rpow_mul hX_pos.le] at this
    exact this.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
   have h4:u^4<=X^((2:ℝ)/5):=by
    have:=pow_le_pow_left₀ hu_nn hu_le 4
    rw [← Real.rpow_natCast (X^((1:ℝ)/10)),← Real.rpow_mul hX_pos.le] at this
    exact this.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
   have hdec:X^((2:ℝ)/5)/X^2<=1/10^32:=by
    rw [show X^((2:ℝ)/5)/X^2=X^(-(8/5:ℝ)) by
     rw [← Real.rpow_natCast X 2,← Real.rpow_sub hX_pos];norm_num]
    have hle:=Real.rpow_le_rpow_of_nonpos (by norm_num:(0:ℝ) < 10^20) hX20 (by norm_num : -(8/5:ℝ)<=0)
    have hnum:(10^20:ℝ)^(-(8/5:ℝ))=1/10^32:=by
     rw [show (10^20:ℝ)=(10:ℝ)^(20:ℝ) by norm_num,← Real.rpow_mul (by norm_num),
      show (20:ℝ) * -(8/5:ℝ) = -(32:ℝ) by norm_num,Real.rpow_neg (by norm_num),one_div];norm_num
    linarith
   dsimp only [eTerm]
   calc
    11000*(u^2+u^3+u^4)/X^2
     ≤ 33000*(X^((2:ℝ)/5)/X^2):=by
      have hdiv:=div_le_div_of_nonneg_right (show u^2+u^3+u^4<=3*X^((2:ℝ)/5) by linarith only [h2,h3,h4]) (sq_nonneg X)
      linarith only [hdiv,show 11000*(u^2+u^3+u^4)/X^2=11000*((u^2+u^3+u^4)/X^2) by ring,
       show 3*X^((2:ℝ)/5)/X^2=3*(X^((2:ℝ)/5)/X^2) by ring]
    _<=33000*(1/10^32):=mul_le_mul_of_nonneg_left hdec (by norm_num)
    _<=1/2:=by norm_num
  have hprod_bd:Rrat s*Real.exp (Bfun (m:ℝ) (y:ℝ) (s:ℝ)+epsFun (m:ℝ) (y:ℝ) (s:ℝ)) ≤
    (1+Bfun (m:ℝ) (y:ℝ) (s:ℝ)+AstarFun s/(y:ℝ))+6*eTerm s +
     (AstarFun s/(y:ℝ)) * |Bfun (m:ℝ) (y:ℝ) (s:ℝ)| + 2*remR s:=by
   have h1:Rrat s*Real.exp (Bfun (m:ℝ) (y:ℝ) (s:ℝ)+epsFun (m:ℝ) (y:ℝ) (s:ℝ)) ≤
     (1+AstarFun s/(y:ℝ)+remR s)*(1+Bfun (m:ℝ) (y:ℝ) (s:ℝ)+eTerm s) :=
    mul_le_mul hR (hexp.trans (by linarith)) (Real.exp_pos _).le (by linarith)
   have hB_le_abs:Bfun (m:ℝ) (y:ℝ) (s:ℝ) ≤ |Bfun (m:ℝ) (y:ℝ) (s:ℝ)| := le_abs_self _
   have hB_le14:Bfun (m:ℝ) (y:ℝ) (s:ℝ)<=1/1000:=(abs_le.mp hB_sm).2
   refine h1.trans ?_
   have hcross:(AstarFun s/(y:ℝ))*Bfun (m:ℝ) (y:ℝ) (s:ℝ) ≤
     (AstarFun s/(y:ℝ)) * |Bfun (m:ℝ) (y:ℝ) (s:ℝ)| :=
    mul_le_mul_of_nonneg_left hB_le_abs hAs0
   have hrem_mul:remR s*(1+Bfun (m:ℝ) (y:ℝ) (s:ℝ)+eTerm s)<=2*remR s:=by
    have hle2:1+Bfun (m:ℝ) (y:ℝ) (s:ℝ)+eTerm s<=2:=by linarith only [hB_le14,heTerm_le]
    calc
     remR s*(1+Bfun (m:ℝ) (y:ℝ) (s:ℝ)+eTerm s)<=remR s*2:=mul_le_mul_of_nonneg_left hle2 hrem_nn
     _=2*remR s:=mul_comm _ _
   have hae:(1+AstarFun s/(y:ℝ))*eTerm s<=6*eTerm s:=by
    have hle6:1+AstarFun s/(y:ℝ)<=6:=by linarith only [hAs5]
    exact mul_le_mul_of_nonneg_right hle6 heTerm_nn
   linarith only [hcross,hrem_mul,hae,
    show (1+AstarFun s/(y:ℝ)+remR s)*(1+Bfun (m:ℝ) (y:ℝ) (s:ℝ)+eTerm s) =
     (1+Bfun (m:ℝ) (y:ℝ) (s:ℝ)+AstarFun s/(y:ℝ)) +
     (1+AstarFun s/(y:ℝ))*eTerm s+(AstarFun s/(y:ℝ))*Bfun (m:ℝ) (y:ℝ) (s:ℝ) +
     remR s*(1+Bfun (m:ℝ) (y:ℝ) (s:ℝ)+eTerm s) by ring]
  calc
   pWeight cSeq t s*Rrat s*Real.exp (Bfun (m:ℝ) (y:ℝ) (s:ℝ)+epsFun (m:ℝ) (y:ℝ) (s:ℝ))
    = (Rrat s*Real.exp (Bfun (m:ℝ) (y:ℝ) (s:ℝ)+epsFun (m:ℝ) (y:ℝ) (s:ℝ)))*pWeight cSeq t s:=by ring
   _<=((1+Bfun (m:ℝ) (y:ℝ) (s:ℝ)+AstarFun s/(y:ℝ))+6*eTerm s +
      (AstarFun s/(y:ℝ)) * |Bfun (m:ℝ) (y:ℝ) (s:ℝ)| + 2*remR s)*pWeight cSeq t s :=
     mul_le_mul_of_nonneg_right hprod_bd hp_nn
   _=f1 s+6*eTerm s*pWeight cSeq t s +
      (AstarFun s/(y:ℝ)) * |Bfun (m:ℝ) (y:ℝ) (s:ℝ)| * pWeight cSeq t s +
      2*remR s*pWeight cSeq t s:=by dsimp only [f1];ring
 have hsum_main:=Finset.sum_le_sum hw_pt
 simp only [Finset.sum_add_distrib] at hsum_main
 have hP1:∑ s ∈ S_cut m y,f1 s<=1+(D0+33*(D1+D2)+CA)*d/X^2:=by
  let fS:ℕ->ℝ:=fun s => if s ∈ S_cut m y then f1 s else 0
  let fC:ℕ->ℝ:=fun s => if s ∈ S_cut m y then 0 else f1 s
  have hfS_sum:Summable fS:=summable_of_ne_finset_zero (s:=S_cut m y) fun s hs => if_neg hs
  have hfS_eq:∑' s:ℕ,fS s=∑ s ∈ S_cut m y,f1 s:=by
   rw [tsum_eq_sum (s:=S_cut m y) (fun s hs => if_neg hs)]
   exact Finset.sum_congr rfl fun s hs => if_pos hs
  have hfC_eq:fC=fun s => f1 s - fS s:=by ext s;dsimp only [fC,fS];split_ifs <;> ring
  have hfC_sum:Summable fC:=by rw [hfC_eq];exact hf1_sum_eq.1.sub hfS_sum
  have htot:∑ s ∈ S_cut m y,f1 s=1 - ∑' s:ℕ,fC s:=by
   have h1:∑' s:ℕ,f1 s=(∑' s:ℕ,fS s)+∑' s:ℕ,fC s:=by
    rw [← hfS_sum.tsum_add hfC_sum]
    congr 1;ext s;dsimp only [fS,fC];split_ifs <;> ring
   linarith [hf1_sum_eq.2,hfS_eq]
  obtain ⟨hD0_s,hD0_b⟩:=hD0 m y hm hy hX20
  obtain ⟨hD1_s,hD1_b⟩:=hD1 m y hm hy hX20
  obtain ⟨hD2_s,hD2_b⟩:=hD2 m y hm hy hX20
  let dom:ℕ->ℝ:=fun s =>
   (if s ∈ S_cut m y then 0 else ((s:ℝ)*d^2)^0*pWeight cSeq t s) +
   (33/X)*((if s ∈ S_cut m y then 0 else ((s:ℝ)*d^2)^1*pWeight cSeq t s) +
         (if s ∈ S_cut m y then 0 else ((s:ℝ)*d^2)^2*pWeight cSeq t s)) +
   (if s ∈ S_cut m y then 0 else AstarFun s/(y:ℝ)*pWeight cSeq t s)
  have hdom_sum:Summable dom:=(hD0_s.add ((hD1_s.add hD2_s).mul_left _)).add hAstar_compl.1
  have hneg_le:∀ s:ℕ,-fC s<=dom s:=fun s => by
   dsimp only [fC,dom]
   by_cases hsS:s ∈ S_cut m y
   ·
    simp [hsS]
   ·
    rw [if_neg hsS,if_neg hsS,if_neg hsS,if_neg hsS,if_neg hsS]
    by_cases hs0:s=0
    ·
     subst hs0;simp [f1,pWeight]
    ·
     have hp_nn:=S4.pWeight_nonneg cSeq_nn ht0 ht1 s
     have hB:=S3.Bfun_bound hm_pos hy_pos (by exact_mod_cast (by omega:1<=s):(1:ℝ)<=(s:ℝ))
     have hAs_nn:0<=AstarFun s/(y:ℝ):=by
      dsimp only [AstarFun];split_ifs
      ·
       simp
      ·
       have h1:(1:ℝ)<=(s:ℝ):=by exact_mod_cast (by omega:1<=s)
       have h2:0<=u1Seq (s - 2):=S1.U_ps_nonneg 1 (s - 2)
       have h3:0 < cSeq (s - 1):=cSeq_pos (s - 1)
       positivity
     have h1 : -(1+Bfun (m:ℝ) (y:ℝ) (s:ℝ)+AstarFun s/(y:ℝ)) ≤
       1+33*((s:ℝ)*d^2+((s:ℝ)*d^2)^2)/X+AstarFun s/(y:ℝ):=by
      have hBl:=(abs_le.mp hB).1
      change -(33*((s:ℝ)*d^2+((s:ℝ)*d^2)^2)/X)<=Bfun (m:ℝ) (y:ℝ) (s:ℝ) at hBl
      linarith only [hBl,hAs_nn]
     dsimp only [f1]
     calc
      -((1+Bfun (m:ℝ) (y:ℝ) (s:ℝ)+AstarFun s/(y:ℝ))*pWeight cSeq t s)
       = -(1+Bfun (m:ℝ) (y:ℝ) (s:ℝ)+AstarFun s/(y:ℝ))*pWeight cSeq t s:=by ring
      _<=(1+33*((s:ℝ)*d^2+((s:ℝ)*d^2)^2)/X+AstarFun s/(y:ℝ))*pWeight cSeq t s :=
        mul_le_mul_of_nonneg_right h1 hp_nn
      _=((s:ℝ)*d^2)^0*pWeight cSeq t s +
        (33/X)*(((s:ℝ)*d^2)^1*pWeight cSeq t s+((s:ℝ)*d^2)^2*pWeight cSeq t s) +
        AstarFun s/(y:ℝ)*pWeight cSeq t s:=by ring
  have hts:=(hfC_sum.neg).tsum_le_tsum hneg_le hdom_sum
  rw [tsum_neg] at hts
  have hdom_val:∑' s:ℕ,dom s<=(D0+33*(D1+D2)+CA)*d/X^2:=by
   dsimp only [dom]
   rw [(hD0_s.add ((hD1_s.add hD2_s).mul_left _)).tsum_add hAstar_compl.1,
    hD0_s.tsum_add ((hD1_s.add hD2_s).mul_left _),tsum_mul_left,hD1_s.tsum_add hD2_s]
   have hX1:1/X<=1:=(div_le_one hX_pos).mpr (by linarith)
   have h33:(33/X)*(D1*d/X^2+D2*d/X^2)<=33*(D1+D2)*d/X^2:=by
    calc
     (33/X)*(D1*d/X^2+D2*d/X^2)
      = (1/X)*(33*(D1+D2)*d/X^2):=by ring
     _<=1*(33*(D1+D2)*d/X^2):=mul_le_mul_of_nonneg_right hX1 (by positivity)
     _=33*(D1+D2)*d/X^2:=one_mul _
   have hmid:=mul_le_mul_of_nonneg_left (add_le_add hD1_b hD2_b) (by positivity:0<=33/X)
   have hA:=hAstar_compl.2
   linarith [show (D0+33*(D1+D2)+CA)*d/X^2 =
    D0*d/X^2+33*(D1+D2)*d/X^2+CA*d/X^2 by ring]
  linarith
 have hP2:∑ s ∈ S_cut m y,6*eTerm s*pWeight cSeq t s<=66000*(C2+C3+C4)*d/X^2:=by
  obtain ⟨hs2,hb2⟩:=hC2 t ht;rw [hd_eq] at hs2 hb2
  obtain ⟨hs3,hb3⟩:=hC3 t ht;rw [hd_eq] at hs3 hb3
  obtain ⟨hs4,hb4⟩:=hC4 t ht;rw [hd_eq] at hs4 hb4
  let f2:ℕ->ℝ:=fun s => (66000/X^2) *
   (((s:ℝ)*d^2)^2*pWeight cSeq t s+((s:ℝ)*d^2)^3*pWeight cSeq t s +
    ((s:ℝ)*d^2)^4*pWeight cSeq t s)
  have hf2_sum:Summable f2:=((hs2.add hs3).add hs4).mul_left _
  have h1:∑ s ∈ S_cut m y,6*eTerm s*pWeight cSeq t s=∑ s ∈ S_cut m y,f2 s:=by
   apply Finset.sum_congr rfl;intro s _;dsimp only [eTerm,f2];ring
  rw [h1]
  have hle_ts:=hf2_sum.sum_le_tsum (S_cut m y) (fun s _ => by
   dsimp only [f2];have hp_nn:=S4.pWeight_nonneg cSeq_nn ht0 ht1 s;positivity)
  refine hle_ts.trans ?_
  dsimp only [f2]
  rw [tsum_mul_left,(hs2.add hs3).tsum_add hs4,hs2.tsum_add hs3]
  calc
   (66000/X^2)*((∑' s:ℕ,_)+(∑' s:ℕ,_)+(∑' s:ℕ,_))
    ≤ (66000/X^2)*(C2*d+C3*d+C4*d) :=
     mul_le_mul_of_nonneg_left (add_le_add (add_le_add hb2 hb3) hb4) (by positivity)
   _=66000*(C2+C3+C4)*d/X^2:=by ring
 have hP3:∑ s ∈ S_cut m y,(AstarFun s/(y:ℝ)) * |Bfun (m:ℝ) (y:ℝ) (s:ℝ)| * pWeight cSeq t s ≤
   (495/2:ℝ)*(E12+2*E13+E14)*d/X^2:=by
  obtain ⟨hsum12,hbd12⟩:=hE12 m y hm hy1
  obtain ⟨hsum13,hbd13⟩:=hE13 m y hm hy1
  obtain ⟨hsum14,hbd14⟩:=hE14 m y hm hy1
  let f3:ℕ->ℝ:=fun s => ((495/2:ℝ)/X^2) *
   ((if s<=1 then 0 else (s:ℝ)^2*d^(2*2)/t^1*pWeight cSeq t s) +
    2*(if s<=1 then 0 else (s:ℝ)^3*d^(2*3)/t^1*pWeight cSeq t s) +
    (if s<=1 then 0 else (s:ℝ)^4*d^(2*4)/t^1*pWeight cSeq t s))
  have hf3_sum:Summable f3:=((hsum12.add (hsum13.mul_left 2)).add hsum14).mul_left _
  have hpt:∀ s ∈ S_cut m y,
    (AstarFun s/(y:ℝ)) * |Bfun (m:ℝ) (y:ℝ) (s:ℝ)| * pWeight cSeq t s<=f3 s:=by
   intro s hs
   by_cases hs1:s<=1
   ·
    dsimp only [AstarFun,f3];simp [hs1]
   ·
    have hs2:2<=s:=by omega
    have hp_nn:=S4.pWeight_nonneg cSeq_nn ht0 ht1 s
    have hAs_bd:AstarFun s<=5*(s:ℝ)^(3/2:ℝ):=by
     dsimp only [AstarFun];rw [if_neg hs1];exact Astar_le hs2
    have hB:=(local_Beps_S hm hy hX20 hs).1
    have hty:t/(y:ℝ)<=(3/2:ℝ)*d^3/X:=t_div_y_le hm_pos hy_pos
    set u:=(s:ℝ)*d^2
    have hu_nn:0<=u:=by positivity
    have hu32_eq:d^3*(s:ℝ)^(3/2:ℝ)=u^(3/2:ℝ):=by
     dsimp only [u];rw [Real.mul_rpow (Nat.cast_nonneg s) (sq_nonneg d),
      ← Real.rpow_natCast d 2,← Real.rpow_mul hd0.le];norm_num;ring
    have hu_split:u^(3/2:ℝ)*(u+u^2)<=u^2+2*u^3+u^4:=by
     have hle1:u^(3/2:ℝ)<=u+u^2:=by
      rcases le_total u 1 with hu1 | h1u
      ·
       have:=Real.rpow_le_rpow_of_exponent_ge' hu_nn hu1 (by norm_num) (by norm_num:(1:ℝ)<=3/2)
       rw [Real.rpow_one] at this;linarith only [this,sq_nonneg u]
      ·
       have:=Real.rpow_le_rpow_of_exponent_le h1u (by norm_num:(3/2:ℝ)<=2)
       rw [show u^(2:ℝ)=u^2 by norm_cast] at this;linarith only [this,hu_nn]
     calc
      u^(3/2:ℝ)*(u+u^2)<=(u+u^2)*(u+u^2):=mul_le_mul_of_nonneg_right hle1 (by positivity)
      _=u^2+2*u^3+u^4:=by ring
    dsimp only [f3];rw [if_neg hs1,if_neg hs1,if_neg hs1,pow_one]
    have hu2:u^2=(s:ℝ)^2*d^(2*2):=by dsimp only [u];rw [mul_pow,← pow_mul]
    have hu3:u^3=(s:ℝ)^3*d^(2*3):=by dsimp only [u];rw [mul_pow,← pow_mul]
    have hu4:u^4=(s:ℝ)^4*d^(2*4):=by dsimp only [u];rw [mul_pow,← pow_mul]
    have h1:(AstarFun s/(y:ℝ)) * |Bfun (m:ℝ) (y:ℝ) (s:ℝ)| ≤
      (495/2:ℝ)*(u^2+2*u^3+u^4)/(X^2*t):=by
     calc
      (AstarFun s/(y:ℝ)) * |Bfun (m:ℝ) (y:ℝ) (s:ℝ)|
       ≤ (5*(s:ℝ)^(3/2:ℝ)/(y:ℝ))*(33*(u+u^2)/X) :=
        mul_le_mul (div_le_div_of_nonneg_right hAs_bd hy_pos.le) hB (abs_nonneg _) (by positivity)
      _=165*(t/(y:ℝ))*((s:ℝ)^(3/2:ℝ)*(u+u^2)/(X*t)):=by
        field_simp [hy_pos.ne',ht0.ne',hX_pos.ne'];ring
      _<=165*((3/2:ℝ)*d^3/X)*((s:ℝ)^(3/2:ℝ)*(u+u^2)/(X*t)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hty (by norm_num)) (by positivity)
      _=(495/2:ℝ)*((d^3*(s:ℝ)^(3/2:ℝ))*(u+u^2))/(X^2*t):=by ring
      _=(495/2:ℝ)*(u^(3/2:ℝ)*(u+u^2))/(X^2*t):=by rw [hu32_eq]
      _<=(495/2:ℝ)*(u^2+2*u^3+u^4)/(X^2*t) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu_split (by norm_num)) (by positivity)
    calc
     (AstarFun s/(y:ℝ)) * |Bfun (m:ℝ) (y:ℝ) (s:ℝ)| * pWeight cSeq t s
      ≤ ((495/2:ℝ)*(u^2+2*u^3+u^4)/(X^2*t))*pWeight cSeq t s :=
       mul_le_mul_of_nonneg_right h1 hp_nn
     _=((495/2:ℝ)/X^2) *
       ((s:ℝ)^2*d^(2*2)/t*pWeight cSeq t s +
        2*((s:ℝ)^3*d^(2*3)/t*pWeight cSeq t s) +
        (s:ℝ)^4*d^(2*4)/t*pWeight cSeq t s):=by rw [hu2,hu3,hu4];ring
  refine (Finset.sum_le_sum hpt).trans ?_
  refine (hf3_sum.sum_le_tsum (S_cut m y) fun s _ => ?_).trans ?_
  ·
   dsimp only [f3]
   have hp_nn:=S4.pWeight_nonneg cSeq_nn ht0 ht1 s
   have hterm_nn:∀ k:ℕ,0<=(if s<=1 then 0 else (s:ℝ)^k*d^(2*k)/t^1*pWeight cSeq t s):=fun k => by
    split_ifs
    ·
     exact le_rfl
    ·
     exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg s) k) (pow_nonneg hd0.le _)) (pow_nonneg ht0.le 1)) hp_nn
   exact mul_nonneg (by positivity) (add_nonneg (add_nonneg (hterm_nn 2) (mul_nonneg (by norm_num) (hterm_nn 3))) (hterm_nn 4))
  ·
   dsimp only [f3]
   rw [tsum_mul_left,(hsum12.add (hsum13.mul_left 2)).tsum_add hsum14,
    hsum12.tsum_add (hsum13.mul_left 2),tsum_mul_left]
   calc
    ((495/2:ℝ)/X^2)*((∑' s:ℕ,_)+2*(∑' s:ℕ,_)+(∑' s:ℕ,_))
     ≤ ((495/2:ℝ)/X^2)*(E12*d+2*(E13*d)+E14*d) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hbd12 (mul_le_mul_of_nonneg_left hbd13 (by norm_num))) hbd14) (by positivity)
    _=(495/2:ℝ)*(E12+2*E13+E14)*d/X^2:=by ring
 have hP4:∑ s ∈ S_cut m y,2*remR s*pWeight cSeq t s<=(9/2:ℝ)*Cloc*E23*d/X^2:=by
  obtain ⟨hsum23,hbd23⟩:=hE23 m y hm hy1
  let f4:ℕ->ℝ:=fun s => ((9/2:ℝ)*Cloc/X^2) *
   (if s<=2 then 0 else (s:ℝ)^3*d^(2*3)/t^2*pWeight cSeq t s)
  have hf4_sum:Summable f4:=hsum23.mul_left _
  have hty:t/(y:ℝ)<=(3/2:ℝ)*d^3/X:=t_div_y_le hm_pos hy_pos
  have hty2:(t/(y:ℝ))^2<=(9/4:ℝ)*d^6/X^2:=by
   have h1:=pow_le_pow_left₀ (div_nonneg ht0.le hy_pos.le) hty 2
   refine h1.trans (le_of_eq ?_);ring
  have hpt:∀ s ∈ S_cut m y,2*remR s*pWeight cSeq t s<=f4 s:=fun s _ => by
   dsimp only [remR,f4]
   split_ifs with hs2
   ·
    simp
   ·
    have hp_nn:=S4.pWeight_nonneg cSeq_nn ht0 ht1 s
    have h1:2*(Cloc*(s:ℝ)^3/(y:ℝ)^2) ≤
      (9/2:ℝ)*Cloc/X^2*((s:ℝ)^3*d^(2*3)/t^2):=by
     calc
      2*(Cloc*(s:ℝ)^3/(y:ℝ)^2)
       = 2*Cloc*(t/(y:ℝ))^2*((s:ℝ)^3/t^2):=by
        field_simp [hy_pos.ne',ht0.ne']
      _<=2*Cloc*((9/4:ℝ)*d^6/X^2)*((s:ℝ)^3/t^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hty2 (by positivity)) (by positivity)
      _=(9/2:ℝ)*Cloc/X^2*((s:ℝ)^3*d^(2*3)/t^2):=by ring
    calc
     2*(Cloc*(s:ℝ)^3/(y:ℝ)^2)*pWeight cSeq t s
      ≤ ((9/2:ℝ)*Cloc/X^2*((s:ℝ)^3*d^(2*3)/t^2))*pWeight cSeq t s :=
       mul_le_mul_of_nonneg_right h1 hp_nn
     _=((9/2:ℝ)*Cloc/X^2)*((s:ℝ)^3*d^(2*3)/t^2*pWeight cSeq t s):=by ring
  refine (Finset.sum_le_sum hpt).trans ?_
  refine (hf4_sum.sum_le_tsum (S_cut m y) fun s _ => ?_).trans ?_
  ·
   dsimp only [f4];split_ifs
   ·
    simp
   ·
    have hp_nn:=S4.pWeight_nonneg cSeq_nn ht0 ht1 s;positivity
  ·
   dsimp only [f4];rw [tsum_mul_left]
   calc
    ((9/2:ℝ)*Cloc/X^2)*(∑' s:ℕ,_)
     ≤ ((9/2:ℝ)*Cloc/X^2)*(E23*d):=mul_le_mul_of_nonneg_left hbd23 (by positivity)
    _=(9/2:ℝ)*Cloc*E23*d/X^2:=by ring
 dsimp only [C1]
 linarith [show ((D0+33*(D1+D2)+CA)+66000*(C2+C3+C4) +
   (495/2:ℝ)*(E12+2*E13+E14)+(9/2:ℝ)*Cloc*E23)*d/X^2 =
  (D0+33*(D1+D2)+CA)*d/X^2+66000*(C2+C3+C4)*d/X^2 +
   (495/2:ℝ)*(E12+2*E13+E14)*d/X^2+(9/2:ℝ)*Cloc*E23*d/X^2 by ring]
private lemma local_sum_and_drift :
  ∃ C1 X0:ℝ,0 < C1∧(10^20:ℝ)<=X0 ∧
   ∀ m y:ℕ,2<=m->100<=y->X0<=Xfun (m:ℝ) (y:ℝ) →
    let d:=deltaOfQ ((m:ℝ)/(y:ℝ))
    let X:=Xfun (m:ℝ) (y:ℝ)
    (∑ s ∈ S_cut m y,2*(y:ℝ)*b (s - 1) (y+1)*Wfun ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ)/Wfun (m:ℝ) (y:ℝ)) ≤
     1+C1*d/X^2 ∧
    (1/4:ℝ)*d ≤
     ∑ s ∈ S_cut m y,(2*(y:ℝ)*b (s - 1) (y+1)*Wfun ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ)/Wfun (m:ℝ) (y:ℝ)) *
      ((s:ℝ)*d^2):=by
 obtain ⟨C1,hC1_pos,hsum⟩:=local_sum_le
 obtain ⟨X0,hX0_20,hdrift⟩:=local_drift_ge
 exact ⟨C1,X0,hC1_pos,hX0_20,fun m y hm hy hX0 =>
  ⟨hsum m y hm hy (hX0_20.trans hX0),hdrift m y hm hy hX0⟩⟩
set_option maxHeartbeats 1200000 in
private lemma tail_sum_bound :
  ∃ C_tail:ℝ,0 < C_tail ∧
   ∀ m y:ℕ,2<=m->100<=y->(10^20:ℝ)<=Xfun (m:ℝ) (y:ℝ) →
    (∀ r:ℕ,1<=r->r < m →
     b r (y+1)<=(10^24:ℝ)*((1+Xfun (r:ℝ) ((y+1:ℕ):ℝ))/(r:ℝ)^(3/2:ℝ)) *
      Real.exp (phi (r:ℝ) ((y+1:ℕ):ℝ))) →
    (∀ s ∈ Icc 1 (m/2),b (m - s) (y+1)<=2*Wfun ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ)) →
    (Odd m->b (m/2) (y+1)<=2*Wfun ((m/2:ℕ):ℝ) ((y+1:ℕ):ℝ)) →
    ((∑ s ∈ (Icc 1 (m/2)) \ S_cut m y,2*(y:ℝ)*b (s - 1) (y+1)*b (m - s) (y+1)) +
     (if Odd m then (y:ℝ)*(b (m/2) (y+1))^2 else 0))/Wfun (m:ℝ) (y:ℝ) ≤
     C_tail*deltaOfQ ((m:ℝ)/(y:ℝ))/(Xfun (m:ℝ) (y:ℝ))^2:=by
 let C_T1:ℝ:=72*(10^24:ℝ)*2*6144*((20:ℕ).factorial:ℝ)*(6144:ℝ)^20
 let C_T2:ℝ:=72*(10^24:ℝ)*2*(108:ℝ)^4*4
 let C_mid:ℝ:=72*(10^24:ℝ)*2*((2:ℕ).factorial:ℝ)*(6144:ℝ)^2
 refine ⟨C_T1+C_T2+C_mid,by positivity,?_⟩
 intro m y hm hy hX20 hEnv hIH_big hIH_mid
 set d:=deltaOfQ ((m:ℝ)/(y:ℝ))
 set X:=Xfun (m:ℝ) (y:ℝ)
 have hX_pos:0 < X:=by linarith
 have hm_pos:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
 have hy_pos:(0:ℝ) < (y:ℝ):=Nat.cast_pos.mpr (by omega)
 have hy1:1<=y:=by omega
 have hq_pos:0 < (m:ℝ)/(y:ℝ):=div_pos hm_pos hy_pos
 have hd0:0 < d:=S3.deltaOfQ_pos hq_pos
 have hd1:d < 1:=S3.deltaOfQ_lt_one hq_pos.le
 have hW_pos:0 < Wfun (m:ℝ) (y:ℝ):=S3.Wfun_pos hy_pos
 have hm_big:10<=m:=by
  have:X<=(m:ℝ):=Xfun_le_m hm_pos.le hy_pos.le
  have:(10:ℝ)<=(m:ℝ):=by linarith
  exact_mod_cast this
 have h1_mem_S:1 ∈ S_cut m y:=by
  unfold S_cut;rw [mem_filter,mem_Icc]
  refine ⟨⟨le_rfl,by omega⟩,?_,?_⟩
  ·
   have h1:(1:ℝ)<=X^((1:ℝ)/10):=Real.one_le_rpow (by linarith) (by norm_num)
   simp only [Nat.cast_one,one_mul];nlinarith
  ·
   simp only [Nat.cast_one,Real.one_rpow];exact_mod_cast (by omega:1<=y)
 have hterm_master:∀ s:ℕ,2<=s->3*s<=2*m->s < m →
   b (m - s) (y+1)<=2*Wfun ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ) →
   2*(y:ℝ)*b (s - 1) (y+1)*b (m - s) (y+1)/Wfun (m:ℝ) (y:ℝ) ≤
    72*(10^24:ℝ)*((1+Xfun ((s - 1:ℕ):ℝ) ((y+1:ℕ):ℝ))/((s - 1:ℕ):ℝ)^(3/2:ℝ)) *
     Real.exp (-(phi ((m - 1:ℕ):ℝ) ((y+1:ℕ):ℝ) -
      phi ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi ((s - 1:ℕ):ℝ) ((y+1:ℕ):ℝ))):=by
  intro s hs2 hs3 hsm hbig
  have hE:=hEnv (s - 1) (by omega) (by omega)
  have hWr:=S3.W_ratio_tail_bound hm hy1 (by omega) hs3
  have hstep:=S3.phi_step_le (m:=(m:ℝ)) (y:=(y:ℝ)) (by exact_mod_cast (by omega:1 < m)) hy_pos
  have hcm1:((m - 1:ℕ):ℝ)=(m:ℝ) - 1:=by rw [Nat.cast_sub (by omega:1<=m),Nat.cast_one]
  have hcy1:((y+1:ℕ):ℝ)=(y:ℝ)+1:=by push_cast;rfl
  rw [← hcm1,← hcy1] at hstep
  have hstep_exp:(y:ℝ)*Real.exp (phi ((m - 1:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi (m:ℝ) (y:ℝ))<=1/2:=by
   have h1:=Real.exp_le_exp.mpr hstep
   rw [Real.exp_neg,Real.exp_log (by positivity:0 < 2*(y:ℝ))] at h1
   have h2:=mul_le_mul_of_nonneg_left h1 hy_pos.le
   refine h2.trans (le_of_eq ?_);field_simp [hy_pos.ne']
  have hX_nn':0<=Xfun ((s - 1:ℕ):ℝ) ((y+1:ℕ):ℝ):=by rw [Xfun_eq];positivity
  have hdiv_le:2*(y:ℝ)*b (s - 1) (y+1)*b (m - s) (y+1)/Wfun (m:ℝ) (y:ℝ) ≤
    2*(y:ℝ)*((10^24:ℝ)*((1+Xfun ((s - 1:ℕ):ℝ) ((y+1:ℕ):ℝ))/((s - 1:ℕ):ℝ)^(3/2:ℝ)) *
     Real.exp (phi ((s - 1:ℕ):ℝ) ((y+1:ℕ):ℝ))) *
     (2*(36*Real.exp (phi ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi (m:ℝ) (y:ℝ)))):=by
   rw [mul_div_assoc]
   have h1:b (m - s) (y+1)/Wfun (m:ℝ) (y:ℝ) ≤
     2*(36*Real.exp (phi ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi (m:ℝ) (y:ℝ))):=by
    calc
     b (m - s) (y+1)/Wfun (m:ℝ) (y:ℝ)
      ≤ 2*Wfun ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ)/Wfun (m:ℝ) (y:ℝ) :=
       div_le_div_of_nonneg_right hbig hW_pos.le
     _=2*(Wfun ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ)/Wfun (m:ℝ) (y:ℝ)):=by ring
     _<=2*(36*Real.exp (phi ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi (m:ℝ) (y:ℝ))) :=
       mul_le_mul_of_nonneg_left hWr (by norm_num)
   exact mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity)) h1
    (div_nonneg (S1.b_nonneg _ _) hW_pos.le) (by positivity)
  refine hdiv_le.trans ?_
  have hexp_eq:Real.exp (phi ((s - 1:ℕ):ℝ) ((y+1:ℕ):ℝ)) *
    Real.exp (phi ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi (m:ℝ) (y:ℝ)) =
    Real.exp (phi ((m - 1:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi (m:ℝ) (y:ℝ)) *
    Real.exp (-(phi ((m - 1:ℕ):ℝ) ((y+1:ℕ):ℝ) -
     phi ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi ((s - 1:ℕ):ℝ) ((y+1:ℕ):ℝ))):=by
   rw [← Real.exp_add,← Real.exp_add];congr 1;ring
  have hrearr:2*(y:ℝ)*((10^24:ℝ)*((1+Xfun ((s - 1:ℕ):ℝ) ((y+1:ℕ):ℝ))/((s - 1:ℕ):ℝ)^(3/2:ℝ)) *
     Real.exp (phi ((s - 1:ℕ):ℝ) ((y+1:ℕ):ℝ))) *
     (2*(36*Real.exp (phi ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi (m:ℝ) (y:ℝ)))) =
    144*(10^24:ℝ)*((1+Xfun ((s - 1:ℕ):ℝ) ((y+1:ℕ):ℝ))/((s - 1:ℕ):ℝ)^(3/2:ℝ)) *
     ((y:ℝ)*Real.exp (phi ((m - 1:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi (m:ℝ) (y:ℝ))) *
     Real.exp (-(phi ((m - 1:ℕ):ℝ) ((y+1:ℕ):ℝ) -
      phi ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi ((s - 1:ℕ):ℝ) ((y+1:ℕ):ℝ))):=by
   have h1:=hexp_eq
   linear_combination 144*(10^24:ℝ)*(y:ℝ) *
    ((1+Xfun ((s - 1:ℕ):ℝ) ((y+1:ℕ):ℝ))/((s - 1:ℕ):ℝ)^(3/2:ℝ))*h1
  rw [hrearr]
  have hpref_nn:0<=144*(10^24:ℝ)*((1+Xfun ((s - 1:ℕ):ℝ) ((y+1:ℕ):ℝ))/((s - 1:ℕ):ℝ)^(3/2:ℝ)):=by
   have:0<=Xfun ((s - 1:ℕ):ℝ) ((y+1:ℕ):ℝ):=by rw [Xfun_eq];positivity
   positivity
  calc
   _<=144*(10^24:ℝ)*((1+Xfun ((s - 1:ℕ):ℝ) ((y+1:ℕ):ℝ))/((s - 1:ℕ):ℝ)^(3/2:ℝ)) *
      (1/2:ℝ)*Real.exp (-(phi ((m - 1:ℕ):ℝ) ((y+1:ℕ):ℝ) -
      phi ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi ((s - 1:ℕ):ℝ) ((y+1:ℕ):ℝ))) :=
     mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep_exp hpref_nn) (Real.exp_pos _).le
   _=72*(10^24:ℝ)*((1+Xfun ((s - 1:ℕ):ℝ) ((y+1:ℕ):ℝ))/((s - 1:ℕ):ℝ)^(3/2:ℝ)) *
      Real.exp (-(phi ((m - 1:ℕ):ℝ) ((y+1:ℕ):ℝ) -
      phi ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi ((s - 1:ℕ):ℝ) ((y+1:ℕ):ℝ))):=by ring
 have hd'_ge:d/4<=deltaOfQ (((m - 1:ℕ):ℝ)/((y+1:ℕ):ℝ)):=by
  have hq_cmp:(1/4:ℝ)*((m:ℝ)/(y:ℝ))<=((m - 1:ℕ):ℝ)/((y+1:ℕ):ℝ):=by
   have hm1:((m - 1:ℕ):ℝ)=(m:ℝ) - 1:=by rw [Nat.cast_sub (by omega:1<=m),Nat.cast_one]
   have hy1':((y+1:ℕ):ℝ)=(y:ℝ)+1:=by push_cast;rfl
   rw [hm1,hy1',mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
   have:(2:ℝ)<=(m:ℝ):=by exact_mod_cast hm
   have:(1:ℝ)<=(y:ℝ):=by exact_mod_cast hy1
   nlinarith
  calc
   d/4=(1/4:ℝ)*deltaOfQ ((m:ℝ)/(y:ℝ)):=by ring
   _<=deltaOfQ ((1/4:ℝ)*((m:ℝ)/(y:ℝ))) :=
     S3.deltaOfQ_scale_ge (by norm_num) (by norm_num) hq_pos
   _<=deltaOfQ (((m - 1:ℕ):ℝ)/((y+1:ℕ):ℝ)) :=
     S3.deltaOfQ_mono (by positivity) hq_cmp
 let T:Finset ℕ:=(Icc 1 (m/2)) \ S_cut m y
 let T1:Finset ℕ:=T.filter (fun s:ℕ => X^((1:ℝ)/10) < (s:ℝ)*d^2)
 let T2:Finset ℕ:=T.filter (fun s:ℕ => ¬ (X^((1:ℝ)/10) < (s:ℝ)*d^2))
 have hT_split:∑ s ∈ T,2*(y:ℝ)*b (s - 1) (y+1)*b (m - s) (y+1)/Wfun (m:ℝ) (y:ℝ) =
   (∑ s ∈ T1,2*(y:ℝ)*b (s - 1) (y+1)*b (m - s) (y+1)/Wfun (m:ℝ) (y:ℝ)) +
   (∑ s ∈ T2,2*(y:ℝ)*b (s - 1) (y+1)*b (m - s) (y+1)/Wfun (m:ℝ) (y:ℝ)):=by
  rw [Finset.sum_filter_add_sum_filter_not]
 have hT1_bd:∑ s ∈ T1,2*(y:ℝ)*b (s - 1) (y+1)*b (m - s) (y+1)/Wfun (m:ℝ) (y:ℝ) ≤
   C_T1*d/X^2:=by
  let α:ℝ:=d^2/3072
  have hα_pos:0 < α:=by dsimp only [α];positivity
  have hα_le:α<=1/2:=by dsimp only [α];nlinarith
  have h1_exp:α/2<=1 - Real.exp (-α):=by
   have h:=exp_le_quad (x := -α) (by rw [abs_neg,abs_of_pos hα_pos];exact hα_le)
   nlinarith
  have hgeom_sum:Summable (fun s:ℕ => (Real.exp (-α))^s) ∧
    ∑' s:ℕ,(Real.exp (-α))^s<=6144/d^2:=by
   have hr0:0<=Real.exp (-α):=(Real.exp_pos _).le
   have hr1:Real.exp (-α) < 1:=Real.exp_lt_one_iff.mpr (by linarith)
   refine ⟨summable_geometric_of_lt_one hr0 hr1,?_⟩
   rw [tsum_geometric_of_lt_one hr0 hr1]
   have h1:(1 - Real.exp (-α))⁻¹<=(α/2)⁻¹:=inv_anti₀ (by linarith) h1_exp
   refine h1.trans (le_of_eq ?_)
   dsimp only [α];field_simp [hd0.ne'];norm_num
  have hexp_X:Real.exp (-(X^((1:ℝ)/10)/6144)) ≤
    (((20:ℕ).factorial:ℝ)*(6144:ℝ)^20)/X^2:=by
   have h20:=pow_le_fact_mul_exp (x:=X^((1:ℝ)/10)/6144) (by positivity) 20
   rw [div_pow,← Real.rpow_natCast (X^((1:ℝ)/10)) 20,← Real.rpow_mul hX_pos.le,
    show ((1:ℝ)/10)*((20:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_ofNat] at h20
   rw [Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hX_pos),one_mul]
   have:=(div_le_iff₀ (by positivity:(0:ℝ) < (6144:ℝ)^20)).mp h20
   nlinarith
  have hpt1:∀ s ∈ T1,
    2*(y:ℝ)*b (s - 1) (y+1)*b (m - s) (y+1)/Wfun (m:ℝ) (y:ℝ) ≤
    (72*(10^24:ℝ)*2*d^3*((((20:ℕ).factorial:ℝ)*(6144:ℝ)^20)/X^2)) *
     (Real.exp (-α))^(s - 1):=by
   intro s hs
   have hmemT:=(Finset.mem_filter.mp hs).1
   have hu:=(Finset.mem_filter.mp hs).2
   have hmemI:=(Finset.mem_sdiff.mp hmemT).1
   have hnotS:=(Finset.mem_sdiff.mp hmemT).2
   have hsI:=Finset.mem_Icc.mp hmemI
   have hs2:2<=s:=by
    by_contra hlt;push Not at hlt
    have:s=1:=by omega
    subst this;exact hnotS h1_mem_S
   have hmt:=hterm_master s hs2 (by omega) (by omega) (hIH_big s hmemI)
   set r:=s - 1
   have hr_pos:(0:ℝ) < (r:ℝ):=Nat.cast_pos.mpr (by omega)
   have hr_half:(s:ℝ)/2<=(r:ℝ):=by
    have:s<=2*r:=by omega
    have:(s:ℝ)<=2*(r:ℝ):=by exact_mod_cast this
    linarith
   have hrd2:X^((1:ℝ)/10)/2<=(r:ℝ)*d^2:=by nlinarith [sq_pos_of_pos hd0]
   have hrd2_ge1:1<=(r:ℝ)*d^2:=by
    have hX10:(10^2:ℝ)<=X^((1:ℝ)/10):=by
     have:=Real.rpow_le_rpow (by norm_num:(0:ℝ)<=10^20) hX20 (by norm_num:(0:ℝ)<=1/10)
     have hnum:(10^20:ℝ)^((1:ℝ)/10)=10^2:=by
      rw [show (10^20:ℝ)=(10:ℝ)^(20:ℕ) by norm_num,← Real.rpow_natCast,
       ← Real.rpow_mul (by norm_num)];norm_num
     linarith
    linarith
   have hpref:(1+Xfun (r:ℝ) ((y+1:ℕ):ℝ))/(r:ℝ)^(3/2:ℝ)<=2*d^3:=by
    have hr_inv:1/(r:ℝ)^(3/2:ℝ)<=d^3:=by
     rw [div_le_iff₀ (Real.rpow_pos_of_pos hr_pos _)]
     have h1:=Real.rpow_le_rpow (by norm_num) hrd2_ge1 (by norm_num:(0:ℝ)<=3/2)
     rw [Real.one_rpow,Real.mul_rpow hr_pos.le (sq_nonneg d),← Real.rpow_natCast d 2,
      ← Real.rpow_mul hd0.le] at h1
     norm_num at h1;linarith
    have hdr_le:deltaOfQ ((r:ℝ)/((y+1:ℕ):ℝ))<=d:=by
     apply S3.deltaOfQ_mono (by positivity)
     exact div_le_div₀ hm_pos.le (by exact_mod_cast (by omega:r<=m)) hy_pos (by exact_mod_cast (by omega:y<=y+1))
    have hXr_le:Xfun (r:ℝ) ((y+1:ℕ):ℝ)/(r:ℝ)^(3/2:ℝ)<=d^3:=by
     rw [Xfun_eq]
     have hsqrt:(r:ℝ)^(3/2:ℝ)=(r:ℝ)*(r:ℝ)^(1/2:ℝ):=by
      rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hr_pos,Real.rpow_one]
     have hd_sqrt:1/(r:ℝ)^(1/2:ℝ)<=d:=by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hr_pos _)]
      have h1:=Real.rpow_le_rpow (by norm_num) hrd2_ge1 (by norm_num:(0:ℝ)<=1/2)
      rw [Real.one_rpow,Real.mul_rpow hr_pos.le (sq_nonneg d),← Real.rpow_natCast d 2,
       ← Real.rpow_mul hd0.le] at h1
      norm_num at h1;linarith
     rw [hsqrt,show (r:ℝ)*deltaOfQ ((r:ℝ)/((y+1:ℕ):ℝ))^2/((r:ℝ)*(r:ℝ)^(1/2:ℝ)) =
      deltaOfQ ((r:ℝ)/((y+1:ℕ):ℝ))^2*(1/(r:ℝ)^(1/2:ℝ)) by
      field_simp [hr_pos.ne',(Real.rpow_pos_of_pos hr_pos _).ne']]
     have hdr0:0<=deltaOfQ ((r:ℝ)/((y+1:ℕ):ℝ)) :=
      (S3.deltaOfQ_pos (by positivity)).le
     calc
      deltaOfQ ((r:ℝ)/((y+1:ℕ):ℝ))^2*(1/(r:ℝ)^(1/2:ℝ))
       ≤ d^2*d:=mul_le_mul (pow_le_pow_left₀ hdr0 hdr_le 2) hd_sqrt (by positivity) (sq_nonneg d)
      _=d^3:=by ring
    rw [add_div];linarith
   have hsub:=S3.phi_subadd (N:=((m - 1:ℕ):ℝ)) (r:=(r:ℝ)) (y:=((y+1:ℕ):ℝ))
    hr_pos (by exact_mod_cast (by omega:2*r<=m - 1)) (by positivity)
   have hNmr:((m - 1:ℕ):ℝ) - (r:ℝ)=((m - s:ℕ):ℝ) :=
    (Nat.cast_sub (by omega:r<=m - 1)).symm.trans (by congr 1;omega)
   rw [hNmr] at hsub
   have hphi_lb:(r:ℝ)*d^2/1536 ≤
     phi ((m - 1:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ) -
      phi (r:ℝ) ((y+1:ℕ):ℝ):=by
    have hd'2:d^2/16<=deltaOfQ (((m - 1:ℕ):ℝ)/((y+1:ℕ):ℝ))^2:=by
     have:=pow_le_pow_left₀ (by positivity) hd'_ge 2;linarith
    have:(r:ℝ)*d^2/1536=(r:ℝ)*(d^2/16)/96:=by ring
    have h1:(r:ℝ)*(d^2/16)/96<=(r:ℝ)*deltaOfQ (((m - 1:ℕ):ℝ)/((y+1:ℕ):ℝ))^2/96 :=
     div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd'2 hr_pos.le) (by norm_num)
    linarith
   have hexp_split:Real.exp (-(phi ((m - 1:ℕ):ℝ) ((y+1:ℕ):ℝ) -
      phi ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi (r:ℝ) ((y+1:ℕ):ℝ))) ≤
     ((((20:ℕ).factorial:ℝ)*(6144:ℝ)^20)/X^2)*(Real.exp (-α))^r:=by
    have h1:Real.exp (-(phi ((m - 1:ℕ):ℝ) ((y+1:ℕ):ℝ) -
       phi ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi (r:ℝ) ((y+1:ℕ):ℝ))) ≤
      Real.exp (-((r:ℝ)*d^2/1536)):=Real.exp_le_exp.mpr (by linarith)
    have h2 : -((r:ℝ)*d^2/1536) ≤ -(X^((1:ℝ)/10)/6144)+(r:ℝ)*(-α):=by
     dsimp only [α];linarith
    refine h1.trans ((Real.exp_le_exp.mpr h2).trans ?_)
    rw [Real.exp_add,Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_right hexp_X (pow_nonneg (Real.exp_pos _).le r)
   refine hmt.trans ?_
   calc
    72*(10^24:ℝ)*((1+Xfun (r:ℝ) ((y+1:ℕ):ℝ))/(r:ℝ)^(3/2:ℝ)) *
      Real.exp (-(phi ((m - 1:ℕ):ℝ) ((y+1:ℕ):ℝ) -
       phi ((m - s:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi (r:ℝ) ((y+1:ℕ):ℝ)))
     ≤ 72*(10^24:ℝ)*(2*d^3) *
      (((((20:ℕ).factorial:ℝ)*(6144:ℝ)^20)/X^2)*(Real.exp (-α))^r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpref (by positivity)) hexp_split (Real.exp_pos _).le (by positivity)
    _=(72*(10^24:ℝ)*2*d^3*((((20:ℕ).factorial:ℝ)*(6144:ℝ)^20)/X^2)) *
      (Real.exp (-α))^r:=by ring
  refine (Finset.sum_le_sum hpt1).trans ?_
  rw [← Finset.mul_sum]
  have hsum_img:∑ s ∈ T1,(Real.exp (-α))^(s - 1)<=∑' k:ℕ,(Real.exp (-α))^k:=by
   have hinj:Set.InjOn (fun s:ℕ => s - 1) (T1:Set ℕ):=by
    intro s1 hs1 s2 hs2 heq
    have h1:2<=s1:=by
     have hm1:=Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs1).1).1
     have hn1:=(Finset.mem_sdiff.mp (Finset.mem_filter.mp hs1).1).2
     by_contra h;push Not at h
     have hs1_eq:s1=1:=by omega
     subst hs1_eq;exact hn1 h1_mem_S
    have h2:2<=s2:=by
     have hm2:=Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs2).1).1
     have hn2:=(Finset.mem_sdiff.mp (Finset.mem_filter.mp hs2).1).2
     by_contra h;push Not at h
     have hs2_eq:s2=1:=by omega
     subst hs2_eq;exact hn2 h1_mem_S
    dsimp only at heq;omega
   rw [← Finset.sum_image hinj]
   exact hgeom_sum.1.sum_le_tsum _ (fun k _ => pow_nonneg (Real.exp_pos _).le k)
  calc
   _<=(72*(10^24:ℝ)*2*d^3*((((20:ℕ).factorial:ℝ)*(6144:ℝ)^20)/X^2))*(6144/d^2) :=
     mul_le_mul_of_nonneg_left (hsum_img.trans hgeom_sum.2) (by positivity)
   _=C_T1*d/X^2:=by dsimp only [C_T1];field_simp [hd0.ne',hX_pos.ne']
 have hT2_bd:∑ s ∈ T2,2*(y:ℝ)*b (s - 1) (y+1)*b (m - s) (y+1)/Wfun (m:ℝ) (y:ℝ) ≤
   C_T2*d/X^2:=by
  have hgeom2:Summable (fun k:ℕ => (1/2:ℝ)^k)∧∑' k:ℕ,(1/2:ℝ)^k=2:=by
   refine ⟨summable_geometric_of_lt_one (by norm_num) (by norm_num),?_⟩
   rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)];norm_num
  have hpt2:∀ s ∈ T2,
    2*(y:ℝ)*b (s - 1) (y+1)*b (m - s) (y+1)/Wfun (m:ℝ) (y:ℝ) ≤
    (72*(10^24:ℝ)*2*(108:ℝ)^4*2*d/X^2)*(1/2:ℝ)^(s - 5):=by
   intro s hs
   have hmemT:=(Finset.mem_filter.mp hs).1
   have hnotu:=(Finset.mem_filter.mp hs).2
   have hmemI:=(Finset.mem_sdiff.mp hmemT).1
   have hnotS:=(Finset.mem_sdiff.mp hmemT).2
   have hsI:=Finset.mem_Icc.mp hmemI
   rcases not_mem_S_cut_cases hm hy hX20 hsI.1 hnotS with hu | ⟨hu_le,hy_lt,hd_half,hs22,_⟩
   ·
    exact absurd hu hnotu
   ·
    have hmt:=hterm_master s (by omega) (by omega) (by omega) (hIH_big s hmemI)
    set r:=s - 1
    have hr_pos:(0:ℝ) < (r:ℝ):=Nat.cast_pos.mpr (by omega)
    have hpref2:(1+Xfun (r:ℝ) ((y+1:ℕ):ℝ))/(r:ℝ)^(3/2:ℝ)<=2:=by
     have hXr:Xfun (r:ℝ) ((y+1:ℕ):ℝ)<=(r:ℝ):=Xfun_le_m hr_pos.le (by positivity)
     have hr1:(1:ℝ)<=(r:ℝ):=by exact_mod_cast (by omega:1<=r)
     have hr32:(r:ℝ)<=(r:ℝ)^(3/2:ℝ):=by
      conv_lhs => rw [← Real.rpow_one (r:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
     rw [div_le_iff₀ (Real.rpow_pos_of_pos hr_pos _)]
     linarith
    have hN_ge:X/2<=((m - 1:ℕ):ℝ):=by
     have hm_ge:X<=(m:ℝ):=Xfun_le_m hm_pos.le hy_pos.le
     have hm1:((m - 1:ℕ):ℝ)=(m:ℝ) - 1:=by rw [Nat.cast_sub (by omega:1<=m),Nat.cast_one]
     rw [hm1];linarith
    have hs_le:(s:ℝ)<=4*X^((1:ℝ)/10):=by
     have hd2:(1/4:ℝ)<=d^2:=by nlinarith
     have:(1/4:ℝ)*(s:ℝ)<=(s:ℝ)*d^2:=by
      rw [mul_comm];exact mul_le_mul_of_nonneg_left hd2 (Nat.cast_nonneg s)
     linarith
    have hr_le:(r:ℝ)<=4*X^((1:ℝ)/10):=by
     have:(r:ℝ)<=(s:ℝ):=by exact_mod_cast (by omega:r<=s)
     linarith
    have hy1_le:((y+1:ℕ):ℝ)<=9*X^((3:ℝ)/20):=by
     have hs32:(s:ℝ)^(3/2:ℝ)<=8*X^((3:ℝ)/20):=by
      have h1:=Real.rpow_le_rpow (Nat.cast_nonneg s) hs_le (by norm_num:(0:ℝ)<=3/2)
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hX_pos.le _),← Real.rpow_mul hX_pos.le] at h1
      have h4:(4:ℝ)^(3/2:ℝ)=8:=by
       rw [show (4:ℝ)=(2:ℝ)^(2:ℕ) by norm_num,← Real.rpow_natCast (2:ℝ) 2,
        ← Real.rpow_mul (by norm_num)];norm_num
      rw [h4] at h1;norm_num at h1;exact h1
     have hX320:1<=X^((3:ℝ)/20):=Real.one_le_rpow (by linarith) (by norm_num)
     push_cast;linarith
    set N_r:ℝ:=((m - 1:ℕ):ℝ)
    set y'_r:ℝ:=((y+1:ℕ):ℝ)
    have hN_pos:0 < N_r:=Nat.cast_pos.mpr (by omega)
    have hy'_pos:0 < y'_r:=Nat.cast_pos.mpr (by omega)
    have hrat_ge:(1/108:ℝ)*X^((17:ℝ)/20) ≤
      (1 - deltaOfQ ((r:ℝ)/y'_r)^2)/(1 - deltaOfQ (N_r/(2*y'_r))^2):=by
     rcases le_total (r:ℝ) y'_r with hry | hyr
     ·
      have h1:=S3.one_sub_delta_sq_ratio_small hN_pos hr_pos hry hy'_pos
      refine le_trans ?_ h1
      rw [le_div_iff₀ (by positivity)]
      calc
       (1/108:ℝ)*X^((17:ℝ)/20)*(6*y'_r)
        ≤ (1/108:ℝ)*X^((17:ℝ)/20)*(6*(9*X^((3:ℝ)/20))) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy1_le (by norm_num)) (by positivity)
       _=(1/2:ℝ)*(X^((17:ℝ)/20)*X^((3:ℝ)/20)):=by ring
       _=X/2:=by rw [← Real.rpow_add hX_pos];norm_num;ring
       _<=N_r:=hN_ge
     ·
      have h1:=S3.one_sub_delta_sq_ratio_large hN_pos hy'_pos hyr
      refine le_trans ?_ h1
      have hX10_le:X^((1:ℝ)/10)<=X^((3:ℝ)/20) :=
       Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hr_le':(r:ℝ)<=4*X^((3:ℝ)/20):=by linarith
      rw [mul_div_assoc',le_div_iff₀ hr_pos]
      calc
       (1/108:ℝ)*X^((17:ℝ)/20)*(r:ℝ)
        ≤ (1/108:ℝ)*X^((17:ℝ)/20)*(4*X^((3:ℝ)/20)) :=
         mul_le_mul_of_nonneg_left hr_le' (by positivity)
       _=(1/27:ℝ)*(X^((17:ℝ)/20)*X^((3:ℝ)/20)):=by ring
       _=(1/27:ℝ)*X:=by rw [← Real.rpow_add hX_pos];norm_num
       _<=(5/24:ℝ)*(X/2):=by linarith
       _<=(5/24:ℝ)*N_r:=mul_le_mul_of_nonneg_left hN_ge (by norm_num)
    have hsub_r:=S3.phi_subadd_ratio (N:=N_r) (r:=(r:ℝ)) (y:=y'_r)
     hr_pos (by dsimp only [N_r];exact_mod_cast (by omega:2*r<=m - 1)) hy'_pos
    have hNmr:N_r - (r:ℝ)=((m - s:ℕ):ℝ) :=
     (Nat.cast_sub (by omega:r<=m - 1)).symm.trans (by congr 1;omega)
    rw [hNmr] at hsub_r
    have hbase_pos:0 < (1/108:ℝ)*X^((17:ℝ)/20):=by positivity
    have hlog_ge:(r:ℝ)*Real.log ((1/108:ℝ)*X^((17:ℝ)/20)) ≤
      phi N_r y'_r - phi ((m - s:ℕ):ℝ) y'_r - phi (r:ℝ) y'_r :=
     (mul_le_mul_of_nonneg_left (Real.log_le_log hbase_pos hrat_ge) hr_pos.le).trans hsub_r
    have hexp_r:Real.exp (-(phi N_r y'_r - phi ((m - s:ℕ):ℝ) y'_r - phi (r:ℝ) y'_r)) ≤
      (108*X^(-(17/20:ℝ)))^r:=by
     have h1:=Real.exp_le_exp.mpr (neg_le_neg hlog_ge)
     have hinv:((1/108:ℝ)*X^((17:ℝ)/20))⁻¹=108*X^(-(17/20:ℝ)):=by
      rw [mul_inv,inv_div,div_one,Real.rpow_neg hX_pos.le]
     refine h1.trans (le_of_eq ?_)
     rw [show -((r:ℝ)*Real.log ((1/108:ℝ)*X^((17:ℝ)/20))) =
      (r:ℝ)*Real.log (((1/108:ℝ)*X^((17:ℝ)/20))⁻¹) by rw [Real.log_inv];ring,
      Real.exp_nat_mul,Real.exp_log (inv_pos.mpr hbase_pos),hinv]
    have hq_tiny:108*X^(-(17/20:ℝ))<=1/2:=by
     have hX_pow:=Real.rpow_le_rpow_of_nonpos (by norm_num:(0:ℝ) < 10^20) hX20 (by norm_num : -(17/20:ℝ)<=0)
     have hnum:(10^20:ℝ)^(-(17/20:ℝ))=1/10^17:=by
      rw [show (10^20:ℝ)=(10:ℝ)^(20:ℝ) by norm_num,← Real.rpow_mul (by norm_num),
       show (20:ℝ) * -(17/20:ℝ) = -(17:ℝ) by norm_num,Real.rpow_neg (by norm_num),one_div];norm_num
     have h108:(108:ℝ)*(1/10^17)<=1/2:=by norm_num
     linarith
    have hpow_bd:(108*X^(-(17/20:ℝ)))^r ≤
      ((108:ℝ)^4*2*d/X^2)*(1/2:ℝ)^(s - 5):=by
     have hr_eq:r=4+(s - 5):=by omega
     rw [hr_eq,pow_add]
     have h4_le:(108*X^(-(17/20:ℝ)))^4<=(108:ℝ)^4*2*d/X^2:=by
      rw [mul_pow,← Real.rpow_natCast (X^(-(17/20:ℝ))) 4,← Real.rpow_mul hX_pos.le]
      have hdec:X^(-(17/20:ℝ)*4)<=X^(-2:ℝ) :=
       Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hX2:X^(-2:ℝ)=1/X^2:=by rw [Real.rpow_neg hX_pos.le,one_div];norm_cast
      rw [hX2] at hdec
      have hd2:1<=2*d:=by linarith
      calc
       (108:ℝ)^4*X^(-(17/20:ℝ)*4)
        ≤ (108:ℝ)^4*(1/X^2):=mul_le_mul_of_nonneg_left hdec (by positivity)
       _<=(108:ℝ)^4*(2*d/X^2) :=
         mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (sq_nonneg X)) (by positivity)
       _=(108:ℝ)^4*2*d/X^2:=by ring
     exact mul_le_mul h4_le (pow_le_pow_left₀ (by positivity) hq_tiny _) (by positivity) (by positivity)
    refine hmt.trans ?_
    calc
     72*(10^24:ℝ)*((1+Xfun (r:ℝ) y'_r)/(r:ℝ)^(3/2:ℝ)) *
       Real.exp (-(phi N_r y'_r - phi ((m - s:ℕ):ℝ) y'_r - phi (r:ℝ) y'_r))
      ≤ 72*(10^24:ℝ)*2*(((108:ℝ)^4*2*d/X^2)*(1/2:ℝ)^(s - 5)) :=
       mul_le_mul (mul_le_mul_of_nonneg_left hpref2 (by positivity)) (hexp_r.trans hpow_bd) (Real.exp_pos _).le (by positivity)
     _=(72*(10^24:ℝ)*2*(108:ℝ)^4*2*d/X^2)*(1/2:ℝ)^(s - 5):=by ring
  refine (Finset.sum_le_sum hpt2).trans ?_
  rw [← Finset.mul_sum]
  have hsum_img:∑ s ∈ T2,(1/2:ℝ)^(s - 5)<=∑' k:ℕ,(1/2:ℝ)^k:=by
   have hinj:Set.InjOn (fun s:ℕ => s - 5) (T2:Set ℕ):=by
    intro s1 hs1 s2 hs2 heq
    have h1:22<=s1:=by
     rcases not_mem_S_cut_cases hm hy hX20 (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs1).1).1).1
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs1).1).2 with hu | ⟨_,_,_,h22,_⟩
     ·
      exact absurd hu (Finset.mem_filter.mp hs1).2
     ·
      exact h22
    have h2:22<=s2:=by
     rcases not_mem_S_cut_cases hm hy hX20 (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs2).1).1).1
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs2).1).2 with hu | ⟨_,_,_,h22,_⟩
     ·
      exact absurd hu (Finset.mem_filter.mp hs2).2
     ·
      exact h22
    dsimp only at heq;omega
   rw [← Finset.sum_image hinj]
   exact hgeom2.1.sum_le_tsum _ (fun k _ => by positivity)
  calc
   _<=(72*(10^24:ℝ)*2*(108:ℝ)^4*2*d/X^2)*2 :=
     mul_le_mul_of_nonneg_left (hsum_img.trans hgeom2.2.le) (by positivity)
   _=C_T2*d/X^2:=by dsimp only [C_T2];ring
 have hmid_bd:(if Odd m then (y:ℝ)*(b (m/2) (y+1))^2 else 0)/Wfun (m:ℝ) (y:ℝ) ≤
   C_mid*d/X^2:=by
  split_ifs with ho
  ·
   obtain ⟨k,rfl⟩:=ho
   have hk_ge:4<=k:=by omega
   set s:=k+1
   have hs_eq1:s - 1=(2*k+1)/2:=by omega
   have hs_eq2:(2*k+1) - s=(2*k+1)/2:=by omega
   have hmid_le:(y:ℝ)*(b ((2*k+1)/2) (y+1))^2/Wfun ((2*k+1:ℕ):ℝ) (y:ℝ) ≤
     2*(y:ℝ)*b (s - 1) (y+1)*b ((2*k+1) - s) (y+1)/Wfun ((2*k+1:ℕ):ℝ) (y:ℝ):=by
    rw [hs_eq1,hs_eq2,sq]
    have hnn:0<=(y:ℝ)*(b ((2*k+1)/2) (y+1)*b ((2*k+1)/2) (y+1)) :=
     mul_nonneg hy_pos.le (mul_nonneg (S1.b_nonneg _ _) (S1.b_nonneg _ _))
    have hdiv:=div_le_div_of_nonneg_right (show (y:ℝ)*(b ((2*k+1)/2) (y+1)*b ((2*k+1)/2) (y+1)) ≤
     2*(y:ℝ)*b ((2*k+1)/2) (y+1)*b ((2*k+1)/2) (y+1) by linarith) hW_pos.le
    exact hdiv
   have hmt:=hterm_master s (by omega) (by omega) (by omega) (by rw [hs_eq2];exact hIH_mid ⟨k,rfl⟩)
   set r:=s - 1
   have hr_pos:(0:ℝ) < (r:ℝ):=Nat.cast_pos.mpr (by omega)
   have hr_ge:((2*k+1:ℕ):ℝ)/4<=(r:ℝ):=by
    have:2*k+1<=4*r:=by omega
    have:((2*k+1:ℕ):ℝ)<=4*(r:ℝ):=by exact_mod_cast this
    linarith
   have hrd2:X/4<=(r:ℝ)*d^2:=by
    change ((2*k+1:ℕ):ℝ)*d^2/4<=(r:ℝ)*d^2
    nlinarith [sq_pos_of_pos hd0]
   have hrd2_ge1:1<=(r:ℝ)*d^2:=by linarith
   have hpref:(1+Xfun (r:ℝ) ((y+1:ℕ):ℝ))/(r:ℝ)^(3/2:ℝ)<=2*d^3:=by
    have hr_inv:1/(r:ℝ)^(3/2:ℝ)<=d^3:=by
     rw [div_le_iff₀ (Real.rpow_pos_of_pos hr_pos _)]
     have h1:=Real.rpow_le_rpow (by norm_num) hrd2_ge1 (by norm_num:(0:ℝ)<=3/2)
     rw [Real.one_rpow,Real.mul_rpow hr_pos.le (sq_nonneg d),← Real.rpow_natCast d 2,
      ← Real.rpow_mul hd0.le] at h1
     norm_num at h1;linarith
    have hdr_le:deltaOfQ ((r:ℝ)/((y+1:ℕ):ℝ))<=d:=by
     apply S3.deltaOfQ_mono (by positivity)
     exact div_le_div₀ hm_pos.le (by exact_mod_cast (by omega:r<=2*k+1)) hy_pos (by exact_mod_cast (by omega:y<=y+1))
    have hXr_le:Xfun (r:ℝ) ((y+1:ℕ):ℝ)/(r:ℝ)^(3/2:ℝ)<=d^3:=by
     rw [Xfun_eq]
     have hsqrt:(r:ℝ)^(3/2:ℝ)=(r:ℝ)*(r:ℝ)^(1/2:ℝ):=by
      rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hr_pos,Real.rpow_one]
     have hd_sqrt:1/(r:ℝ)^(1/2:ℝ)<=d:=by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hr_pos _)]
      have h1:=Real.rpow_le_rpow (by norm_num) hrd2_ge1 (by norm_num:(0:ℝ)<=1/2)
      rw [Real.one_rpow,Real.mul_rpow hr_pos.le (sq_nonneg d),← Real.rpow_natCast d 2,
       ← Real.rpow_mul hd0.le] at h1
      norm_num at h1;linarith
     rw [hsqrt,show (r:ℝ)*deltaOfQ ((r:ℝ)/((y+1:ℕ):ℝ))^2/((r:ℝ)*(r:ℝ)^(1/2:ℝ)) =
      deltaOfQ ((r:ℝ)/((y+1:ℕ):ℝ))^2*(1/(r:ℝ)^(1/2:ℝ)) by
      field_simp [hr_pos.ne',(Real.rpow_pos_of_pos hr_pos _).ne']]
     have hdr0:=(S3.deltaOfQ_pos (by positivity:(0:ℝ) < (r:ℝ)/((y+1:ℕ):ℝ))).le
     calc
      _<=d^2*d:=mul_le_mul (pow_le_pow_left₀ hdr0 hdr_le 2) hd_sqrt (by positivity) (sq_nonneg d)
      _=d^3:=by ring
    rw [add_div];linarith
   have hsub:=S3.phi_subadd (N:=(((2*k+1) - 1:ℕ):ℝ)) (r:=(r:ℝ)) (y:=((y+1:ℕ):ℝ))
    hr_pos (by exact_mod_cast (by omega:2*r<=(2*k+1) - 1)) (by positivity)
   have hNmr:(((2*k+1) - 1:ℕ):ℝ) - (r:ℝ)=(((2*k+1) - s:ℕ):ℝ):=by
    have h1:(((2*k+1) - 1:ℕ):ℝ) - (r:ℝ)=(((2*k+1) - 1 - r:ℕ):ℝ) :=
     (Nat.cast_sub (by omega:r<=(2*k+1) - 1)).symm
    rw [h1,show (2*k+1) - 1 - r=(2*k+1) - s by omega]
   rw [hNmr] at hsub
   have hphi_lb:X/6144 ≤
     phi (((2*k+1) - 1:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi (((2*k+1) - s:ℕ):ℝ) ((y+1:ℕ):ℝ) -
      phi (r:ℝ) ((y+1:ℕ):ℝ):=by
    have hd'2:d^2/16<=deltaOfQ ((((2*k+1) - 1:ℕ):ℝ)/((y+1:ℕ):ℝ))^2:=by
     have:=pow_le_pow_left₀ (by positivity) hd'_ge 2;linarith
    have h1:(r:ℝ)*(d^2/16)/96<=(r:ℝ)*deltaOfQ ((((2*k+1) - 1:ℕ):ℝ)/((y+1:ℕ):ℝ))^2/96 :=
     div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd'2 hr_pos.le) (by norm_num)
    linarith
   have hexp_mid:Real.exp (-(phi (((2*k+1) - 1:ℕ):ℝ) ((y+1:ℕ):ℝ) -
      phi (((2*k+1) - s:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi (r:ℝ) ((y+1:ℕ):ℝ))) ≤
     (((2:ℕ).factorial:ℝ)*(6144:ℝ)^2)/X^2:=by
    have h1:=Real.exp_le_exp.mpr (neg_le_neg hphi_lb)
    have h2:=pow_le_fact_mul_exp (x:=X/6144) (by positivity) 2
    rw [div_pow] at h2
    have h3:Real.exp (-(X/6144))<=(((2:ℕ).factorial:ℝ)*(6144:ℝ)^2)/X^2:=by
     rw [Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hX_pos),one_mul]
     have:=(div_le_iff₀ (by positivity:(0:ℝ) < (6144:ℝ)^2)).mp h2
     linarith
    exact h1.trans h3
   have hd3_le:d^3<=d:=by nlinarith [sq_nonneg d]
   refine (hmid_le.trans hmt).trans ?_
   calc
    72*(10^24:ℝ)*((1+Xfun (r:ℝ) ((y+1:ℕ):ℝ))/(r:ℝ)^(3/2:ℝ)) *
      Real.exp (-(phi (((2*k+1) - 1:ℕ):ℝ) ((y+1:ℕ):ℝ) -
       phi (((2*k+1) - s:ℕ):ℝ) ((y+1:ℕ):ℝ) - phi (r:ℝ) ((y+1:ℕ):ℝ)))
     ≤ 72*(10^24:ℝ)*(2*d)*((((2:ℕ).factorial:ℝ)*(6144:ℝ)^2)/X^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hpref.trans (by linarith)) (by positivity)) hexp_mid (Real.exp_pos _).le (by positivity)
    _=C_mid*d/X^2:=by dsimp only [C_mid];ring
  ·
   rw [zero_div];positivity
 rw [add_div,Finset.sum_div]
 change (∑ s ∈ T,2*(y:ℝ)*b (s - 1) (y+1)*b (m - s) (y+1)/Wfun (m:ℝ) (y:ℝ)) +
  (if Odd m then (y:ℝ)*(b (m/2) (y+1))^2 else 0)/Wfun (m:ℝ) (y:ℝ)<=_
 rw [hT_split]
 linarith [hT1_bd,hT2_bd,hmid_bd,
  show (C_T1+C_T2+C_mid)*d/X^2=C_T1*d/X^2+C_T2*d/X^2+C_mid*d/X^2 by ring]
set_option maxHeartbeats 800000 in
theorem main_disproof :
  ¬ Asymptotics.IsEquivalent Filter.atTop
   (fun n:ℕ => (OMA.S_oeis_a128318.a n:ℝ))
   (fun n:ℕ => (n.factorial:ℝ)*(8/3:ℝ)^n/Real.sqrt (n:ℝ)):=by
 intro hequiv
 have hmain:Tendsto (fun n:ℕ => (OMA.S_oeis_a128318.a n:ℝ) /
   ((n.factorial:ℝ)*(8/3:ℝ)^n/Real.sqrt (n:ℝ))) atTop (nhds 1):=by
  have hne:∀ᶠ n:ℕ in atTop,((n.factorial:ℝ)*(8/3:ℝ)^n/Real.sqrt (n:ℝ))≠0:=by
   filter_upwards [eventually_ge_atTop 1] with n hn
   have:(0:ℝ) < (n:ℝ):=Nat.cast_pos.mpr hn
   positivity
  exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hequiv
 obtain ⟨C1,X0,hC1_pos,hX0_20,hloc⟩:=local_sum_and_drift
 obtain ⟨C_tail,hCtail_pos,htail_lem⟩:=tail_sum_bound
 let η:ℝ:=1/50
 let c0:ℝ:=1/32
 let K:ℝ:=max (max X0 ((32:ℝ)*10^10)) (4*(2*C1+C_tail+1)/(c0*η)+1)
 have hK_X0:X0<=K:=le_trans (le_max_left _ _) (le_max_left _ _)
 have hK_32:(32:ℝ)*10^10<=K:=le_trans (le_max_right _ _) (le_max_left _ _)
 have hK_pos:0 < K:=by linarith
 have hK_M:4*(2*C1+C_tail+1)/(c0*K)<=η:=by
  have hK_ge:4*(2*C1+C_tail+1)/(c0*η)<=K :=
   le_trans (by linarith:4*(2*C1+C_tail+1)/(c0*η)<=4*(2*C1+C_tail+1)/(c0*η)+1)
    (le_max_right _ _)
  have h1:=(div_le_iff₀ (by positivity:0 < c0*η)).mp hK_ge
  rw [div_le_iff₀ (by positivity:0 < c0*K)]
  linarith
 obtain ⟨Y,hY100,hbd,hsmall⟩:=boundary_and_small_env hK_32
 have hY1:1<=Y:=by omega
 have hX_imp_m:∀ m y:ℕ,Y<=y->c0*K<=Xfun (m:ℝ) (y:ℝ)->2<=m:=by
  intro m y _ hX
  have h1:(2:ℝ)<=Xfun (m:ℝ) (y:ℝ):=by dsimp only [c0] at hX;linarith
  by_cases hm0:m=0
  ·
   subst hm0;simp [Xfun] at h1;linarith
  ·
   have hXm:Xfun (m:ℝ) (y:ℝ)<=(m:ℝ):=Xfun_le_m (Nat.cast_nonneg m) (Nat.cast_nonneg y)
   have:(2:ℝ)<=(m:ℝ):=h1.trans hXm
   exact_mod_cast this
 have hbulk:=S5.bulk_upper_abstract
  (bR:=b) (Wfun:=Wfun) (Xfun:=Xfun) (deltaFun:=fun m y => deltaOfQ (m/y))
  (η:=η) (C1:=C1) (C_tail:=C_tail) (c0:=c0) (K:=K) (X0:=K) (Y:=Y)
  (by norm_num) (by norm_num) hC1_pos hCtail_pos (by norm_num) (by norm_num)
  hY1 hK_pos le_rfl hK_M S1.b_nonneg
  (fun m y _ hy => S3.Wfun_pos (Nat.cast_pos.mpr hy))
  (fun m y hm hy => S3.deltaOfQ_pos (div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hy)))
  hX_imp_m bR_split
  (fun m y s hm hy hs1 hs2 => by
   have hcm:((m - s:ℕ):ℝ)=(m:ℝ) - (s:ℝ):=Nat.cast_sub (by omega)
   have hcy:((y+1:ℕ):ℝ)=(y:ℝ)+1:=by push_cast;rfl
   rw [hcm,hcy]
   have h:=S3.Xfun_step_bounds (m:=(m:ℝ)) (y:=(y:ℝ)) (s:=(s:ℝ))
    (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hy) (Nat.cast_nonneg s)
    (by have h2s':(2:ℝ)*(s:ℝ)<=(m:ℝ):=(by exact_mod_cast (by omega:2*s<=m));linarith)
   exact ⟨by dsimp only [c0];linarith [h.1],h.2⟩)
  (fun m y hy hXlo hXhi => hbd m y hy (by have:=hX_imp_m m y hy hXlo;omega)
   (by dsimp only [c0] at hXlo;linarith) hXhi)
  (fun m y hm hy hXK => by
   have hX_X0:X0<=Xfun (m:ℝ) (y:ℝ):=hK_X0.trans hXK
   have hX_20:(10^20:ℝ)<=Xfun (m:ℝ) (y:ℝ):=hX0_20.trans hX_X0
   have hy100:100<=y:=le_trans hY100 hy
   obtain ⟨hloc1,hloc2⟩:=hloc m y hm hy100 hX_X0
   refine ⟨S_cut m y,Finset.filter_subset _ _,hloc1,hloc2,fun hih => ?_⟩
   apply htail_lem m y hm hy100 hX_20
   ·
    intro r hr hrm
    by_cases hXr:Xfun (r:ℝ) ((y+1:ℕ):ℝ)<=K/32
    ·
     exact hsmall r (y+1) (by omega) hr hXr
    ·
     push Not at hXr
     have hb_ih:=hih r (y+1) hrm (by omega) (by dsimp only [c0];linarith)
     have hWe:=S3.W_env_bound hr (by omega:1<=y+1)
     have h16:16/Real.sqrt Real.pi<=(10^24:ℝ):=by
      have hsp:(1:ℝ)<=Real.sqrt Real.pi:=by
       rw [Real.le_sqrt (by norm_num) Real.pi_pos.le];linarith [Real.pi_gt_three]
      rw [div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)];nlinarith
     have hXr_le:Xfun (r:ℝ) ((y+1:ℕ):ℝ)<=1+Xfun (r:ℝ) ((y+1:ℕ):ℝ):=by linarith
     have hr_pos:(0:ℝ) < (r:ℝ):=Nat.cast_pos.mpr hr
     have hXr_nn:0<=Xfun (r:ℝ) ((y+1:ℕ):ℝ):=by rw [Xfun_eq];positivity
     calc
      b r (y+1)
       ≤ 2*Wfun (r:ℝ) ((y+1:ℕ):ℝ):=hb_ih
      _<=2*((8/Real.sqrt Real.pi)*Real.exp (phi (r:ℝ) ((y+1:ℕ):ℝ)) *
        (Xfun (r:ℝ) ((y+1:ℕ):ℝ)/(r:ℝ)^(3/2:ℝ))):=mul_le_mul_of_nonneg_left hWe (by norm_num)
      _=(16/Real.sqrt Real.pi)*(Xfun (r:ℝ) ((y+1:ℕ):ℝ)/(r:ℝ)^(3/2:ℝ)) *
        Real.exp (phi (r:ℝ) ((y+1:ℕ):ℝ)):=by ring
      _<=(10^24:ℝ)*((1+Xfun (r:ℝ) ((y+1:ℕ):ℝ))/(r:ℝ)^(3/2:ℝ)) *
        Real.exp (phi (r:ℝ) ((y+1:ℕ):ℝ)):=by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul h16 (div_le_div_of_nonneg_right hXr_le (by positivity)) (by positivity) (by positivity)
   ·
    intro s hs
    have hsI:=Finset.mem_Icc.mp hs
    have hcm:((m - s:ℕ):ℝ)=(m:ℝ) - (s:ℝ):=Nat.cast_sub (by omega)
    have hcy:((y+1:ℕ):ℝ)=(y:ℝ)+1:=by push_cast;rfl
    have hstep:=S3.Xfun_step_bounds (m:=(m:ℝ)) (y:=(y:ℝ)) (s:=(s:ℝ))
     (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega:1<=y)) (Nat.cast_nonneg s)
     (by have h2s':(2:ℝ)*(s:ℝ)<=(m:ℝ):=(by exact_mod_cast (by omega:2*s<=m));linarith)
    rw [← hcm,← hcy] at hstep
    exact hih (m - s) (y+1) (by omega) (by omega) (by dsimp only [c0];linarith [hstep.1,hXK])
   ·
    intro ho
    have hm20:20<=m:=by
     have:Xfun (m:ℝ) (y:ℝ)<=(m:ℝ):=Xfun_le_m (Nat.cast_nonneg m) (Nat.cast_nonneg y)
     have:(20:ℝ)<=(m:ℝ):=by linarith
     exact_mod_cast this
    have hq_pos:0 < (m:ℝ)/(y:ℝ):=div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hq_mid:(1/3:ℝ)*((m:ℝ)/(y:ℝ))<=((m/2:ℕ):ℝ)/((y+1:ℕ):ℝ):=by
     have h1:3*(m/2)>=m:=by omega
     have h2:(m:ℝ)<=3*((m/2:ℕ):ℝ):=by exact_mod_cast h1
     have h3:((y+1:ℕ):ℝ)<=2*(y:ℝ):=by exact_mod_cast (by omega:y+1<=2*y)
     have hm9:9*m<=20*(m/2):=by omega
     have hy101:100*(y+1)<=101*y:=by omega
     have hm9':9*(m:ℝ)<=20*((m/2:ℕ):ℝ):=by exact_mod_cast hm9
     have hy101':100*((y+1:ℕ):ℝ)<=101*(y:ℝ):=by exact_mod_cast hy101
     rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
     nlinarith
    have hd_mid:(1/3:ℝ)*deltaOfQ ((m:ℝ)/(y:ℝ)) ≤
      deltaOfQ (((m/2:ℕ):ℝ)/((y+1:ℕ):ℝ)) :=
     (S3.deltaOfQ_scale_ge (by norm_num) (by norm_num) hq_pos).trans
      (S3.deltaOfQ_mono (by positivity) hq_mid)
    have hX_mid:c0*K<=Xfun ((m/2:ℕ):ℝ) ((y+1:ℕ):ℝ):=by
     rw [Xfun_eq]
     have hm9:9*(m:ℝ)<=20*((m/2:ℕ):ℝ):=by exact_mod_cast (by omega:9*m<=20*(m/2))
     have hd0:=S3.deltaOfQ_pos hq_pos
     have hd2:=pow_le_pow_left₀ (by positivity) hd_mid 2
     have hmul:=mul_le_mul (show (9/20:ℝ)*(m:ℝ)<=((m/2:ℕ):ℝ) by linarith) hd2 (by positivity) (by positivity)
     have hcoef:c0*Xfun (m:ℝ) (y:ℝ)<=((9/20:ℝ)*(m:ℝ))*((1/3:ℝ)*deltaOfQ ((m:ℝ)/(y:ℝ)))^2:=by
      dsimp only [c0];rw [Xfun_eq]
      have hpos:0<=(m:ℝ)*deltaOfQ ((m:ℝ)/(y:ℝ))^2:=by positivity
      linarith [show ((9/20:ℝ)*(m:ℝ))*((1/3:ℝ)*deltaOfQ ((m:ℝ)/(y:ℝ)))^2 =
       (1/20:ℝ)*((m:ℝ)*deltaOfQ ((m:ℝ)/(y:ℝ))^2) by ring]
     have:c0*K<=c0*Xfun (m:ℝ) (y:ℝ):=mul_le_mul_of_nonneg_left hXK (by dsimp only [c0];norm_num)
     linarith
    exact hih (m/2) (y+1) (by omega) (by omega) hX_mid)
 have hbase_Y:∀ᶠ m:ℕ in atTop,b m Y/Wfun (m:ℝ) (Y:ℝ)<=1+2*η:=by
  have hq_top:Tendsto (fun m:ℕ => (m:ℝ)/(Y:ℝ)) atTop atTop :=
   (tendsto_natCast_atTop_atTop.atTop_mul_const (inv_pos.mpr (Nat.cast_pos.mpr hY1))).congr
    (fun m => by rw [div_eq_mul_inv])
  have hd_one:Tendsto (fun m:ℕ => deltaOfQ ((m:ℝ)/(Y:ℝ))) atTop (nhds 1):=by
   simpa [S3.deltaOfQ] using tendsto_const_nhds.sub (S3.tendsto_tOfQ_atTop.comp hq_top)
  have hX_top:Tendsto (fun m:ℕ => Xfun (m:ℝ) (Y:ℝ)) atTop atTop:=by
   simp_rw [Xfun_eq]
   exact Filter.Tendsto.atTop_mul_pos (by norm_num:(0:ℝ) < 1) tendsto_natCast_atTop_atTop
    (by simpa using hd_one.pow 2)
  filter_upwards [hX_top.eventually (Filter.eventually_ge_atTop (c0*K))] with m hmX
  exact hbulk m Y le_rfl hmX
 have hupper_1:=S5.descent_upper_abstract
  (bR:=b) (Wfun:=Wfun) (η:=η) (Y:=Y)
  (by norm_num) (by norm_num) hY1 S1.b_nonneg
  (fun m y _ hy => S3.Wfun_pos (Nat.cast_pos.mpr hy))
  bR_rec S3.W_one_tendsto
  (fun y hy => S3.W_ratio_s1_tendsto (y:ℝ) (by exact_mod_cast hy))
  hbase_Y
 have hconst:(1+3*η)*(4/Real.sqrt (6*Real.pi)) < 1:=by
  dsimp only [η]
  have hsp:0 < Real.sqrt (6*Real.pi):=Real.sqrt_pos.mpr (by positivity)
  rw [mul_div_assoc',div_lt_one hsp]
  have hsq:((1+3*(1/50:ℝ))*4)^2 < 6*Real.pi:=by
   have:=Real.pi_gt_three;nlinarith
  have h1:=Real.sqrt_lt_sqrt (by positivity) hsq
  rwa [Real.sqrt_sq (by norm_num)] at h1
 exact S5.disproof_of_upper_abstract
  S1.a_eq_b S3.W_one_tendsto hupper_1
  (fun n _ => S3.Wfun_pos (by norm_num)) hconst hmain
end S6
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a128318.main) :=
 S6.main_disproof
