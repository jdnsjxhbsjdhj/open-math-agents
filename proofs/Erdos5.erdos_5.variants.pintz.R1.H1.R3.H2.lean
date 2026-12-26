import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R1_H1_R3

-- Step Erdos5.erdos_5.variants.pintz.R1.H1.R3.H2: hypothesis H2 of reduction Erdos5.erdos_5.variants.pintz.R1.H1.R3
-- Credit: @ordinarybob
-- Reuses the discrete Maynard-Tao sieve machinery (namespace MaynardH2) from merged
-- proofs/Erdos5.erdos_5.variants.goldston_pintz_yildirim.lean (preserving Apache 2.0
-- attribution to @apullin, @Kay0k1, @mucoucah, and OpenAI OAI.NumberTheory.PrimeGaps),
-- extended with an elementary intervening-prime upper bound and pigeonhole extraction
-- for Pintz rational shifts.

/-! From Bombieri-Vinogradov, construct fixed tuple size k >= 2 and c0 in (0, 1] such that
any strictly increasing rational tuple in [0, c0) is realized by shifts containing a pair
of consecutive primes. -/

noncomputable section
open Finset (mem_filter sum_congr sum_le_sum mul_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_filter sum_const prod_congr mem_sigma sum_comm sum_add_distrib mem_map prod_nonneg sum_sub_distrib sum_eq_zero sum_image mul_prod_erase prod_filter card_univ filter_subset prod_eq_zero prod_pos prod_insert sum_subset prod_const prod_mul_distrib prod_pow prod_le_prod mem_powerset prod_map sum_div abs_sum_le_sum_abs sum_range_succ card_range sum_eq_single sum_union sum_nbij' erase_eq_of_notMem sum_insert prod_one_add mem_of_mem_filter subset_univ card_le_one prod_inv_distrib)
open Finset renaming mem_univ → mem_univF, mem_range → mem_rangeF, mem_erase → mem_eraseF, mem_image → mem_imageF, card_le_card → card_le_cardF, mem_Ico → mem_IcoF, mem_insert → mem_insertF, disjoint_left → disjoint_leftF, Ico → IcoF, mem_union → mem_unionF, mem_insert_self → mem_insert_selfF, nonempty_iff_ne_empty → nonempty_iff_ne_emptyF, mem_product → mem_productF, mem_insert_of_mem → mem_insert_of_memF, mem_singleton → mem_singletonF, Icc → IccF, Ioc → IocF, range → rangeF, univ → univF, mem_Icc → memIccF, mem_Ioc → memIocF
open Real (rpow_add rpow_le_rpow_of_exponent_le rpow_nonneg rpow_one log_le_log sq_sqrt rpow_neg sqrt_nonneg one_le_rpow mul_rpow rpow_pos_of_pos rpow_natCast sqrt_eq_rpow rpow_le_rpow sqrt_le_sqrt rpow_mul_natCast log_natCast_nonneg pi_pos rpow_mul rpow_le_rpow_of_nonpos rpow_def_of_pos rpow_zero tendsto_log_atTop exp_le_exp log_rpow)
open Real renaming norm_eq_abs → norm_eq_absR, log_nonneg → log_nonnegR, log_pos → log_posR, log_pow → log_powR, log → realLog, sqrt → sqrtR
open ArithmeticFunction (vonMangoldt moebius vonMangoldt_nonneg LSeriesSummable_mul mul_apply pmul_apply LSeries_mul')
open ArithmeticFunction renaming vonMangoldt → mangoldt, zeta → arithZeta
open Complex (norm_real re_le_norm ofReal_re ofReal_im mul_im sub_re mul_re I_re I_im abs_im_le_norm ofReal_natCast add_im ofReal_one norm_cpow_eq_rpow_re_of_pos ofReal_sub add_re real_smul neg_re continuous_ofReal ofReal_ne_zero)
open DirichletCharacter (differentiable_LFunction zetaMul_nonneg LFunctionTrivChar₁ LFunctionTrivChar LFunction_modOne_eq isMultiplicative_toArithmeticFunction zetaMul LFunction_apply_one_ne_zero)
open DirichletCharacter renaming LFunction → charL
open Nat (cast_nonneg floor_le mem_divisors totient_pos cast_mul nth cast_one cast_le lt_floor_add_one floor_mono ceil modEq_zero_iff_dvd cast_ne_zero cast_prod floor_natCast cast_zero mem_divisorsAntidiagonal le_ceil ModEq prime_of_mem_primeFactors totient primeFactors_prod cast_pow le_floor mem_primeFactors pos_of_dvd_of_pos le_floor_iff)
open Nat renaming cast_pos → cast_posN, pos_of_ne_zero → pos_of_ne_zeroN, zero_le → zero_leN, le_of_dvd → le_of_dvdN, add_le_add_right → add_le_add_rightN, div_le_self → div_le_selfN, le_succ → le_succN, mul_pos → mul_posN, cast_sub → cast_subN, mod_lt → mod_ltN, div_mul_cancel → div_mul_cancelN, one_le_iff_ne_zero → one_le_iff_ne_zeroN, sub_le → sub_leN, le_div_iff_mul_le → le_div_iff_mul_leN, add_sub_cancel → add_sub_cancelN, div_add_mod → div_add_modN
open Fintype (sum_prod_type)
open Fintype renaming prod_sum → prod_sumT, sum_equiv → sum_equivT
open Function (update Injective update_of_ne)
open Metric (closedBall mem_closedBall ball closedBall_subset_closedBall)
open _root_ renaming mul_le_mul_of_nonneg_left → mulLeft_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulRight_le
open _root_ renaming div_le_div_of_nonneg_right → divRight_le
open _root_ renaming div_le_div_of_nonneg_left → divLeft_le

namespace MaynardH2
open scoped BigOperators
lemma harm_pow_two_ge (n:ℕ) :
   1+(n:ℝ)/2 ≤ ∑ j ∈ rangeF (2^n), (1:ℝ)/((j+1:ℕ):ℝ):= by
 induction n with
 | zero => simp
 | succ n ih =>
   have hpow:2^(n+1) = 2^n+2^n:= by ring
   rw [hpow, Finset.sum_range_add]
   have htail:(1:ℝ)/2 ≤ ∑ j ∈ rangeF (2^n), (1:ℝ)/((2^n+j+1:ℕ):ℝ):= by
     have hterm:∀ j ∈ rangeF (2^n),
         (1:ℝ)/(2*(2^n:ℝ)) ≤ (1:ℝ)/((2^n+j+1:ℕ):ℝ):= by
       intro j hj
       have hjlt:j < 2^n:= mem_rangeF.mp hj
       have hpos:(0:ℝ) < ((2^n+j+1:ℕ):ℝ):= by positivity
       rw [one_div_le_one_div (by positivity) hpos]
       have hle:2^n+j+1 ≤ 2*2^n:= by omega
       exact_mod_cast hle
     calc (1:ℝ)/2
         = (2^n:ℝ)*((1:ℝ)/(2*(2^n:ℝ))):= by
             have hne:(2^n:ℝ) ≠ 0:= by positivity
             field_simp
       _ = ∑ _j ∈ rangeF (2^n), (1:ℝ)/(2*(2^n:ℝ)):= by simp [sum_const, nsmul_eq_mul]
       _ ≤ ∑ j ∈ rangeF (2^n), (1:ℝ)/((2^n+j+1:ℕ):ℝ) :=
             sum_le_sum hterm
   have hcast:((n+1:ℕ):ℝ) = (n:ℝ)+1:= by push_cast; ring
   rw [hcast]
   linarith
lemma sum_inv_sq_bounds (B:ℕ) (hB:1 ≤ B) :
   1 ≤ ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2 ∧
   ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2 ≤ 2-1/(B:ℝ):= by
 induction B with
 | zero => omega
 | succ n ih =>
   cases n with
   | zero =>
     norm_num
   | succ m =>
     have hm:1 ≤ m+1:= by omega
     obtain ⟨hlo, hhi⟩:= ih hm
     rw [sum_range_succ]
     constructor
     · have hnn:(0:ℝ) ≤ (1:ℝ)/((m+1+1:ℕ):ℝ)^2:= by positivity
       linarith
     · have hstep:(1:ℝ)/((m+1+1:ℕ):ℝ)^2 ≤
           1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ):= by
         have h1:(0:ℝ) < ((m+1:ℕ):ℝ):= by positivity
         have h2:(0:ℝ) < ((m+1+1:ℕ):ℝ):= by positivity
         have hdiff:1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ) =
             1/(((m+1:ℕ):ℝ)*((m+1+1:ℕ):ℝ)):= by
           field_simp
           push_cast
           ring
         rw [hdiff, one_div_le_one_div (by positivity) (by positivity)]
         have hle:((m+1:ℕ):ℝ) ≤ ((m+1+1:ℕ):ℝ):= by exact_mod_cast le_succN (m+1)
         nlinarith
       linarith
lemma pi_sum_wt_factor {k L:ℕ} (hL:1 ≤ L) (m:Fin k)
   (w:Fin k → Fin L → ℝ) :
   ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL⟩),
     ∏ i ∈ univF.erase m, w i (a i) =
   ∏ i ∈ univF.erase m, ∑ b:Fin L, w i b:= by
 let S:Finset (Fin k):= univF.erase m
 have hprod:∏ i ∈ S, ∑ b:Fin L, w i b =
     ∑ f ∈ (univF:Finset (Fin k → Fin L)).filter (fun f => f m = ⟨0, hL⟩),
       ∏ i ∈ S, w i (f i):= by
   rw [Finset.prod_sum]
   symm
   refine sum_nbij'
     (fun f => fun i _ => f i)
     (fun g => fun i => if hi:i ∈ S then g i hi else ⟨0, hL⟩)
     ?_ ?_ ?_ ?_ ?_
   · intro f _
     exact Finset.mem_pi.mpr (fun i _ => mem_univF (f i))
   · intro g _
     rw [mem_filter]
     exact ⟨mem_univF _, by simp [S]⟩
   · intro f hf
     rw [mem_filter] at hf
     funext i
     by_cases hi:i ∈ S
     · simp [hi]
     · have him:i = m:= by
         by_contra hne
         exact hi (mem_eraseF.mpr ⟨hne, mem_univF i⟩)
       subst him
       simp [hi, hf.2]
   · intro g _
     funext i hi
     simp [hi]
   · intro f _
     exact (Finset.prod_attach S (fun i => w i (f i))).symm
 exact hprod.symm
lemma maynard_wts_from_params (M_target:ℝ) (B k L:ℕ)
   (hB4:4 ≤ B) (hkB:k = 4*B)
   (hS1_gt:8*max M_target 0+16 < ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ))
   (hL_def:L = ceil (2*(k:ℝ) *
     ((∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)) /
      (∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2)))+B) :
   ∃ (_:1 ≤ k) (hL:1 ≤ L) (c:(Fin k → Fin L) → ℝ),
     (∀ a, 0 ≤ c a) ∧
     (∀ a, L < ∑ i:Fin k, ((a i).val+1) → c a = 0) ∧
     0 < ∑ a:Fin k → Fin L, (c a)^2 ∧
     M_target*(∑ a:Fin k → Fin L, (c a)^2) <
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL⟩),
           (∑ b:Fin L, c (update a m b))^2:= by
 have hB1:1 ≤ B:= by omega
 set S0:ℝ:= ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2 with hS0_def
 set S1:ℝ:= ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ) with hS1_def
 have hS0_bounds:= sum_inv_sq_bounds B hB1
 have hS0_ge:1 ≤ S0:= hS0_bounds.1
 have hS0_lt:S0 < 2:= by
   have hpos:(0:ℝ) < 1/(B:ℝ):= by positivity
   linarith [hS0_bounds.2]
 have hS1_gt16:16 < S1:= by
   have:0 ≤ max M_target 0:= le_max_right _ _
   linarith
 set mu:ℝ:= S1/S0 with hmu_def
 have hmu_gt8:8 < mu:= by
   rw [hmu_def, lt_div_iff₀ (by linarith)]
   linarith
 have hmu_ge1:1 ≤ mu:= by linarith
 have hk1:1 ≤ k:= by omega
 have hL_eq:L = ceil (2*(k:ℝ)*mu)+B:= hL_def
 have hL_ge_2kmu:2*(k:ℝ)*mu ≤ ((L-B:ℕ):ℝ):= by
   have hsub:L-B = ceil (2*(k:ℝ)*mu):= by omega
   rw [hsub]
   exact le_ceil _
 have hL_gt_k:k < L:= by
   have h1:(k:ℝ) < 2*(k:ℝ)*mu:= by
     have hkpos:(0:ℝ) < (k:ℝ):= by positivity
     nlinarith
   have h2:2*(k:ℝ)*mu ≤ (L:ℝ):= by
     calc 2*(k:ℝ)*mu ≤ (ceil (2*(k:ℝ)*mu):ℝ):= le_ceil _
       _ ≤ (L:ℝ):= by
         have hle:ceil (2*(k:ℝ)*mu) ≤ L:= by omega
         exact_mod_cast hle
   exact_mod_cast lt_of_lt_of_le h1 h2
 have hL1:1 ≤ L:= by omega
 have hBL:B ≤ L:= by omega
 have hL_le:(L:ℝ) ≤ 4*(k:ℝ)*mu:= by
   have hceil:(ceil (2*(k:ℝ)*mu):ℝ) < 2*(k:ℝ)*mu+1 :=
     Nat.ceil_lt_add_one (by positivity)
   have hLcast:(L:ℝ) = (ceil (2*(k:ℝ)*mu):ℝ)+(B:ℝ):= by rw [hL_eq]; push_cast; ring
   have hkB_r:(k:ℝ) = 4*(B:ℝ):= by rw [hkB]; push_cast; ring
   have hBpos:(4:ℝ) ≤ (B:ℝ):= by exact_mod_cast hB4
   nlinarith
 let g:Fin L → ℝ:= fun a => if a.val < B then (1:ℝ)/((a.val+1:ℕ):ℝ) else 0
 have hg_nonneg:∀ a, 0 ≤ g a:= by
   intro a; dsimp [g]; split_ifs <;> positivity
 have hg_sum_sq:∑ b:Fin L, (g b)^2 = S0:= by
   calc ∑ b:Fin L, (g b)^2
       = ∑ j ∈ rangeF L, if j < B then (1:ℝ)/((j+1:ℕ):ℝ)^2 else 0:= by
           rw [Fin.sum_univ_eq_sum_range (fun j => (if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0)^2) L]
           refine sum_congr rfl (fun j _ => ?_)
           split_ifs <;> ring
     _ = ∑ j ∈ (rangeF L).filter (· < B), (1:ℝ)/((j+1:ℕ):ℝ)^2:= by rw [sum_filter]
     _ = S0:= by rw [hS0_def]; congr 1; ext j; simp only [mem_filter, mem_rangeF]; omega
 have hg_sum:∑ b:Fin L, g b = S1:= by
   calc ∑ b:Fin L, g b
       = ∑ j ∈ rangeF L, if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0 :=
           Fin.sum_univ_eq_sum_range (fun j => if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0) L
     _ = ∑ j ∈ (rangeF L).filter (· < B), (1:ℝ)/((j+1:ℕ):ℝ):= by rw [sum_filter]
     _ = S1:= by rw [hS1_def]; congr 1; ext j; simp only [mem_filter, mem_rangeF]; omega
 have hg_mean:∑ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2 = S1:= by
   have h1:∀ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2 = g b:= by
     intro b; dsimp [g]; split_ifs
     · have hne:((b.val+1:ℕ):ℝ) ≠ 0:= by positivity
       field_simp
     · ring
   simp_rw [h1]
   exact hg_sum
 have hS0_ne:S0 ≠ 0:= by linarith
 have hS1_eq_mu_S0:S1 = mu*S0:= by rw [hmu_def, div_mul_cancel₀ _ hS0_ne]
 have hg_centered:∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)*(g b)^2 = 0:= by
   have h1:∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)*(g b)^2 =
       (∑ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2) -
       mu*(∑ b:Fin L, (g b)^2):= by
     rw [mul_sum, ← sum_sub_distrib]
     refine sum_congr rfl (fun b _ => by ring)
   rw [h1, hg_mean, hg_sum_sq, hS1_eq_mu_S0]
   ring
 have hg_var:∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2 ≤ (B:ℝ):= by
   have h1:∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2 =
       (∑ b:Fin L, ((b.val+1:ℕ):ℝ)^2*(g b)^2) -
       2*mu*(∑ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2) +
       mu^2*(∑ b:Fin L, (g b)^2):= by
     simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
     refine sum_congr rfl (fun b _ => by ring)
   have hsq:∑ b:Fin L, ((b.val+1:ℕ):ℝ)^2*(g b)^2 = (B:ℝ):= by
     have hterm:∀ b:Fin L, ((b.val+1:ℕ):ℝ)^2*(g b)^2 =
         if b.val < B then (1:ℝ) else 0:= by
       intro b; dsimp [g]; split_ifs
       · have hne:((b.val+1:ℕ):ℝ) ≠ 0:= by positivity
         field_simp
       · ring
     simp_rw [hterm]
     rw [Fin.sum_univ_eq_sum_range (fun j => if j < B then (1:ℝ) else 0) L]
     rw [← sum_filter]
     have heq:(rangeF L).filter (· < B) = rangeF B:= by
       ext j; simp only [mem_filter, mem_rangeF]; omega
     rw [heq]
     rw [sum_const, card_range, nsmul_eq_mul, mul_one]
   rw [h1, hsq, hg_mean, hg_sum_sq, hS1_eq_mu_S0]
   have hnn:0 ≤ mu^2*S0:= mul_nonneg (sq_nonneg _) (by linarith)
   linarith
 let c:(Fin k → Fin L) → ℝ:= fun a =>
   if ∑ i:Fin k, ((a i).val+1) ≤ L then ∏ i:Fin k, g (a i) else 0
 refine ⟨hk1, hL1, c, ?_, ?_, ?_, ?_⟩
 · intro a; dsimp [c]; split_ifs
   · exact prod_nonneg (fun i _ => hg_nonneg (a i))
   · linarith
 · intro a hgt
   dsimp [c]
   rw [if_neg (not_le.mpr hgt)]
 · let a0:Fin k → Fin L:= fun _ => ⟨0, hL1⟩
   have ha0:c a0 = 1:= by
     dsimp [c, a0]
     have hsum:∑ _i:Fin k, (0+1) = k:= by simp
     rw [hsum, if_pos (by omega)]
     refine Finset.prod_eq_one (fun i _ => ?_)
     dsimp [g]; rw [if_pos (by omega)]; norm_num
   have hge:(c a0)^2 ≤ ∑ a:Fin k → Fin L, (c a)^2 :=
     Finset.single_le_sum (f:= fun a => (c a)^2) (fun a _ => sq_nonneg _) (mem_univF a0)
   rw [ha0] at hge
   linarith
 · have hI_le:∑ a:Fin k → Fin L, (c a)^2 ≤ S0^k:= by
     calc ∑ a:Fin k → Fin L, (c a)^2
         ≤ ∑ a:Fin k → Fin L, ∏ i:Fin k, (g (a i))^2:= by
             refine sum_le_sum (fun a _ => ?_)
             dsimp [c]; split_ifs
             · rw [prod_pow]
             · rw [zero_pow (by norm_num:2 ≠ 0)]
               exact prod_nonneg (fun i _ => sq_nonneg _)
       _ = ∏ _i:Fin k, ∑ b:Fin L, (g b)^2:= by rw [prod_sumT]
       _ = S0^k:= by simp [hg_sum_sq]
   have hJm_ge:∀ m:Fin k,
       (1/2:ℝ)*S1^2*S0^(k-1) ≤
       ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩),
         (∑ b:Fin L, c (update a m b))^2:= by
     intro m
     let Um:Finset (Fin k → Fin L) :=
       (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩)
     let Sm:Finset (Fin k):= univF.erase m
     have hSm_card:Sm.card = k-1:= by simp [Sm]
     let W:(Fin k → Fin L) → ℝ:= fun a => ∏ i ∈ Sm, (g (a i))^2
     have hW_nonneg:∀ a, 0 ≤ W a:= fun a => prod_nonneg (fun i _ => sq_nonneg _)
     have hW_sum:∑ a ∈ Um, W a = S0^(k-1):= by
       calc ∑ a ∈ Um, W a
           = ∏ _i ∈ Sm, ∑ b:Fin L, (g b)^2:= pi_sum_wt_factor hL1 m (fun _ b => (g b)^2)
         _ = S0^(k-1):= by simp [hg_sum_sq, hSm_card]
     let Y:(Fin k → Fin L) → ℕ:= fun a => ∑ i ∈ Sm, ((a i).val+1)
     have hgood:∀ a ∈ Um, Y a ≤ L-B →
         (∑ b:Fin L, c (update a m b))^2 = S1^2*W a:= by
       intro a _ hYa
       have hterm:∀ b:Fin L, c (update a m b) =
           g b*∏ i ∈ Sm, g (a i):= by
         intro b
         by_cases hb:b.val < B
         · have hsum_le:∑ i:Fin k, ((update a m b i).val+1) ≤ L:= by
             rw [← Finset.add_sum_erase _ _ (mem_univF m)]
             have heq:∑ i ∈ Sm, ((update a m b i).val+1) = Y a:= by
               refine sum_congr rfl (fun i hi => ?_)
               have hne:i ≠ m:= (mem_eraseF.mp hi).1
               simp [update_of_ne hne]
             simp only [Function.update_self]
             rw [heq]
             omega
           dsimp [c]
           rw [if_pos hsum_le, ← mul_prod_erase _ _ (mem_univF m)]
           simp only [Function.update_self]
           congr 1
           refine prod_congr rfl (fun i hi => ?_)
           have hne:i ≠ m:= (mem_eraseF.mp hi).1
           simp [update_of_ne hne]
         · have hgb:g b = 0:= by dsimp [g]; rw [if_neg hb]
           rw [hgb, zero_mul]
           dsimp [c]
           split_ifs with hle
           · rw [← mul_prod_erase _ _ (mem_univF m)]
             simp [Function.update_self, hgb]
           · rfl
       simp_rw [hterm]
       rw [← sum_mul, hg_sum, mul_pow, ← prod_pow]
     have hJm_good:S1^2*∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a ≤
         ∑ a ∈ Um, (∑ b:Fin L, c (update a m b))^2:= by
       rw [mul_sum]
       calc ∑ a ∈ Um.filter (fun a => Y a ≤ L-B), S1^2*W a
           = ∑ a ∈ Um.filter (fun a => Y a ≤ L-B),
               (∑ b:Fin L, c (update a m b))^2:= by
             refine sum_congr rfl (fun a ha => ?_)
             rw [mem_filter] at ha
             exact (hgood a ha.1 ha.2).symm
         _ ≤ ∑ a ∈ Um, (∑ b:Fin L, c (update a m b))^2 :=
             sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
               (fun _ _ _ => sq_nonneg _)
     have hvar_sum:∑ a ∈ Um, ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a ≤
         (k:ℝ)*(B:ℝ)*S0^(k-1):= by
       have hY_rewrite:∀ a, (Y a:ℝ)-((k-1:ℕ):ℝ)*mu =
           ∑ i ∈ Sm, ((((a i).val+1:ℕ):ℝ)-mu):= by
         intro a
         dsimp [Y]
         rw [Nat.cast_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, hSm_card]
       simp_rw [hY_rewrite, sq, Finset.sum_mul_sum, sum_mul]
       rw [sum_comm]
       have hinner:∀ i ∈ Sm,
           ∑ a ∈ Um, ∑ j ∈ Sm,
             ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a ≤
           (B:ℝ)*S0^(k-2):= by
         intro i hi
         rw [sum_comm]
         have hpair:∀ j ∈ Sm,
             ∑ a ∈ Um,
               ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a =
             if j = i then
               (∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2)*S0^(k-2)
             else 0:= by
           intro j hj
           by_cases hji:j = i
           · subst j
             rw [if_pos rfl]
             let w:Fin k → Fin L → ℝ:= fun r b =>
               if r = i then (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2 else (g b)^2
             have hrew:∀ a,
                 ((((a i).val+1:ℕ):ℝ)-mu)*((((a i).val+1:ℕ):ℝ)-mu)*W a =
                 ∏ r ∈ Sm, w r (a r):= by
               intro a
               dsimp [W]
               rw [← mul_prod_erase Sm (fun r => (g (a r))^2) hi]
               rw [← mul_prod_erase Sm (fun r => w r (a r)) hi]
               have h1:w i (a i) = ((((a i).val+1:ℕ):ℝ)-mu)^2*(g (a i))^2:= by simp [w]
               have h2:∏ r ∈ Sm.erase i, w r (a r) = ∏ r ∈ Sm.erase i, (g (a r))^2:= by
                 refine prod_congr rfl (fun r hr => ?_)
                 have hne:r ≠ i:= (mem_eraseF.mp hr).1
                 simp [w, hne]
               rw [h1, h2]; ring
             simp_rw [hrew]
             rw [pi_sum_wt_factor hL1 m w]
             rw [← mul_prod_erase Sm _ hi]
             have h1:∑ b:Fin L, w i b =
                 ∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2:= by
               simp only [w, ↓reduceIte]
             have h2:∏ r ∈ Sm.erase i, ∑ b:Fin L, w r b = S0^(k-2):= by
               have heq:∀ r ∈ Sm.erase i, ∑ b:Fin L, w r b = S0:= by
                 intro r hr
                 have hne:r ≠ i:= (mem_eraseF.mp hr).1
                 simp only [w, hne, ↓reduceIte, hg_sum_sq]
               rw [prod_congr rfl heq, prod_const]
               have hcard2:(Sm.erase i).card = k-2:= by rw [Finset.card_erase_of_mem hi, hSm_card]; omega
               rw [hcard2]
             rw [h1, h2]
           · rw [if_neg hji]
             let w:Fin k → Fin L → ℝ:= fun r b =>
               if r = i ∨ r = j then (((b.val+1:ℕ):ℝ)-mu)*(g b)^2 else (g b)^2
             have hrew:∀ a,
                 ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a =
                 ∏ r ∈ Sm, w r (a r):= by
               intro a
               dsimp [W]
               rw [← mul_prod_erase Sm (fun r => (g (a r))^2) hi]
               rw [← mul_prod_erase Sm (fun r => w r (a r)) hi]
               have hj':j ∈ Sm.erase i:= mem_eraseF.mpr ⟨hji, hj⟩
               rw [← mul_prod_erase (Sm.erase i) (fun r => (g (a r))^2) hj']
               rw [← mul_prod_erase (Sm.erase i) (fun r => w r (a r)) hj']
               have h1:w i (a i) = ((((a i).val+1:ℕ):ℝ)-mu)*(g (a i))^2:= by simp [w]
               have h2:w j (a j) = ((((a j).val+1:ℕ):ℝ)-mu)*(g (a j))^2:= by simp [w]
               have h3:∏ r ∈ (Sm.erase i).erase j, w r (a r) =
                   ∏ r ∈ (Sm.erase i).erase j, (g (a r))^2:= by
                 refine prod_congr rfl (fun r hr => ?_)
                 have hnej:r ≠ j:= (mem_eraseF.mp hr).1
                 have hnei:r ≠ i:= (mem_eraseF.mp (mem_eraseF.mp hr).2).1
                 simp [w, hnei, hnej]
               rw [h1, h2, h3]; ring
             simp_rw [hrew]
             rw [pi_sum_wt_factor hL1 m w]
             refine prod_eq_zero hi ?_
             simp only [w, true_or, ↓reduceIte]
             exact hg_centered
         rw [sum_congr rfl hpair]
         simp only [Finset.sum_ite_eq', hi, ↓reduceIte]
         exact mulRight_le hg_var (pow_nonneg (by linarith) _)
       calc ∑ i ∈ Sm, ∑ a ∈ Um, ∑ j ∈ Sm,
             ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a
           ≤ ∑ _i ∈ Sm, (B:ℝ)*S0^(k-2):= sum_le_sum hinner
         _ = ((k-1:ℕ):ℝ)*((B:ℝ)*S0^(k-2)):= by rw [sum_const, hSm_card, nsmul_eq_mul]
         _ ≤ (k:ℝ)*((B:ℝ)*S0^(k-1)):= by
             have hk_le:((k-1:ℕ):ℝ) ≤ (k:ℝ):= by exact_mod_cast sub_leN k 1
             have hpow_le:S0^(k-2) ≤ S0^(k-1) :=
               pow_le_pow_right₀ hS0_ge (by omega)
             have hBnn:(0:ℝ) ≤ (B:ℝ):= cast_nonneg B
             have hpnn:0 ≤ S0^(k-2):= pow_nonneg (by linarith) (k-2)
             exact mul_le_mul hk_le (mulLeft_le hpow_le hBnn)
               (mul_nonneg hBnn hpnn) (cast_nonneg k)
         _ = (k:ℝ)*(B:ℝ)*S0^(k-1):= by ring
     have hbad:∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a ≤ (1/2:ℝ)*S0^(k-1):= by
       have hkpos:(0:ℝ) < (k:ℝ):= cast_posN.mpr hk1
       have hBpos:(0:ℝ) < (B:ℝ):= cast_posN.mpr hB1
       have hkmu_pos:0 < (k:ℝ)*mu:= mul_pos hkpos (by linarith)
       have hmarkov:((k:ℝ)*mu)^2*∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a ≤
           ∑ a ∈ Um, ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a:= by
         rw [mul_sum]
         calc ∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), ((k:ℝ)*mu)^2*W a
             ≤ ∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B),
                 ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a:= by
               refine sum_le_sum (fun a ha => ?_)
               rw [mem_filter] at ha
               have hYgt:((L-B:ℕ):ℝ) < (Y a:ℝ):= by exact_mod_cast not_le.mp ha.2
               have hdiff:(k:ℝ)*mu ≤ (Y a:ℝ)-((k-1:ℕ):ℝ)*mu:= by
                 have hksub:((k-1:ℕ):ℝ) ≤ (k:ℝ):= by exact_mod_cast sub_leN k 1
                 have hmul:((k-1:ℕ):ℝ)*mu ≤ (k:ℝ)*mu :=
                   mulRight_le hksub (by linarith)
                 linarith
               have hsq:((k:ℝ)*mu)^2 ≤ ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2:= by
                 rw [sq, sq]
                 exact mul_self_le_mul_self (le_of_lt hkmu_pos) hdiff
               exact mulRight_le hsq (hW_nonneg a)
           _ ≤ ∑ a ∈ Um, ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a :=
               sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                 (fun a _ _ => mul_nonneg (sq_nonneg _) (hW_nonneg a))
       have hcomb:((k:ℝ)*mu)^2*∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a ≤
           (k:ℝ)*(B:ℝ)*S0^(k-1):= hmarkov.trans hvar_sum
       have hkB_r:(k:ℝ) = 4*(B:ℝ):= by rw [hkB]; push_cast; ring
       have hden:(0:ℝ) < ((k:ℝ)*mu)^2:= sq_pos_of_pos hkmu_pos
       have hle1:(k:ℝ)*(B:ℝ) ≤ (1/2:ℝ)*((k:ℝ)*mu)^2:= by
         have hmu2:1 ≤ mu^2:= by rw [sq]; exact one_le_mul_of_one_le_of_one_le hmu_ge1 hmu_ge1
         have hk2:(k:ℝ)*(B:ℝ) = (1/4:ℝ)*(k:ℝ)^2:= by rw [hkB_r]; ring
         have h1:(1/4:ℝ)*(k:ℝ)^2 ≤ (1/2:ℝ)*(k:ℝ)^2:= by
           have:= sq_nonneg (k:ℝ); linarith
         have h2:(1/2:ℝ)*(k:ℝ)^2 ≤ (1/2:ℝ)*((k:ℝ)*mu)^2:= by
           rw [mul_pow]
           have h3:(k:ℝ)^2*1 ≤ (k:ℝ)^2*mu^2 :=
             mulLeft_le hmu2 (sq_nonneg _)
           linarith
         linarith
       have hcomb2:((k:ℝ)*mu)^2*∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a ≤
           ((k:ℝ)*mu)^2*((1/2:ℝ)*S0^(k-1)):= by
         calc ((k:ℝ)*mu)^2*∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a
             ≤ (k:ℝ)*(B:ℝ)*S0^(k-1):= hcomb
           _ ≤ (1/2:ℝ)*((k:ℝ)*mu)^2*S0^(k-1) :=
               mulRight_le hle1 (pow_nonneg (by linarith) _)
           _ = ((k:ℝ)*mu)^2*((1/2:ℝ)*S0^(k-1)):= by ring
       exact le_of_mul_le_mul_left hcomb2 hden
     have hsplit:∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a +
         ∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a = S0^(k-1):= by
       rw [Finset.sum_filter_add_sum_filter_not, hW_sum]
     have hgood_ge:(1/2:ℝ)*S0^(k-1) ≤
         ∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a:= by linarith
     calc (1/2:ℝ)*S1^2*S0^(k-1)
         = S1^2*((1/2:ℝ)*S0^(k-1)):= by ring
       _ ≤ S1^2*∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a :=
           mulLeft_le hgood_ge (sq_nonneg S1)
       _ ≤ ∑ a ∈ Um, (∑ b:Fin L, c (update a m b))^2:= hJm_good
   have hsum_Jm:(k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)) ≤
       ∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩),
           (∑ b:Fin L, c (update a m b))^2:= by
     calc (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))
         = ∑ _m:Fin k, ((1/2:ℝ)*S1^2*S0^(k-1)):= by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
       _ ≤ _:= sum_le_sum (fun m _ => hJm_ge m)
   have hS0_pow:S0^k = S0*S0^(k-1):= by
     conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ, mul_comm]
   have hLHS:M_target*(∑ a:Fin k → Fin L, (c a)^2) ≤ (max M_target 0)*S0^k:= by
     have hInn:0 ≤ ∑ a:Fin k → Fin L, (c a)^2 :=
       sum_nonneg (fun a _ => sq_nonneg _)
     calc M_target*(∑ a:Fin k → Fin L, (c a)^2)
         ≤ (max M_target 0)*(∑ a:Fin k → Fin L, (c a)^2) :=
           mulRight_le (le_max_left _ _) hInn
       _ ≤ (max M_target 0)*S0^k :=
           mulLeft_le hI_le (le_max_right _ _)
   have hmid:(max M_target 0)*S0^k <
       (1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))):= by
     have hLpos:(0:ℝ) < (L:ℝ):= cast_posN.mpr hL1
     rw [one_div_mul_eq_div, lt_div_iff₀' hLpos]
     have hS0pos:0 < S0^(k-1):= pow_pos (by linarith) (k-1)
     have hkpos:(0:ℝ) < (k:ℝ):= cast_posN.mpr hk1
     have hfac:0 < (k:ℝ)*mu*S0*S0^(k-1) :=
       mul_pos (mul_pos (mul_pos hkpos (by linarith)) (by linarith)) hS0pos
     have hkey:(L:ℝ)*((max M_target 0)*S0^k) <
         (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):= by
       calc (L:ℝ)*((max M_target 0)*S0^k)
           ≤ (4*(k:ℝ)*mu)*((max M_target 0)*S0^k) :=
             mulRight_le hL_le
               (mul_nonneg (le_max_right _ _) (pow_nonneg (by linarith) k))
         _ = ((k:ℝ)*mu*S0*S0^(k-1))*(4*max M_target 0):= by rw [hS0_pow]; ring
         _ < ((k:ℝ)*mu*S0*S0^(k-1))*((1/2:ℝ)*S1) :=
             mul_lt_mul_of_pos_left (by linarith) hfac
         _ = (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):= by rw [hS1_eq_mu_S0]; ring
     exact hkey
   have hRHS:(1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))) ≤
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩),
           (∑ b:Fin L, c (update a m b))^2 :=
     mulLeft_le hsum_Jm (one_div_nonneg.mpr (cast_nonneg L))
   linarith
lemma exists_maynard_wts (M_target:ℝ) :
   ∃ (k L:ℕ) (_:1 ≤ k) (hL:1 ≤ L) (c:(Fin k → Fin L) → ℝ),
     (∀ a, 0 ≤ c a) ∧
     (∀ a, L < ∑ i:Fin k, ((a i).val+1) → c a = 0) ∧
     0 < ∑ a:Fin k → Fin L, (c a)^2 ∧
     M_target*(∑ a:Fin k → Fin L, (c a)^2) <
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL⟩),
           (∑ b:Fin L, c (update a m b))^2:= by
 let n:ℕ:= max 2 (ceil (16*max M_target 0+32))
 let B:ℕ:= 2^n
 have hn2:2 ≤ n:= le_max_left _ _
 have hB4:4 ≤ B:= by
   calc 4 = 2^2:= by norm_num
     _ ≤ 2^n:= Nat.pow_le_pow_right (by norm_num) hn2
 have hS1_gt:8*max M_target 0+16 < ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ):= by
   have h1:= harm_pow_two_ge n
   have h2:16*max M_target 0+32 ≤ (n:ℝ):= by
     calc 16*max M_target 0+32
         ≤ (ceil (16*max M_target 0+32):ℝ):= le_ceil _
       _ ≤ (n:ℝ):= by exact_mod_cast le_max_right 2 _
   linarith
 let k:ℕ:= 4*B
 let L:ℕ:= ceil (2*(k:ℝ) *
   ((∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)) /
    (∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2)))+B
 obtain ⟨hk1, hL1, c, hc⟩:= maynard_wts_from_params M_target B k L hB4 rfl hS1_gt rfl
 exact ⟨k, L, hk1, hL1, c, hc⟩
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ArithmeticFunction
def recip:ArithmeticFunction ℝ :=
 ⟨fun n => (n:ℝ)⁻¹, by simp⟩
lemma recip_mul (a b:ℕ) :
   recip (a*b) = recip a*recip b:= by
 change ((↑(a*b):ℝ))⁻¹ = (a:ℝ)⁻¹*(b:ℝ)⁻¹
 rw [cast_mul, mul_inv]
lemma recip_mult:recip.IsMultiplicative :=
 ⟨by simp [recip], fun {_ _} _ => recip_mul _ _⟩
lemma recip_pmul_convolution (f g:ArithmeticFunction ℝ) :
   (f*g).pmul recip = f.pmul recip*g.pmul recip:= by
 ext n
 simp only [pmul_apply, mul_apply, sum_mul]
 refine sum_congr rfl (fun x hx => ?_)
 rw [← (mem_divisorsAntidiagonal.mp hx).1, recip_mul]
 ring
def sqfreePhi (W:ℕ):ArithmeticFunction ℝ:= by
 classical
 exact ⟨fun n => if Squarefree n ∧ n.Coprime W then ((n.totient:ℝ))⁻¹ else 0, by simp⟩
lemma sqfreePhi_mult (W:ℕ):(sqfreePhi W).IsMultiplicative:= by
 classical
 refine ⟨by simp [sqfreePhi], ?_⟩
 intro a b hab
 change (if Squarefree (a*b) ∧ (a*b).Coprime W
     then (↑(a*b).totient:ℝ)⁻¹ else 0) =
   (if Squarefree a ∧ a.Coprime W then (↑a.totient:ℝ)⁻¹ else 0) *
   (if Squarefree b ∧ b.Coprime W then (↑b.totient:ℝ)⁻¹ else 0)
 have hc:(Squarefree (a*b) ∧ (a*b).Coprime W) ↔
     (Squarefree a ∧ a.Coprime W) ∧ (Squarefree b ∧ b.Coprime W):= by
   rw [Nat.squarefree_mul hab, Nat.coprime_mul_iff_left]
   tauto
 rw [Nat.totient_mul hab, cast_mul, mul_inv]
 by_cases ha:Squarefree a ∧ a.Coprime W
 · by_cases hb:Squarefree b ∧ b.Coprime W
   · rw [if_pos (hc.mpr ⟨ha, hb⟩), if_pos ha, if_pos hb]
   · rw [if_neg (fun h => hb (hc.mp h).2), if_pos ha, if_neg hb, mul_zero]
 · rw [if_neg (fun h => ha (hc.mp h).1), if_neg ha, zero_mul]
def phiCorr (W:ℕ):ArithmeticFunction ℝ :=
 ((μ:ArithmeticFunction ℝ).pmul recip)*sqfreePhi W
lemma phiCorr_mult (W:ℕ):(phiCorr W).IsMultiplicative :=
 (isMultiplicative_moebius.intCast.pmul recip_mult).mul (sqfreePhi_mult W)
lemma phiCorr_convolution (W:ℕ) :
   phiCorr W*recip = sqfreePhi W:= by
 have hzeta:(ζ:ArithmeticFunction ℝ).pmul recip = recip:= zeta_pmul _
 have hone:(1:ArithmeticFunction ℝ).pmul recip = 1:= by
   ext n
   rw [pmul_apply]
   by_cases hn:n = 1 <;> simp [hn, one_apply, recip]
 have hinv:(μ:ArithmeticFunction ℝ).pmul recip*recip = 1:= by
   calc
     _ = (μ:ArithmeticFunction ℝ).pmul recip*(ζ:ArithmeticFunction ℝ).pmul recip:= by rw [hzeta]
     _ = 1:= by rw [← recip_pmul_convolution, coe_moebius_mul_coe_zeta, hone]
 rw [phiCorr, mul_right_comm, hinv, one_mul]
lemma convolution_prime_pow_succ (f g:ArithmeticFunction ℝ) {p:ℕ}
   (hp:p.Prime) (k:ℕ)
   (hf₁:f 1 = 1) (hf:∀ j:ℕ, 2 ≤ j → f (p^j) = 0) :
   (f*g) (p^(k+1)) = g (p^(k+1))+f p*g (p^k):= by
 rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a*g b), Nat.sum_divisors_prime_pow hp,
   Finset.sum_range_succ', Finset.sum_range_succ']
 simp only [pow_zero, hf₁, one_mul, Nat.div_one, zero_add]
 have hzero:∑ j ∈ rangeF k, f (p^(j+1+1))*g (p^(k+1)/p^(j+1+1)) = 0:= by
   exact sum_eq_zero (fun j _ => by rw [hf _ (by omega), zero_mul])
 rw [hzero, zero_add, pow_one, pow_succ, Nat.mul_div_cancel _ hp.pos]
 ac_rfl
lemma phiCorr_prime_pow_succ (W:ℕ) {p:ℕ} (hp:p.Prime) (k:ℕ) :
   phiCorr W (p^(k+1)) =
     sqfreePhi W (p^(k+1))-recip p*sqfreePhi W (p^k):= by
 unfold phiCorr
 rw [convolution_prime_pow_succ _ _ hp k]
 · rw [pmul_apply, intCoe_apply, moebius_apply_prime hp, Int.cast_neg, Int.cast_one]
   ring
 · rw [pmul_apply]
   simp [recip]
 · intro j hj
   rw [pmul_apply, intCoe_apply, moebius_apply_prime_pow hp (by omega), if_neg (by omega),
     Int.cast_zero, zero_mul]
lemma sqfreePhi_one (W:ℕ):sqfreePhi W 1 = 1 :=
 (sqfreePhi_mult W).1
lemma sqfreePhi_prime (W:ℕ) {p:ℕ} (hp:p.Prime) :
   sqfreePhi W p = if p ∣ W then 0 else ((p:ℝ)-1)⁻¹:= by
 classical
 unfold sqfreePhi
 change (if Squarefree p ∧ p.Coprime W then (↑p.totient:ℝ)⁻¹ else 0) = _
 rw [Nat.totient_prime hp, cast_subN hp.one_le, cast_one]
 by_cases h:p ∣ W
 · simp only [if_pos h, if_neg (fun hc:Squarefree p ∧ p.Coprime W =>
     (hp.coprime_iff_not_dvd.mp hc.2) h)]
 · rw [if_neg h, if_pos ⟨hp.squarefree, hp.coprime_iff_not_dvd.mpr h⟩]
lemma sqfreePhi_prime_pow (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:2 ≤ k) :
   sqfreePhi W (p^k) = 0:= by
 have hsf:¬ Squarefree (p^k):= by
   rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
   exact fun h => by omega
 simp [sqfreePhi, hsf]
lemma phiCorr_prime (W:ℕ) {p:ℕ} (hp:p.Prime) :
   phiCorr W p =
     if p ∣ W then-(p:ℝ)⁻¹ else ((p:ℝ)*((p:ℝ)-1))⁻¹:= by
 have h:= phiCorr_prime_pow_succ W hp 0
 simp only [pow_zero, zero_add, pow_one] at h
 rw [h, sqfreePhi_one, mul_one, sqfreePhi_prime W hp]
 change (if p ∣ W then 0 else ((p:ℝ)-1)⁻¹)-(p:ℝ)⁻¹ = _
 by_cases hd:p ∣ W
 · simp [hd]
 · rw [if_neg hd, if_neg hd]
   have hp':(2:ℝ) ≤ p:= by exact_mod_cast hp.two_le
   have ha:(p:ℝ) ≠ 0:= by linarith
   have hb:(p:ℝ)-1 ≠ 0:= by linarith
   field_simp
   ring
lemma phiCorr_prime_sq (W:ℕ) {p:ℕ} (hp:p.Prime) :
   phiCorr W (p^2) =
     if p ∣ W then 0 else-((p:ℝ)*((p:ℝ)-1))⁻¹:= by
 rw [show (2:ℕ) = 1+1 by rfl, phiCorr_prime_pow_succ W hp,
   sqfreePhi_prime_pow W hp (by decide), pow_one, sqfreePhi_prime W hp]
 change 0-(p:ℝ)⁻¹*(if p ∣ W then 0 else ((p:ℝ)-1)⁻¹) = _
 by_cases hd:p ∣ W <;> simp [hd, mul_comm]
lemma phiCorr_prime_pow_ge_three (W:ℕ) {p k:ℕ}
   (hp:p.Prime) (hk:3 ≤ k):phiCorr W (p^k) = 0:= by
 obtain ⟨j, rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega:k ≠ 0)
 rw [phiCorr_prime_pow_succ W hp, sqfreePhi_prime_pow W hp (by omega),
   sqfreePhi_prime_pow W hp (by omega), mul_zero, sub_zero]
lemma tsum_prime_pow_of_vanish {f:ℕ → ℝ} {p:ℕ}
   (hf:∀ k, 3 ≤ k → f (p^k) = 0) :
   Summable (fun k:ℕ => f (p^k)) ∧
   (∑' k:ℕ, f (p^k)) = f 1+f p+f (p^2):= by
 have hzero:∀ k ∉ rangeF 3, f (p^k) = 0 :=
   fun k hk => hf k (by simpa using hk)
 refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
 rw [tsum_eq_sum hzero]
 simp [sum_range_succ]
lemma phiCorr_local_mass (W:ℕ) {p:ℕ} (hp:p.Prime) :
   (∑' k:ℕ, phiCorr W (p^k)) =
     if p ∣ W then 1-(p:ℝ)⁻¹ else 1:= by
 rw [(tsum_prime_pow_of_vanish (fun _ hk => phiCorr_prime_pow_ge_three W hp hk)).2,
   (phiCorr_mult W).1, phiCorr_prime W hp, phiCorr_prime_sq W hp]
 by_cases hd:p ∣ W <;> simp [hd, sub_eq_add_neg]
lemma summ_of_local_mass_bound {f:ℕ → ℝ} (hf₀:f 0 = 0) (hf₁:f 1 = 1)
   (hf:∀ n, 0 ≤ f n) (hmul:∀ {m n}, m.Coprime n → f (m*n) = f m*f n)
   {b:ℕ → ℝ} (hb:∀ n, 0 ≤ b n) (hbs:Summable b)
   (hs:∀ p:ℕ, p.Prime → Summable (fun k:ℕ => f (p^k)))
   (hle:∀ p:ℕ, p.Prime → (∑' k:ℕ, f (p^k)) ≤ 1+b p) :
   Summable f:= by
 classical
 refine summable_of_sum_range_le hf (c:= Real.exp (∑' p, b p)) fun N => ?_
 obtain ⟨hsm, hsum⟩:= EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
   hf₁ (fun {m n} h => hmul h) (fun {p} hp => by simpa only [norm_eq_absR, abs_of_nonneg (hf _)] using hs p hp) N
 have hsub:Summable (fun n:N.smoothNumbers => f n):= hsm.of_norm
 let S:= (rangeF N).erase 0
 let e:{n // n ∈ S} ↪ N.smoothNumbers :=
   ⟨fun n => ⟨n, Nat.mem_smoothNumbers_of_lt
     (pos_of_ne_zeroN (mem_eraseF.mp n.2).1)
     (mem_rangeF.mp (Finset.mem_of_mem_erase n.2))⟩,
     fun _ _ h => Subtype.ext (congrArg (fun z:N.smoothNumbers => (z:ℕ)) h)⟩
 have hS:∑ n ∈ S, f n = ∑ n ∈ S.attach.map e, f n:= by
   rw [Finset.sum_map]
   exact (Finset.sum_attach S f).symm
 have he:∑ n ∈ rangeF N, f n = ∑ n ∈ S, f n:= by
   change _ = ∑ n ∈ (rangeF N).erase 0, f n
   by_cases hN:0 ∈ rangeF N
   · rw [← Finset.sum_erase_add _ f hN, hf₀, add_zero]
   · rw [erase_eq_of_notMem hN]
 rw [he, hS]
 calc
   ∑ n ∈ S.attach.map e, f n ≤ ∑' n:N.smoothNumbers, f n :=
     hsub.sum_le_tsum _ (fun n _ => hf n)
   _ = ∏ p ∈ N.primesBelow, ∑' k:ℕ, f (p^k):= hsum.tsum_eq
   _ ≤ ∏ p ∈ N.primesBelow, Real.exp (b p):= by
     refine prod_le_prod (fun p _ => tsum_nonneg (fun _ => hf _)) (fun p hp => ?_)
     exact (hle p (Nat.prime_of_mem_primesBelow hp)).trans (by simpa [add_comm] using Real.add_one_le_exp (b p))
   _ = Real.exp (∑ p ∈ N.primesBelow, b p):= by rw [Real.exp_sum]
   _ ≤ Real.exp (∑' p, b p):= exp_le_exp.mpr (hbs.sum_le_tsum _ fun p _ => hb p)
def wtedCorr (W n:ℕ):ℝ :=
 |phiCorr W n| *(n:ℝ)^(1/4:ℝ)
lemma wtedCorr_nonneg (W n:ℕ):0 ≤ wtedCorr W n :=
 mul_nonneg (abs_nonneg _) (rpow_nonneg (cast_nonneg n) _)
lemma wtedCorr_one (W:ℕ):wtedCorr W 1 = 1:= by simp [wtedCorr, (phiCorr_mult W).1]
lemma wtedCorr_mul (W:ℕ) {a b:ℕ} (h:a.Coprime b) :
   wtedCorr W (a*b) = wtedCorr W a*wtedCorr W b:= by
 rw [wtedCorr, wtedCorr, wtedCorr,
   (phiCorr_mult W).2 h, abs_mul, cast_mul,
   mul_rpow (cast_nonneg a) (cast_nonneg b)]
 ring
lemma wtedCorr_pow_ge_three (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:3 ≤ k) :
   wtedCorr W (p^k) = 0:= by
 simp [wtedCorr, phiCorr_prime_pow_ge_three W hp hk]
lemma wtedCorr_local_mass_le {W:ℕ} (hW:0 < W) {p:ℕ} (hp:p.Prime) :
   (∑' k:ℕ, wtedCorr W (p^k)) ≤
     1+max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ):= by
 rw [(tsum_prime_pow_of_vanish (fun _ hk => wtedCorr_pow_ge_three W hp hk)).2,
   wtedCorr_one]
 have hp2:(2:ℝ) ≤ p:= by exact_mod_cast hp.two_le
 have hp0:(0:ℝ) < p:= by linarith
 have hp1:(1:ℝ) ≤ p:= by linarith
 have ha:(0:ℝ) < p-1:= by linarith
 have hpow:(p:ℝ)^(1/4:ℝ) ≤ (p:ℝ)^(1/2:ℝ) :=
   rpow_le_rpow_of_exponent_le hp1 (by norm_num)
 have hsq:(((p^2:ℕ):ℝ))^(1/4:ℝ) = (p:ℝ)^(1/2:ℝ):= by
   rw [cast_pow, ← rpow_natCast, ← rpow_mul hp0.le]
   norm_num
 have hnn:0 ≤ (p:ℝ)^(-3/2:ℝ):= rpow_nonneg hp0.le _
 by_cases hd:p ∣ W
 · simp only [wtedCorr, phiCorr_prime W hp, phiCorr_prime_sq W hp,
     if_pos hd, abs_neg, abs_of_pos (inv_pos.mpr hp0), abs_zero, zero_mul, add_zero]
   have hpW:(p:ℝ) ≤ W:= by exact_mod_cast le_of_dvdN hW hd
   have he:(p:ℝ)⁻¹*(p:ℝ)^(1/2:ℝ) = (p:ℝ)*(p:ℝ)^(-3/2:ℝ):= by
     conv_lhs => rw [← Real.rpow_neg_one, ← rpow_add hp0]
     rw [show (-1:ℝ)+1/2 = 1+-3/2 by norm_num, rpow_add hp0, rpow_one]
   have h:= (mulLeft_le hpow (inv_nonneg.mpr hp0.le)).trans
     (he.trans_le (mulRight_le (hpW.trans (le_max_right (4:ℝ) _)) hnn))
   linarith
 · rw [show wtedCorr W p =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/4:ℝ) by
     rw [wtedCorr, phiCorr_prime W hp, if_neg hd,
       abs_of_pos (inv_pos.mpr (mul_pos hp0 ha))]]
   rw [show wtedCorr W (p^2) =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/2:ℝ) by
     rw [wtedCorr, phiCorr_prime_sq W hp, if_neg hd, abs_neg,
       abs_of_pos (inv_pos.mpr (mul_pos hp0 ha)), hsq]]
   have hden:((p:ℝ)*((p:ℝ)-1))⁻¹ ≤ 2*((p:ℝ)^2)⁻¹:= by
     rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (mul_pos hp0 ha) (sq_pos_of_pos hp0)]
     nlinarith [mul_nonneg hp0.le (show 0 ≤ (p:ℝ)-2 by linarith)]
   have he:((p:ℝ)^2)⁻¹*(p:ℝ)^(1/2:ℝ) = (p:ℝ)^(-3/2:ℝ):= by
     rw [← rpow_natCast, ← rpow_neg hp0.le, ← rpow_add hp0]
     norm_num
   have key:= mulRight_le hden (rpow_nonneg hp0.le (1/2:ℝ))
   rw [mul_assoc, he] at key
   have hsmall:= mulLeft_le hpow (inv_nonneg.mpr (mul_nonneg hp0.le ha.le))
   have hmax:= mulRight_le (le_max_left (4:ℝ) (W:ℝ)) hnn
   linarith
lemma wtedCorr_summ {W:ℕ} (hW:0 < W) :
   Summable (wtedCorr W):= by
 apply summ_of_local_mass_bound (by simp [wtedCorr]) (wtedCorr_one W)
   (wtedCorr_nonneg W) (fun h => wtedCorr_mul W h)
   (b:= fun p:ℕ => max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ))
 · exact fun n => mul_nonneg (le_trans (by norm_num) (le_max_left _ _))
     (rpow_nonneg (cast_nonneg n) _)
 · exact (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
 · exact fun _ hp => (tsum_prime_pow_of_vanish
     (fun _ hk => wtedCorr_pow_ge_three W hp hk)).1
 · exact fun _ hp => wtedCorr_local_mass_le hW hp
lemma phiCorr_norm_moment {W:ℕ} (hW:0 < W) :
   Summable (fun n:ℕ => |phiCorr W n| *(1+realLog n)):= by
 refine ((wtedCorr_summ hW).mul_left 5).of_nonneg_of_le
   (fun n => mul_nonneg (abs_nonneg _) (by linarith [log_natCast_nonneg n])) ?_
 intro n
 by_cases hn:n = 0
 · subst n
   simp [wtedCorr]
 have hn1:(1:ℝ) ≤ n:= by exact_mod_cast one_le_iff_ne_zeroN.mpr hn
 have hr:= rpow_le_rpow_of_exponent_le hn1 (show (0:ℝ) ≤ 1/4 by norm_num)
 rw [rpow_zero] at hr
 have hl:= Real.log_natCast_le_rpow_div n (show (0:ℝ) < 1/4 by norm_num)
 unfold wtedCorr
 rw [mul_left_comm]
 exact mulLeft_le (by linarith) (abs_nonneg _)
lemma phiCorr_norm_summ {W:ℕ} (hW:0 < W) :
   Summable (fun n:ℕ => ‖phiCorr W n‖):= by
 refine (phiCorr_norm_moment hW).of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
 rw [norm_eq_absR]
 conv_lhs => rw [← mul_one |phiCorr W n|]
 exact mulLeft_le (by linarith [log_natCast_nonneg n]) (abs_nonneg _)
lemma phi_prime_factor_product {W:ℕ} (hW:0 < W) :
   ∏ p ∈ W.primeFactors, (1-(p:ℝ)⁻¹) = (W.totient:ℝ)/W:= by
 have hprod:(0:ℝ) < ∏ p ∈ W.primeFactors, (p:ℝ) :=
   prod_pos (fun p hp => cast_posN.mpr (Nat.pos_of_mem_primeFactors hp))
 have hcast:(W.totient:ℝ)*(∏ p ∈ W.primeFactors, (p:ℝ)) =
     W*∏ p ∈ W.primeFactors, ((p-1:ℕ):ℝ):= by
   rw [← cast_prod, ← cast_prod, ← cast_mul, ← cast_mul,
     Nat.totient_mul_prod_primeFactors]
 calc
   ∏ p ∈ W.primeFactors, (1-(p:ℝ)⁻¹) =
       ∏ p ∈ W.primeFactors, ((p-1:ℕ):ℝ)/(p:ℝ):= by
     refine prod_congr rfl (fun p hp => ?_)
     rw [cast_subN (prime_of_mem_primeFactors hp).one_le, cast_one]
     have hp0:(p:ℝ) ≠ 0:= cast_ne_zero.mpr (prime_of_mem_primeFactors hp).ne_zero
     field_simp
   _ = (W.totient:ℝ)/W:= by
     rw [Finset.prod_div_distrib]
     exact (div_eq_div_iff hprod.ne' (cast_ne_zero.mpr hW.ne')).mpr (by linarith only [hcast])
open Filter
open scoped Topology
lemma phiCorr_mass {W:ℕ} (hW:0 < W) :
   (∑' n:ℕ, phiCorr W n) = (W.totient:ℝ)/W:= by
 have ht:= (phiCorr_mult W).eulerProduct (phiCorr_norm_summ hW)
 have he:(fun N:ℕ => ∏ p ∈ N.primesBelow, ∑' k:ℕ, phiCorr W (p^k))
     =ᶠ[atTop] (fun _ => (W.totient:ℝ)/W):= by
   filter_upwards [eventually_gt_atTop W] with N hN
   rw [← phi_prime_factor_product hW]
   have hsub:W.primeFactors ⊆ N.primesBelow:= by
     intro p hp
     obtain ⟨hpp, hd, _⟩:= mem_primeFactors.mp hp
     exact Nat.mem_primesBelow.mpr ⟨(le_of_dvdN hW hd).trans_lt hN, hpp⟩
   calc
     ∏ p ∈ N.primesBelow, ∑' k:ℕ, phiCorr W (p^k) =
         ∏ p ∈ W.primeFactors, ∑' k:ℕ, phiCorr W (p^k):= by
       symm
       refine Finset.prod_subset hsub (fun p hp hpW => ?_)
       have hpp:= Nat.prime_of_mem_primesBelow hp
       rw [phiCorr_local_mass W hpp,
         if_neg (fun hd => hpW (mem_primeFactors.mpr ⟨hpp, hd, hW.ne'⟩))]
     _ = _:= prod_congr rfl (fun p hp => by
       obtain ⟨hpp, hd, _⟩:= mem_primeFactors.mp hp
       rw [phiCorr_local_mass W hpp, if_pos hd])
 exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)
lemma harm_recip (N:ℕ) :
   ∑ n ∈ IocF 0 N, recip n = (harmonic N:ℝ):= by
 rw [harmonic_eq_sum_Icc]
 simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
 rfl
lemma harm_div_log_error {x:ℝ} (hx:1 ≤ x) {n:ℕ} (hn:0 < n) :
   |(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)-realLog x| ≤ 1+realLog n:= by
 have hn':(0:ℝ) < n:= cast_posN.mpr hn
 by_cases h:1 ≤ x/(n:ℝ)
 · have hlo:= log_le_harmonic_floor (x/(n:ℝ)) (by positivity)
   have hhi:= harmonic_floor_le_one_add_log (x/(n:ℝ)) h
   rw [Real.log_div (show x ≠ 0 by positivity) hn'.ne'] at hlo hhi
   rw [abs_le]
   constructor <;> linarith [log_natCast_nonneg n]
 · have hdiv:x/(n:ℝ) < 1:= lt_of_not_ge h
   have hfloor:⌊x/(n:ℝ)⌋₊ = 0:= Nat.floor_eq_zero.mpr hdiv
   have hle:x ≤ (n:ℝ):= by
     have:= (div_lt_iff₀ hn').mp hdiv
     linarith
   simp only [hfloor, harmonic_zero, Rat.cast_zero, zero_sub, abs_neg]
   rw [abs_of_nonneg (log_nonnegR hx)]
   linarith [log_le_log (by positivity:0 < x) hle]
lemma sum_inv_phi_asymp {W:ℕ} (hW:0 < W) :
   ∃ C:ℝ, ∀ x:ℝ, 1 ≤ x →
     |(∑ d ∈ IocF 0 ⌊x⌋₊, sqfreePhi W d) -
       (W.totient:ℝ)/W*realLog x| ≤ C:= by
 let g:= phiCorr W
 have hg:= phiCorr_norm_moment hW
 refine ⟨∑' n:ℕ, |g n| *(1+realLog n), fun x hx => ?_⟩
 let F:ℕ → ℝ:= fun n => g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
 have hz:∀ n ∉ IocF 0 ⌊x⌋₊, F n = 0:= by
   intro n hn
   by_cases hn₀:n = 0
   · simp [F, g, hn₀]
   · have hgt:⌊x⌋₊ < n:= by
       have:= pos_of_ne_zeroN hn₀
       simp only [memIocF] at hn
       omega
     have hlt:= (Nat.floor_lt (by positivity:0 ≤ x)).mp hgt
     have hdiv:x/(n:ℝ) < 1:= by
       rw [div_lt_iff₀ (cast_posN.mpr (pos_of_ne_zeroN hn₀)), one_mul]
       exact hlt
     simp [F, Nat.floor_eq_zero.mpr hdiv]
 have he:(∑ d ∈ IocF 0 ⌊x⌋₊, sqfreePhi W d) = ∑' n, F n:= by
   rw [tsum_eq_sum hz, ← phiCorr_convolution W, sum_Ioc_mul_eq_sum_sum]
   refine sum_congr rfl (fun n _ => ?_)
   change _ = g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
   rw [harm_recip, Nat.floor_div_natCast]
 have hsum:= (phiCorr_norm_summ hW).of_norm.mul_right (realLog x)
 rw [he, ← phiCorr_mass hW, ← tsum_mul_right]
 rw [← (summable_of_ne_finset_zero hz).tsum_sub hsum]
 have hpoint:∀ n:ℕ,
     ‖F n-g n*realLog x‖ ≤ |g n| *(1+realLog n):= by
   intro n
   rw [norm_eq_absR]
   change |g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)-g n*realLog x| ≤ _
   rw [← mul_sub, abs_mul]
   by_cases hn:n = 0
   · simp [g, hn]
   exact mulLeft_le (harm_div_log_error hx (pos_of_ne_zeroN hn)) (abs_nonneg _)
 have hn:= hg.of_nonneg_of_le (fun n => norm_nonneg _) hpoint
 rw [← norm_eq_absR]
 exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hpoint hg)
lemma cast_div_lower_bound {N d:ℕ} (hd:0 < d) (hdN:d ≤ N) :
   (N:ℝ)/(d:ℝ) ≤ 2*((N/d:ℕ):ℝ):= by
 have hd':(0:ℝ) < d:= cast_posN.mpr hd
 rw [div_le_iff₀ hd']
 have hq:1 ≤ N/d:= (le_div_iff_mul_leN hd).mpr (by simpa using hdN)
 have hdq:d ≤ N/d*d:= by simpa using Nat.mul_le_mul_right d hq
 have hmod:= mod_ltN N hd
 have hdecomp:= div_add_modN N d
 have hle:N ≤ 2*(N/d*d):= by
   rw [mul_comm d (N/d)] at hdecomp
   omega
 exact_mod_cast (show N ≤ 2*(N/d)*d by rwa [mul_assoc])
lemma sum_prime_log_over_prime_le (N:ℕ) (hN:0 < N) :
   ∑ p ∈ (IocF 0 N).filter Nat.Prime, realLog p/(p:ℝ) ≤ 2*realLog N:= by
 classical
 have he:∑ d ∈ IocF 0 N, vonMangoldt d*((N/d:ℕ):ℝ) =
     ∑ n ∈ IocF 0 N, realLog n:= by
   rw [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
   rfl
 have hN':(0:ℝ) < N:= cast_posN.mpr hN
 apply le_of_mul_le_mul_left (a:= (N:ℝ)) _ hN'
 rw [mul_sum]
 calc
   ∑ p ∈ (IocF 0 N).filter Nat.Prime, (N:ℝ)*(realLog p/(p:ℝ)) ≤
       ∑ d ∈ IocF 0 N, 2*(vonMangoldt d*((N/d:ℕ):ℝ)):= by
     refine (sum_le_sum (fun p hp => ?_)).trans
       (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ =>
         mul_nonneg (by norm_num) (mul_nonneg vonMangoldt_nonneg (cast_nonneg _))))
     obtain ⟨hpd, hprime⟩:= mem_filter.mp hp
     rw [← mul_div_assoc, mul_comm (N:ℝ), mul_div_assoc, ← vonMangoldt_apply_prime hprime]
     have h:= mulLeft_le
       (cast_div_lower_bound hprime.pos (memIocF.mp hpd).2) (vonMangoldt_nonneg (n:= p))
     simpa only [mul_left_comm (vonMangoldt p) 2] using h
   _ = 2*∑ n ∈ IocF 0 N, realLog n:= by rw [← mul_sum, he]
   _ ≤ (N:ℝ)*(2*realLog N):= by
     have h:= sum_le_sum (s:= IocF 0 N) (g:= fun _ => realLog N)
       (fun n hn => log_le_log (cast_posN.mpr (memIocF.mp hn).1)
         (cast_le.mpr (memIocF.mp hn).2))
     simp only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at h
     linarith
lemma powerset_wted_sum {ι:Type*} [DecidableEq ι] (S:Finset ι)
   (w L:ι → ℝ) (hw:∀ i ∈ S, 0 ≤ w i) :
   ∑ t ∈ S.powerset, (∏ i ∈ t, w i)*(∑ i ∈ t, L i) =
     (∏ i ∈ S, (1+w i))*∑ i ∈ S, w i*L i/(1+w i):= by
 induction S using Finset.induction_on with
 | empty => simp
 | insert a S ha ih =>
   rw [Finset.sum_powerset_insert ha, prod_insert ha, sum_insert ha]
   have hins:∀ t ∈ S.powerset,
       (∏ i ∈ insert a t, w i)*(∑ i ∈ insert a t, L i) =
         w a*((∏ i ∈ t, w i)*(∑ i ∈ t, L i))+w a*L a*(∏ i ∈ t, w i):= by
     intro t ht
     have hat:a ∉ t:= fun h => ha (mem_powerset.mp ht h)
     rw [prod_insert hat, sum_insert hat]
     ring
   rw [sum_congr rfl hins, sum_add_distrib, ← mul_sum, ← mul_sum,
     ih (fun i hi => hw i (mem_insert_of_memF hi)), ← prod_one_add]
   have hn:1+w a ≠ 0:= by linarith [hw a (mem_insert_selfF a S)]
   have hcancel:(1+w a)*(w a*L a/(1+w a)) = w a*L a:= by field_simp
   conv_rhs =>
     rw [mul_comm (1+w a) (∏ i ∈ S, (1+w i)), mul_assoc, mul_add, hcancel]
   ring
lemma sqfreePhi_prod_primes {W:ℕ} {s:Finset ℕ}
   (hprime:∀ p ∈ s, p.Prime) (hW:∀ p ∈ s, ¬ p ∣ W) :
   sqfreePhi W (∏ p ∈ s, p) = ∏ p ∈ s, ((p:ℝ)-1)⁻¹:= by
 rw [(sqfreePhi_mult W).map_prod_of_prime s hprime]
 exact prod_congr rfl (fun p hp => by rw [sqfreePhi_prime W (hprime p hp), if_neg (hW p hp)])
lemma sum_small_products_le {W:ℕ} {T:Finset ℕ}
   (hp:∀ p ∈ T, p.Prime) (hc:∀ p ∈ T, ¬ p ∣ W) {x:ℝ} :
   ∑ s ∈ T.powerset.filter (fun s:Finset ℕ => (∏ p ∈ s, (p:ℝ)) ≤ x),
       ∏ p ∈ s, ((p:ℝ)-1)⁻¹ ≤
     ∑ d ∈ IocF 0 ⌊x⌋₊, sqfreePhi W d:= by
 classical
 let S:= T.powerset.filter (fun s:Finset ℕ => (∏ p ∈ s, (p:ℝ)) ≤ x)
 let g:Finset ℕ → ℕ:= fun s => ∏ p ∈ s, p
 have hprime:∀ s ∈ S, ∀ p ∈ s, p.Prime :=
   fun s hs p hps => hp p (mem_powerset.mp (mem_filter.mp hs).1 hps)
 have hg:Set.InjOn g S:= by
   intro s hs t ht he
   simpa only [g, primeFactors_prod (hprime s hs), primeFactors_prod (hprime t ht)]
     using congrArg Nat.primeFactors he
 have hsub:S.image g ⊆ IocF 0 ⌊x⌋₊:= by
   intro a ha
   rcases mem_imageF.mp ha with ⟨s, hs, rfl⟩
   refine memIocF.mpr ⟨prod_pos (fun p hp => (hprime s hs p hp).pos), le_floor ?_⟩
   rw [show g s = ∏ p ∈ s, p from rfl, cast_prod]
   exact (mem_filter.mp hs).2
 calc
   _ = ∑ s ∈ S, sqfreePhi W (g s):= by
     refine sum_congr rfl (fun s hs => ?_)
     exact (sqfreePhi_prod_primes (hprime s hs) (fun p hp =>
       hc p (mem_powerset.mp (mem_filter.mp hs).1 hp))).symm
   _ = ∑ a ∈ S.image g, sqfreePhi W a:= (sum_image hg).symm
   _ ≤ _:= sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by
     change 0 ≤ if Squarefree n ∧ n.Coprime W then (n.totient:ℝ)⁻¹ else 0
     split <;> positivity)
lemma sifted_euler_product_le {W:ℕ} (hW:0 < W) :
   ∃ C:ℝ, ∀ R:ℝ, 2 ≤ R →
     ∏ p ∈ ((IocF 0 ⌊R⌋₊).filter fun p => p.Prime ∧ ¬ p ∣ W),
         (1+((p:ℝ)-1)⁻¹) ≤
       8*((W.totient:ℝ)/W)*realLog R+C:= by
 classical
 obtain ⟨C, hC⟩:= sum_inv_phi_asymp hW
 refine ⟨2*C, fun R hR => ?_⟩
 let T:= (IocF 0 ⌊R⌋₊).filter fun p => p.Prime ∧ ¬ p ∣ W
 let w:ℕ → ℝ:= fun p => ((p:ℝ)-1)⁻¹
 let A:= ∏ p ∈ T, (1+w p)
 let weight:Finset ℕ → ℝ:= fun s => ∏ p ∈ s, w p
 let value:Finset ℕ → ℝ:= fun s => ∏ p ∈ s, (p:ℝ)
 have hp:∀ p ∈ T, p.Prime:= fun p hp => (mem_filter.mp hp).2.1
 have hc:∀ p ∈ T, ¬ p ∣ W:= fun p hp => (mem_filter.mp hp).2.2
 have hw:∀ p ∈ T, 0 ≤ w p:= by
   intro p h
   have h':(2:ℝ) ≤ p:= by exact_mod_cast (hp p h).two_le
   exact inv_nonneg.mpr (by linarith)
 have hA:0 ≤ A:= prod_nonneg (fun p h => by linarith [hw p h])
 have hAeq:∑ s ∈ T.powerset, weight s = A:= (prod_one_add T).symm
 have hm:∑ s ∈ T.powerset, weight s*realLog (value s) =
     A*∑ p ∈ T, realLog p/(p:ℝ):= by
   calc
     _ = ∑ s ∈ T.powerset, weight s*(∑ p ∈ s, realLog p):= by
       refine sum_congr rfl (fun s hs => ?_)
       rw [Real.log_prod (fun p h => cast_ne_zero.mpr
         (hp p (mem_powerset.mp hs h)).ne_zero)]
     _ = A*∑ p ∈ T, w p*realLog p/(1+w p) :=
       powerset_wted_sum T w (fun p => realLog p) hw
     _ = _:= by
       congr 1
       refine sum_congr rfl (fun p h => ?_)
       have h2:(2:ℝ) ≤ p:= by exact_mod_cast (hp p h).two_le
       change ((p:ℝ)-1)⁻¹*realLog p/(1+((p:ℝ)-1)⁻¹) = _
       have he:1+((p:ℝ)-1)⁻¹ = p/((p:ℝ)-1):= by
         field_simp [show (p:ℝ)-1 ≠ 0 by linarith]
         ring
       rw [he]
       field_simp [show (p:ℝ) ≠ 0 by linarith, show (p:ℝ)-1 ≠ 0 by linarith]
 have hlog:0 < realLog R:= log_posR (by linarith)
 have hprimeSum:∑ p ∈ T, realLog p/(p:ℝ) ≤ 2*realLog R:= by
   have hN1:1 ≤ ⌊R⌋₊:= le_floor (by norm_num; linarith)
   have hs:T ⊆ (IocF 0 ⌊R⌋₊).filter Nat.Prime :=
     fun p h => mem_filter.mpr ⟨mem_of_mem_filter p h, hp p h⟩
   exact (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
     div_nonneg (log_natCast_nonneg p) (cast_nonneg _))).trans
     ((sum_prime_log_over_prime_le ⌊R⌋₊ hN1).trans (mulLeft_le
       (log_le_log (cast_posN.mpr hN1) (floor_le (by linarith))) (by norm_num)))
 let bad:= T.powerset.filter (fun s => ¬ value s ≤ R^4)
 have hbad:∑ s ∈ bad, weight s ≤ A/2:= by
   have hh:(4*realLog R)*∑ s ∈ bad, weight s ≤ A*(2*realLog R):= by
     rw [mul_sum]
     calc
       _ ≤ ∑ s ∈ bad, weight s*realLog (value s):= by
         refine sum_le_sum (fun s hs => ?_)
         obtain ⟨hS, hlt⟩:= mem_filter.mp hs
         have hlt':= lt_of_not_ge hlt
         have hpow:0 < R^(4:ℕ):= by positivity
         have hle:= log_le_log hpow hlt'.le
         rw [log_powR] at hle
         rw [mul_comm (4*realLog R)]
         exact mulLeft_le hle
           (prod_nonneg (fun p hp => hw p (mem_powerset.mp hS hp)))
       _ ≤ ∑ s ∈ T.powerset, weight s*realLog (value s):= by
         refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun s hs _ => ?_)
         have hsT:= mem_powerset.mp hs
         refine mul_nonneg (prod_nonneg (fun p hp => hw p (hsT hp))) (log_nonnegR ?_)
         exact Finset.one_le_prod (fun p h => by exact_mod_cast (hp p (hsT h)).one_le)
       _ ≤ _:= hm.trans_le (mulLeft_le hprimeSum hA)
   apply le_of_mul_le_mul_left (a:= 4*realLog R) _ (by positivity)
   calc _ ≤ _:= hh
        _ = _:= by ring
 have hsplit:(∑ s ∈ T.powerset.filter (fun s => value s ≤ R^4), weight s) +
     (∑ s ∈ bad, weight s) = A:= by
   rw [show bad = T.powerset.filter (fun s => ¬ value s ≤ R^4) from rfl,
     Finset.sum_filter_add_sum_filter_not, hAeq]
 have hpow:(1:ℝ) ≤ R^(4:ℕ):= one_le_pow₀ (by linarith)
 have hsmall:= sum_small_products_le (W:= W) (x:= R^4) hp hc
 change (∑ s ∈ T.powerset.filter (fun s => value s ≤ R^4), weight s) ≤ _ at hsmall
 have hmain:= (abs_le.mp (hC (R^(4:ℕ)) hpow)).2
 rw [log_powR] at hmain
 change A ≤ _
 linarith only [hbad, hsplit, hsmall, hmain]
lemma abs_prod_sub_prod_le {ι:Type*} (s:Finset ι) (f g:ι → ℝ) :
   |(∏ i ∈ s, f i)-∏ i ∈ s, g i| ≤
     (∏ i ∈ s, (|g i|+|f i-g i|))-∏ i ∈ s, |g i|:= by
 classical
 induction s using Finset.induction with
 | empty => simp
 | insert a s ha ih =>
   rw [prod_insert ha, prod_insert ha, prod_insert ha, prod_insert ha]
   let D:= (∏ i ∈ s, (|g i|+|f i-g i|))-∏ i ∈ s, |g i|
   have hD:0 ≤ D:= (abs_nonneg _).trans ih
   have ha':|f a| ≤ |g a|+|f a-g a|:= by
     have h:= abs_add_le (g a) (f a-g a)
     rwa [show g a+(f a-g a) = f a by ring] at h
   have hcalc:f a*(∏ i ∈ s, f i)-g a*(∏ i ∈ s, g i) =
       f a*((∏ i ∈ s, f i)-∏ i ∈ s, g i)+(f a-g a)*(∏ i ∈ s, g i):= by ring
   rw [hcalc]
   calc
     _ ≤ |f a*((∏ i ∈ s, f i)-∏ i ∈ s, g i)| +
         |(f a-g a)*(∏ i ∈ s, g i)|:= abs_add_le _ _
     _ ≤ (|g a|+|f a-g a|)*D+|f a-g a| *(∏ i ∈ s, |g i|):= by
       rw [abs_mul, abs_mul, Finset.abs_prod]
       exact add_le_add (mul_le_mul ha' ih (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))) le_rfl
     _ = _:= by unfold D; ring
lemma prod_add_sub_prod_le {ι:Type*} (s:Finset ι) (b δ:ι → ℝ)
   (hb:∀ i ∈ s, 1 ≤ b i) (hδ:∀ i ∈ s, 0 ≤ δ i) :
   (∏ i ∈ s, (b i+δ i))-∏ i ∈ s, b i ≤
     (∏ i ∈ s, b i)*(Real.exp (∑ i ∈ s, δ i)-1):= by
 apply sub_le_iff_le_add.mpr
 rw [mul_sub, mul_one, sub_add_cancel, Real.exp_sum, ← prod_mul_distrib]
 refine prod_le_prod (fun i hi => by linarith [hb i hi, hδ i hi]) (fun i hi => ?_)
 calc
   b i+δ i ≤ b i*(1+δ i):= by nlinarith [mul_nonneg (sub_nonneg.mpr (hb i hi)) (hδ i hi)]
   _ ≤ b i*Real.exp (δ i):= mulLeft_le
     (by simpa [add_comm] using Real.add_one_le_exp (δ i)) (by linarith [hb i hi])
lemma abs_sum_kernel_difference_le {ι:Type*} [Fintype ι] [DecidableEq ι]
   {α:ι → Type*} [∀ i, Fintype (α i)] (f g:∀ i, α i → ℝ)
   (w:(∀ i, α i) → ℝ) (C:ℝ) (hC₀:0 ≤ C) (hC:∀ a, |w a| ≤ C)
   (b δ:ι → ℝ) (hb:∀ i, b i = ∑ a:α i, |g i a|)
   (hδ:∀ i, δ i = ∑ a:α i, |f i a-g i a|) (hb₁:∀ i, 1 ≤ b i) :
   |(∑ a:∀ i, α i, w a*∏ i, f i (a i)) -
     ∑ a:∀ i, α i, w a*∏ i, g i (a i)| ≤
     C*(∏ i, b i)*(Real.exp (∑ i, δ i)-1):= by
 classical
 let u:(∀ i, α i) → ℝ:= fun a =>
   (∏ i, (|g i (a i)|+|f i (a i)-g i (a i)|))-∏ i, |g i (a i)|
 have hu:∀ a, |(∏ i, f i (a i))-∏ i, g i (a i)| ≤ u a :=
   fun a => abs_prod_sub_prod_le univF (fun i => f i (a i)) (fun i => g i (a i))
 have htail:∑ a:∀ i, α i, u a ≤ (∏ i, b i)*(Real.exp (∑ i, δ i)-1):= by
   simp only [u, sum_sub_distrib]
   rw [← prod_sumT (fun i (a:α i) => |g i a|+|f i a-g i a|),
     ← prod_sumT (fun i (a:α i) => |g i a|)]
   simp only [sum_add_distrib, ← hb, ← hδ]
   exact prod_add_sub_prod_le _ _ _ (fun i _ => hb₁ i)
     (fun i _ => hδ i ▸ sum_nonneg (fun _ _ => abs_nonneg _))
 rw [← sum_sub_distrib]
 calc
   _ ≤ ∑ a:∀ i, α i, |w a*(∏ i, f i (a i))-w a*(∏ i, g i (a i))| :=
     abs_sum_le_sum_abs _ _
   _ ≤ ∑ a:∀ i, α i, C*u a:= by
     refine sum_le_sum (fun a _ => ?_)
     rw [← mul_sub, abs_mul]
     exact mul_le_mul (hC a) (hu a) (abs_nonneg _) hC₀
   _ ≤ _:= by rw [← mul_sum, mul_assoc]; exact mulLeft_le htail hC₀
lemma inv_square_tail_le (D n:ℕ) (hD:0 < D) :
   ∑ j ∈ rangeF n, ((D+j+1:ℕ):ℝ)⁻¹^2 ≤ (D:ℝ)⁻¹:= by
 have hstrong:∑ j ∈ rangeF n, ((D+j+1:ℕ):ℝ)⁻¹^2 ≤
     (D:ℝ)⁻¹-((D+n:ℕ):ℝ)⁻¹:= by
   induction n with
   | zero => simp
   | succ n ih =>
     rw [sum_range_succ]
     have ha:(0:ℝ) < ((D+n:ℕ):ℝ):= by positivity
     have hb:(0:ℝ) < ((D+n+1:ℕ):ℝ):= by positivity
     have he:((D+n:ℕ):ℝ)⁻¹-((D+n+1:ℕ):ℝ)⁻¹ =
         ((D+n:ℕ):ℝ)⁻¹*((D+n+1:ℕ):ℝ)⁻¹:= by
       field_simp
       push_cast
       ring
     have hmono:((D+n+1:ℕ):ℝ)⁻¹ ≤ ((D+n:ℕ):ℝ)⁻¹ :=
       inv_anti₀ ha (cast_le.mpr (le_succN _))
     have hstep:= mulRight_le hmono (inv_nonneg.mpr hb.le)
     rw [← he, ← sq] at hstep
     rw [show D+(n+1) = D+n+1 by omega]
     exact (add_le_add ih hstep).trans_eq (by ring)
 exact hstrong.trans (sub_le_self _ (inv_nonneg.mpr (cast_nonneg _)))
def sieveMask {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι):Finset ι :=
 m.elim a (fun i => a.erase i)
lemma sieveMask_subset {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι) :
   sieveMask m a ⊆ a:= by
 cases m with
 | none => exact Finset.Subset.rfl
 | some i => exact Finset.erase_subset _ _
def sieveKernel {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (ab:Finset ι × Finset ι):ℝ :=
 if ab.1.card ≤ 1 ∧ ab.2.card ≤ 1 then
   let a:= sieveMask m ab.1
   let b:= sieveMask m ab.2
   let q:= m.elim p (fun _ => p-1)
   ((p-1)⁻¹)^(ab.1.card+ab.2.card) *
     (1+(p^2*(a ∩ b).card-p*(a.card+b.card:ℕ))/q)
 else 0
def sieveDiag {ι:Type*} [DecidableEq ι]
   (w:ℝ) (m:Option ι) (ab:Finset ι × Finset ι):ℝ :=
 if sieveMask m ab.1 = sieveMask m ab.2 then
   w^(ab.1.card+ab.2.card-(sieveMask m ab.1).card)
 else 0
lemma sieveKernel_sub_diagonal_le {ι:Type*} [DecidableEq ι]
   {p:ℝ} (hp:3 ≤ p) (m:Option ι) (ab:Finset ι × Finset ι) :
   |sieveKernel p m ab-sieveDiag ((p-1)⁻¹) m ab| ≤
     2*(((p-1)⁻¹)^(2:ℕ)):= by
 obtain ⟨a, b⟩:= ab
 let w:= (p-1)⁻¹
 let a':= sieveMask m a
 let b':= sieveMask m b
 let q:= m.elim p (fun _ => p-1)
 have hq:0 < q:= by cases m <;> dsimp [q] <;> linarith
 have hw₀:0 < w:= inv_pos.mpr (by linarith)
 have hw₁:w ≤ 1:= inv_le_one_of_one_le₀ (by linarith)
 have ha:a'.card ≤ a.card:= card_le_cardF (sieveMask_subset _ _)
 have hb:b'.card ≤ b.card:= card_le_cardF (sieveMask_subset _ _)
 have hia:(a' ∩ b').card ≤ a'.card:= card_le_cardF Finset.inter_subset_left
 have hib:(a' ∩ b').card ≤ b'.card:= card_le_cardF Finset.inter_subset_right
 have hsquare:0 ≤ w^2:= sq_nonneg w
 change |(if a.card ≤ 1 ∧ b.card ≤ 1 then
     w^(a.card+b.card) *
       (1+(p^2*(a' ∩ b').card-p*(a'.card+b'.card:ℕ))/q)
     else 0) -
   (if a' = b' then w^(a.card+b.card-a'.card) else 0)| ≤ 2*w^2
 by_cases hvalid:a.card ≤ 1 ∧ b.card ≤ 1
 · rw [if_pos hvalid]
   obtain hzero | hone | htwo:a'.card+b'.card = 0 ∨ a'.card+b'.card = 1 ∨
       a'.card+b'.card = 2:= by omega
   · have ha₀:a'.card = 0:= by omega
     have hb₀:b'.card = 0:= by omega
     have he:a' = b':= (Finset.card_eq_zero.mp ha₀).trans (Finset.card_eq_zero.mp hb₀).symm
     have hi:(a' ∩ b').card = 0:= by omega
     rw [hzero, hi, if_pos he, ha₀]
     simp only [cast_zero, mul_zero, sub_self, zero_div, add_zero, mul_one, Nat.sub_zero, abs_zero]
     linarith only [hsquare]
   · have hi:(a' ∩ b').card = 0:= by omega
     have he:a' ≠ b':= by intro he; rw [he] at hone; omega
     simp only [hone, hi, cast_one, cast_zero, mul_zero, mul_one, zero_sub,
       if_neg he, sub_zero, abs_mul, abs_of_pos (pow_pos hw₀ _)]
     have hcoef:|1+-p/q| ≤ w:= by
       cases m with
       | none => dsimp [q]; rw [neg_div, div_self (by linarith), add_neg_cancel, abs_zero]; exact hw₀.le
       | some i =>
         change |1+-p/(p-1)| ≤ (p-1)⁻¹
         have heq:1+-p/(p-1) =-(p-1)⁻¹:= by
           field_simp [show p-1 ≠ 0 by linarith]
           ring
         rw [heq, abs_neg, abs_of_pos hw₀]
     have hexp:2 ≤ a.card+b.card+1:= by omega
     calc
       _ ≤ w^(a.card+b.card)*w:= mulLeft_le hcoef (by positivity)
       _ = w^(a.card+b.card+1):= (pow_succ _ _).symm
       _ ≤ w^2:= pow_le_pow_of_le_one hw₀.le hw₁ hexp
       _ ≤ _:= by linarith
   · have ha₁:a'.card = 1:= by omega
     have hb₁:b'.card = 1:= by omega
     have hab:a.card+b.card = 2:= by omega
     rw [htwo, hab, ha₁]
     norm_num only [Nat.reduceSubDiff, pow_one, Nat.cast_ofNat]
     by_cases he:a' = b'
     · have hi:(a' ∩ b').card = 1:= by rw [he, Finset.inter_self, hb₁]
       rw [if_pos he, hi, cast_one, mul_one]
       have hwi:w^2*(p-1) = w:= by
         unfold w
         field_simp [show p-1 ≠ 0 by linarith]
       have heq:w^2*(1+(p^2-p*2)/q)-w =
           w^2*(1+(p^2-p*2)/q-(p-1)):= by
         rw [mul_sub, hwi]
       rw [heq, abs_mul, abs_of_nonneg hsquare]
       have hcoef:|1+(p^2-p*2)/q-(p-1)| ≤ 1:= by
         cases m with
         | none =>
           have heq:1+(p^2-p*2)/p-(p-1) = 0:= by
             field_simp [show p ≠ 0 by linarith]
             ring
           rw [show q = p by rfl, heq, abs_zero]; norm_num
         | some i =>
           have heq:1+(p^2-p*2)/(p-1)-(p-1) = (p-2)/(p-1):= by
             field_simp [show p-1 ≠ 0 by linarith]
             ring
           rw [show q = p-1 by rfl, heq, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
           exact (div_le_one₀ (by linarith)).mpr (by linarith)
       exact (mulLeft_le hcoef hsquare).trans (by linarith)
     · have hi:(a' ∩ b').card = 0:= by
         by_contra h
         have hi₁:(a' ∩ b').card = 1:= by omega
         exact he ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega :
           a'.card ≤ (a' ∩ b').card)).symm.trans
           (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega :
             b'.card ≤ (a' ∩ b').card)))
       rw [if_neg he, hi, cast_zero, mul_zero, zero_sub, sub_zero, abs_mul, abs_of_nonneg hsquare]
       have hratio:1 ≤ p/q ∧ p/q ≤ 3/2:= by
         have hlo:q ≤ p:= by cases m <;> dsimp [q] <;> linarith
         have hhi:p ≤ 3/2*q:= by cases m <;> dsimp [q] <;> linarith
         exact ⟨(le_div_iff₀ hq).mpr (by simpa using hlo), (div_le_iff₀ hq).mpr hhi⟩
       have hcoef:|1+-(p*2)/q| ≤ 2:= by
         rw [neg_div, mul_comm p (2:ℝ), mul_div_assoc, abs_le]
         constructor <;> linarith [hratio.1, hratio.2]
       simpa only [mul_comm (w^2)] using mulLeft_le hcoef hsquare
 · rw [if_neg hvalid]
   by_cases he:a' = b'
   · have hexp:2 ≤ a.card+b.card-a'.card:= by
       rw [← he] at hb
       omega
     rw [if_pos he, zero_sub, abs_neg, abs_of_pos (pow_pos hw₀ _)]
     exact (pow_le_pow_of_le_one hw₀.le hw₁ hexp).trans (by linarith)
   · rw [if_neg he, sub_zero, abs_zero]
     positivity
lemma sieveDiagonal_nonneg {ι:Type*} [DecidableEq ι] {w:ℝ} (hw:0 ≤ w)
   (m:Option ι) (ab:Finset ι × Finset ι):0 ≤ sieveDiag w m ab:= by
 unfold sieveDiag
 split
 · exact pow_nonneg hw _
 · exact le_rfl
lemma sum_pow_card_finset {ι:Type*} [Fintype ι] [DecidableEq ι] (w:ℝ) :
   (∑ a:Finset ι, w^a.card) = (1+w)^Fintype.card ι:= by
 calc
   _ = ∑ a ∈ (univF:Finset ι).powerset, ∏ _i ∈ a, w:= by simp only [Finset.powerset_univ, prod_const]
   _ = ∏ _i:ι, (1+w):= (prod_one_add _).symm
   _ = _:= by rw [prod_const, card_univ]
lemma erased_eq_iff {ι:Type*} [DecidableEq ι] (i:ι) (a b:Finset ι) :
   b.erase i = a.erase i ↔ b = a.erase i ∨ b = insert i (a.erase i):= by
 constructor
 · intro h
   by_cases hi:i ∈ b
   · right
     rw [← h, Finset.insert_erase hi]
   · left
     simpa only [erase_eq_of_notMem hi] using h
 · rintro (h | h)
   · rw [h, Finset.erase_idem]
   · rw [h, Finset.erase_insert (Finset.notMem_erase _ _)]
lemma sieveDiagonal_inner {ι:Type*} [Fintype ι] [DecidableEq ι]
   (w:ℝ) (m:Option ι) (a:Finset ι) :
   (∑ b:Finset ι, sieveDiag w m (a, b)) =
     w^a.card*m.elim 1 (fun _ => 1+w):= by
 classical
 cases m with
 | none =>
   simp only [Option.elim_none, mul_one]
   rw [sum_eq_single a]
   · simp [sieveDiag, sieveMask]
   · intro b _ hb
     exact if_neg (Ne.symm hb)
   · simp
 | some i =>
   let a₀:= a.erase i
   let a₁:= insert i a₀
   have h₀:i ∉ a₀:= Finset.notMem_erase _ _
   have h₁:i ∈ a₁:= mem_insert_selfF _ _
   have hne:a₀ ≠ a₁:= fun he => h₀ (he.symm ▸ h₁)
   have he₀:a₀.erase i = a₀:= erase_eq_of_notMem h₀
   have he₁:a₁.erase i = a₀:= Finset.erase_insert h₀
   have hcard:a₁.card = a₀.card+1:= Finset.card_insert_of_notMem h₀
   rw [← sum_subset (s₁:= {a₀, a₁}) (s₂:= univF) (subset_univ _)]
   · rw [sum_insert (by simpa using hne), Finset.sum_singleton]
     change (if a₀ = a₀.erase i then w^(a.card+a₀.card-a₀.card) else 0) +
       (if a₀ = a₁.erase i then w^(a.card+a₁.card-a₀.card) else 0) =
       w^a.card*(1+w)
     rw [if_pos he₀.symm, if_pos he₁.symm, hcard,
       show a.card+(a₀.card+1)-a₀.card = a.card+1 by omega,
       add_sub_cancelN, pow_succ, mul_add, mul_one]
   · intro b _ hb
     apply if_neg
     intro h
     have he:b.erase i = a.erase i:= h.symm
     exact hb (by simpa [a₀, a₁] using (erased_eq_iff i a b).mp he)
lemma sieveDiagonal_mass {ι:Type*} [Fintype ι] [DecidableEq ι] {w:ℝ} (hw:0 ≤ w)
   (m:Option ι) :
   (∑ ab:Finset ι × Finset ι, |sieveDiag w m ab|) =
     (1+w)^(Fintype.card ι+m.elim 0 (fun _ => 1)):= by
 simp only [abs_of_nonneg (sieveDiagonal_nonneg hw _ _), sum_prod_type,
   sieveDiagonal_inner, ← sum_mul, sum_pow_card_finset]
 cases m <;> simp [pow_succ]
lemma sieveKernel_local_mass_bound {ι:Type*} [Fintype ι] [DecidableEq ι] {p:ℝ} (hp:3 ≤ p)
   (m:Option ι) :
   (∑ ab:Finset ι × Finset ι, |sieveKernel p m ab-sieveDiag ((p-1)⁻¹) m ab|) ≤
     2*((Fintype.card (Finset ι × Finset ι):ℕ):ℝ)*((p-1)⁻¹)^(2:ℕ):= by
 calc
   _ ≤ ∑ _ab:Finset ι × Finset ι, 2*((p-1)⁻¹)^(2:ℕ) :=
     sum_le_sum (fun ab _ => sieveKernel_sub_diagonal_le hp m ab)
   _ = _:= by rw [sum_const, card_univ, nsmul_eq_mul]; ring
lemma sum_inv_square_Ioc_le (D N:ℕ) (hD:0 < D) :
   (∑ j ∈ IocF D N, ((j:ℝ)⁻¹)^2) ≤ (D:ℝ)⁻¹:= by
 have he:(∑ j ∈ IocF D N, ((j:ℝ)⁻¹)^2) =
     ∑ j ∈ rangeF (N-D), (((D+j+1:ℕ):ℝ)⁻¹)^2:= by
   symm
   refine sum_nbij' (fun j => D+j+1) (fun j => j-(D+1)) ?_ ?_ ?_ ?_ ?_
   · intro j hj
     have hj':= mem_rangeF.mp hj
     exact memIocF.mpr ⟨by omega, by omega⟩
   · intro j hj
     obtain ⟨hl, hu⟩:= memIocF.mp hj
     exact mem_rangeF.mpr (by omega)
   · intro j _
     omega
   · intro j hj
     obtain ⟨hl, _⟩:= memIocF.mp hj
     omega
   · intro _ _
     rfl
 rw [he]
 exact inv_square_tail_le D (N-D) hD
def sifted (W:ℕ) (R:ℝ):Finset ℕ :=
 (IocF 0 ⌊R⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ W)
lemma sifted_prime {W:ℕ} {R:ℝ} {p:ℕ} (hp:p ∈ sifted W R) :
   p.Prime:= (mem_filter.mp hp).2.1
lemma sifted_not_dvd {W:ℕ} {R:ℝ} {p:ℕ} (hp:p ∈ sifted W R) :
   ¬ p ∣ W:= (mem_filter.mp hp).2.2
def localWt (p:ℕ):ℝ:= ((p:ℝ)-1)⁻¹
lemma localWt_nonneg {p:ℕ} (hp:p.Prime):0 ≤ localWt p:= by
 have hp₂:(2:ℝ) ≤ p:= by exact_mod_cast hp.two_le
 exact inv_nonneg.mpr (by linarith)
lemma siftedPrime_square_tail {D W:ℕ} (hD:0 < D)
   (hW:∀ p ≤ D, p.Prime → p ∣ W) (R:ℝ) :
   ∑ p ∈ sifted W R, (localWt p)^2 ≤ 4/(D:ℝ):= by
 have hsub:sifted W R ⊆ IocF D ⌊R⌋₊:= by
   intro p hp
   have hbound:D < p:= lt_of_not_ge (fun h => sifted_not_dvd hp (hW p h (sifted_prime hp)))
   exact memIocF.mpr ⟨hbound, (memIocF.mp (mem_of_mem_filter p hp)).2⟩
 have hpoint:∀ p ∈ sifted W R, (localWt p)^2 ≤ 4*((p:ℝ)⁻¹)^2:= by
   intro p hp
   have hp₂:(2:ℝ) ≤ p:= by exact_mod_cast (sifted_prime hp).two_le
   have hp₀:(0:ℝ) < p:= by linarith
   have hle:localWt p ≤ 2*(p:ℝ)⁻¹:= by
     unfold localWt
     rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by linarith) hp₀, one_mul]
     linarith
   have hs:= pow_le_pow_left₀ (localWt_nonneg (sifted_prime hp)) hle 2
   exact hs.trans_eq (by ring)
 calc
   _ ≤ ∑ p ∈ sifted W R, 4*((p:ℝ)⁻¹)^2:= sum_le_sum hpoint
   _ ≤ ∑ p ∈ IocF D ⌊R⌋₊, 4*((p:ℝ)⁻¹)^2 :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
   _ ≤ _:= by
     rw [← mul_sum, div_eq_mul_inv]
     exact mulLeft_le (sum_inv_square_Ioc_le D ⌊R⌋₊ hD) (by norm_num)
lemma global_sieve_kernel_difference {ι:Type*} [Fintype ι] [DecidableEq ι]
   {D W:ℕ} (hD:2 ≤ D) (hW:∀ p ≤ D, p.Prime → p ∣ W) (R:ℝ) (m:Option ι)
   (v:(sifted W R → Finset ι × Finset ι) → ℝ) {C:ℝ} (hC:0 ≤ C)
   (hv:∀ a, |v a| ≤ C) :
   |(∑ a:sifted W R → Finset ι × Finset ι, v a*∏ p:sifted W R, sieveKernel p m (a p)) -
     ∑ a:sifted W R → Finset ι × Finset ι,
       v a*∏ p:sifted W R, sieveDiag (localWt p) m (a p)| ≤
   C*(∏ p ∈ sifted W R, (1+localWt p))^(Fintype.card ι+m.elim 0 (fun _ => 1)) *
     (Real.exp (8*(Fintype.card (Finset ι × Finset ι):ℝ)/D)-1):= by
 classical
 let T:= sifted W R
 let K:ℝ:= Fintype.card (Finset ι × Finset ι)
 let n:= Fintype.card ι+m.elim 0 (fun _ => 1)
 let b:T → ℝ:= fun p => (1+localWt p)^n
 let δ:T → ℝ:= fun p => ∑ ab:Finset ι × Finset ι,
   |sieveKernel (p:ℕ) m ab-sieveDiag (localWt p) m ab|
 have hb:∀ p:T, 1 ≤ b p:= fun p => one_le_pow₀
   (by linarith [localWt_nonneg (sifted_prime p.2)])
 have h:= abs_sum_kernel_difference_le (ι:= T) (α:= fun _ => Finset ι × Finset ι)
   (fun p => sieveKernel (p:ℕ) m) (fun p => sieveDiag (localWt p) m)
   v C hC hv b δ (fun p => (sieveDiagonal_mass
     (localWt_nonneg (sifted_prime p.2)) m).symm) (fun _ => rfl) hb
 have hδ:∑ p:T, δ p ≤ 8*K/(D:ℝ):= by
   calc
     _ ≤ ∑ p:T, (2*K)*(localWt p)^2:= by
       refine sum_le_sum (fun p _ => ?_)
       have hprime:= sifted_prime p.2
       have hdvd:= sifted_not_dvd p.2
       have hgt:D < (p:ℕ):= lt_of_not_ge (fun he => hdvd (hW p he hprime))
       have hp3:3 ≤ (p:ℕ):= by omega
       exact sieveKernel_local_mass_bound (by exact_mod_cast hp3) m
     _ = 2*K*∑ p ∈ T, (localWt p)^2:= by
       rw [← mul_sum]
       exact congrArg (fun x:ℝ => 2*K*x)
         (Finset.sum_subtype T (fun _ => Iff.rfl) (fun p => (localWt p)^2)).symm
     _ ≤ 2*K*(4/(D:ℝ)):= mulLeft_le
       (siftedPrime_square_tail (by omega) hW R) (mul_nonneg (by norm_num) (cast_nonneg _))
     _ = _:= by ring
 have he:(∏ p:T, b p) = (∏ p ∈ T, (1+localWt p))^n:= by
   rw [← prod_pow]
   exact (Finset.prod_subtype T (fun _ => Iff.rfl) (fun p => (1+localWt p)^n)).symm
 rw [he] at h
 exact h.trans (mulLeft_le
   (sub_le_sub_right (exp_le_exp.mpr hδ) 1)
   (mul_nonneg hC (pow_nonneg (prod_nonneg (fun p hp =>
     by linarith [localWt_nonneg (sifted_prime hp)])) _)))
lemma exists_sifted_affine_ap {ι:Type*} [Fintype ι] [DecidableEq ι]
   (h:ι → ℕ) (hh:Injective h) {M b:ℕ} (hM:0 < M)
   (hadm:∀ p, p.Prime → ∃ x, ∀ i, ¬ p ∣ M*x+b+h i) (D:ℕ) :
   ∃ W ν:ℕ, 0 < W ∧ M ∣ W ∧ ν < W ∧ ν ≡ b [MOD M] ∧
     (∀ p ≤ D, p.Prime → p ∣ W) ∧
     (∀ i, (ν+h i).Coprime W) ∧
     (∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p)):= by
 classical
 let δ:ι × ι → ℕ:= fun ij => if ij.1 = ij.2 then 1 else Nat.dist (h ij.1) (h ij.2)
 let W:= M*(D.factorial*∏ ij:ι × ι, δ ij)
 have hδ:∀ ij, 0 < δ ij:= by
   intro ij
   unfold δ
   split_ifs with hi
   · exact Nat.one_pos
   · exact Nat.dist_pos_of_ne (hh.ne hi)
 have hW:0 < W:= mul_posN hM (mul_posN (Nat.factorial_pos D)
   (prod_pos (fun ij _ => hδ ij)))
 have hMW:M ∣ W:= dvd_mul_right _ _
 have hpW:∀ p ≤ D, p.Prime → p ∣ W:= by
   intro p hp hp'
   exact ((hp'.dvd_factorial.mpr hp).trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _)
 let a:ℕ → ℕ:= fun p => if hp:p.Prime then Classical.choose (hadm p hp) else 0
 have ha:∀ p, p.Prime → ∀ i, ¬ p ∣ M*a p+b+h i:= by
   intro p hp i
   rw [show a p = Classical.choose (hadm p hp) by exact dif_pos hp]
   exact Classical.choose_spec (hadm p hp) i
 let z:= Nat.chineseRemainderOfFinset a id W.primeFactors
   (fun p hp => (prime_of_mem_primeFactors hp).ne_zero)
   (fun p hp q hq hpq => (Nat.coprime_primes (prime_of_mem_primeFactors hp)
     (prime_of_mem_primeFactors hq)).mpr hpq)
 let ν:= (M*(z:ℕ)+b) % W
 refine ⟨W, ν, hW, hMW, mod_ltN _ hW, ?_, hpW, ?_, ?_⟩
 · exact ((Nat.mod_modEq _ _).of_dvd hMW).trans (Nat.modEq_modulus_mul_add_iff.mp (ModEq.refl _))
 · intro i
   by_contra hc
   obtain ⟨p, hp, hdiv, hdW⟩:= Nat.Prime.not_coprime_iff_dvd.mp hc
   have hz:(z:ℕ) ≡ a p [MOD p]:= z.2 p (mem_primeFactors.mpr ⟨hp, hdW, hW.ne'⟩)
   have hmod:ν+h i ≡ M*a p+b+h i [MOD p] :=
     (((Nat.mod_modEq _ _).of_dvd hdW).add_right (h i)).trans
       (((hz.mul_left M).add_right b).add_right (h i))
   exact ha p hp i (modEq_zero_iff_dvd.mp (hmod.symm.trans (modEq_zero_iff_dvd.mpr hdiv)))
 · intro p hp hnp i j hij
   by_contra hne
   have hdist:p ∣ Nat.dist (h i) (h j):= by
     obtain hle | hle:= le_total (h i) (h j)
     · rw [Nat.dist_eq_sub_of_le hle]
       exact (Nat.modEq_iff_dvd' hle).mp hij
     · rw [Nat.dist_eq_sub_of_le_right hle]
       exact (Nat.modEq_iff_dvd' hle).mp (Eq.symm hij)
   have hd:δ (i, j) ∣ ∏ ij:ι × ι, δ ij :=
     Finset.dvd_prod_of_mem δ (mem_univF (i, j))
   have hv:δ (i, j) = Nat.dist (h i) (h j):= if_neg hne
   exact hnp (((hv ▸ hdist:p ∣ δ (i, j)).trans hd).trans
     ((dvd_mul_left _ _).trans (dvd_mul_left _ _)))
def primeLog (n:ℕ):ℝ:= if n.Prime then realLog n else 0
lemma primeLog_sum_le_card {ι:Type*} [Fintype ι] (n:ι → ℕ) {L:ℝ}
   (hL:∀ i, (n i).Prime → realLog (n i) ≤ L) :
   ∑ i:ι, primeLog (n i) ≤
     (((univF:Finset ι).filter fun i => (n i).Prime).card:ℝ)*L:= by
 unfold primeLog
 rw [← sum_filter]
 calc
   _ ≤ ∑ _i ∈ (univF:Finset ι).filter (fun i => (n i).Prime), L :=
     sum_le_sum (fun i hi => hL i (mem_filter.mp hi).2)
   _ = _:= by rw [sum_const, nsmul_eq_mul]
lemma exists_prime_count_of_moments {ι:Type*} [Fintype ι] (r:ℕ) (S:Finset ℕ)
   (f:ℕ → ι → ℕ) (u:ℕ → ℝ) {L:ℝ} (hL:0 ≤ L)
   (hlog:∀ n ∈ S, ∀ i, (f n i).Prime → realLog (f n i) ≤ L)
   (h:(r:ℝ)*L*(∑ n ∈ S, u n^2) <
     ∑ n ∈ S, u n^2*∑ i:ι, primeLog (f n i)) :
   ∃ n ∈ S, r ≤ ((univF:Finset ι).filter fun i => (f n i).Prime).card:= by
 by_contra! hn
 apply (not_le_of_gt h)
 rw [mul_sum]
 refine sum_le_sum (fun n hnS => ?_)
 have hcard:(((univF:Finset ι).filter fun i => (f n i).Prime).card:ℝ) ≤ r :=
   cast_le.mpr (hn n hnS).le
 rw [mul_comm ((r:ℝ)*L)]
 exact mulLeft_le ((primeLog_sum_le_card (f n) (hlog n hnS)).trans
   (mulRight_le hcard hL)) (sq_nonneg _)
lemma exists_affine_parameter {M b n N:ℕ} (h:M*N+b < n)
   (hmod:n ≡ b [MOD M]) :
   ∃ x, N < x ∧ n = M*x+b:= by
 have hbn:b ≤ n:= by omega
 obtain ⟨x, hx⟩:= (Nat.modEq_iff_dvd' hbn).mp hmod.symm
 have hnx:n = M*x+b:= by omega
 refine ⟨x, ?_, hnx⟩
 by_contra! hle
 exact (not_le_of_gt h) (hnx ▸ add_le_add_rightN (Nat.mul_le_mul_left _ hle) _)
def boxUpper {L:ℕ} (R:ℝ) (j:Fin L):ℝ :=
 R^(((j.val+1:ℕ):ℝ)/L)
def boxLower {L:ℕ} (R:ℝ) (j:Fin L):ℝ :=
 R^((j.val:ℝ)/L)
def logBox {L:ℕ} (R:ℝ) (j:Fin L):Finset ℕ :=
 IocF (if j.val = 0 then 0 else ⌊boxLower R j⌋₊) ⌊boxUpper R j⌋₊
lemma boxLower_le_upper {L:ℕ} {R:ℝ} (hR:1 ≤ R) (j:Fin L) :
   boxLower R j ≤ boxUpper R j:= by
 unfold boxLower boxUpper
 exact rpow_le_rpow_of_exponent_le hR (divRight_le
   (by exact_mod_cast le_succN j.val) (cast_nonneg L))
lemma boxUpper_le_R {L:ℕ} {R:ℝ} (hR:1 ≤ R) (j:Fin L) :
   boxUpper R j ≤ R:= by
 unfold boxUpper
 conv_rhs => rw [← rpow_one R]
 exact rpow_le_rpow_of_exponent_le hR ((div_le_one₀ (cast_posN.mpr
   (Nat.zero_lt_of_lt j.isLt))).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt))
lemma logBox_subset {L:ℕ} {R:ℝ} (hR:1 ≤ R) (j:Fin L) :
   logBox R j ⊆ IocF 0 ⌊R⌋₊:= by
 intro n hn
 obtain ⟨hlo, hhi⟩:= memIocF.mp hn
 exact memIocF.mpr ⟨(zero_leN _).trans_lt hlo,
   hhi.trans (floor_mono (boxUpper_le_R hR j))⟩
lemma logBox_disj {L:ℕ} {R:ℝ} (hR:1 ≤ R) {i j:Fin L} (hij:i ≠ j) :
   Disjoint (logBox R i) (logBox R j):= by
 suffices H:∀ a b:Fin L, a < b → Disjoint (logBox R a) (logBox R b) by
   obtain h | h:= lt_or_gt_of_ne hij
   · exact H _ _ h
   · exact (H _ _ h).symm
 intro a b h
 have hab:a.val < b.val:= h
 have hb:b.val ≠ 0:= by omega
 unfold logBox
 rw [if_neg hb]
 apply Finset.Ioc_disjoint_Ioc_of_le
 apply floor_mono
 exact rpow_le_rpow_of_exponent_le hR (divRight_le
   (by exact_mod_cast Nat.succ_le_of_lt hab) (cast_nonneg L))
lemma logBox_product_le {ι:Type*} [Fintype ι] {L:ℕ} (hL:0 < L)
   {R:ℝ} (hR:1 ≤ R) {a:ι → Fin L} {n:ι → ℕ}
   (ha:∑ i, ((a i).val+1) ≤ L) (hn:∀ i, n i ∈ logBox R (a i)) :
   (∏ i, (n i:ℝ)) ≤ R:= by
 have hR₀:0 < R:= by linarith
 have hexp:(∑ i, (((a i).val+1:ℕ):ℝ)/(L:ℝ)) ≤ 1:= by
   rw [← sum_div, div_le_one₀ (cast_posN.mpr hL), ← Nat.cast_sum]
   exact_mod_cast ha
 calc
   _ ≤ ∏ i, boxUpper R (a i):= by
     refine prod_le_prod (fun i _ => cast_nonneg _) (fun i _ => ?_)
     exact (cast_le.mpr (memIocF.mp (hn i)).2).trans
       (floor_le (rpow_nonneg hR₀.le _))
   _ = R^(∑ i, (((a i).val+1:ℕ):ℝ)/(L:ℝ)):= (Real.rpow_sum_of_pos hR₀ _ _).symm
   _ ≤ R:= (rpow_le_rpow_of_exponent_le hR hexp).trans_eq (rpow_one _)
lemma logBox_mass_asymp {W:ℕ} (hW:0 < W) :
   ∃ C:ℝ, 0 ≤ C ∧ ∀ {L:ℕ} (R:ℝ), 1 ≤ R → ∀ j:Fin L,
     |(∑ d ∈ logBox R j, sqfreePhi W d) -
       (W.totient:ℝ)/(W:ℝ)*realLog R/(L:ℝ)| ≤ C:= by
 obtain ⟨C, hC⟩:= sum_inv_phi_asymp hW
 have hC₀:0 ≤ C:= (abs_nonneg _).trans (hC 1 le_rfl)
 refine ⟨2*C, by linarith, fun {L} R hR j => ?_⟩
 have hR₀:0 < R:= by linarith
 have hL:(0:ℝ) < L:= cast_posN.mpr (Nat.zero_lt_of_lt j.isLt)
 have hlo:1 ≤ boxLower R j :=
   one_le_rpow hR (div_nonneg (cast_nonneg _) hL.le)
 have hhi:1 ≤ boxUpper R j:= hlo.trans (boxLower_le_upper hR j)
 let f:ℝ → ℝ:= fun x => ∑ d ∈ IocF 0 ⌊x⌋₊, sqfreePhi W d
 let ρ:ℝ:= (W.totient:ℝ)/W
 have hh:|f (boxUpper R j)-ρ*realLog (boxUpper R j)| ≤ C:= hC _ hhi
 have hl:|f (boxLower R j)-ρ*realLog (boxLower R j)| ≤ C:= hC _ hlo
 have hlog:realLog (boxUpper R j)-realLog (boxLower R j) = realLog R/(L:ℝ):= by
   unfold boxUpper boxLower
   rw [log_rpow hR₀, log_rpow hR₀, Nat.cast_add, cast_one]
   field_simp
   ring
 by_cases hj:j.val = 0
 · have he:realLog (boxUpper R j) = realLog R/(L:ℝ):= by
     unfold boxUpper
     rw [log_rpow hR₀, hj]
     push_cast
     ring
   rw [logBox, if_pos hj]
   change |f (boxUpper R j)-ρ*realLog R/(L:ℝ)| ≤ _
   rw [mul_div_assoc, ← he]
   exact hh.trans (by linarith)
 · rw [logBox, if_neg hj]
   have he:∑ d ∈ IocF ⌊boxLower R j⌋₊ ⌊boxUpper R j⌋₊, sqfreePhi W d =
       f (boxUpper R j)-f (boxLower R j):= by
     unfold f
     rw [← Finset.Ioc_union_Ioc_eq_Ioc (zero_leN _)
       (floor_mono (boxLower_le_upper hR j)), sum_union
         (Finset.Ioc_disjoint_Ioc_of_le le_rfl), add_sub_cancel_left]
   rw [he]
   change |f (boxUpper R j)-f (boxLower R j)-ρ*realLog R/(L:ℝ)| ≤ _
   rw [mul_div_assoc, ← hlog, mul_sub]
   have he':f (boxUpper R j)-f (boxLower R j) -
       (ρ*realLog (boxUpper R j)-ρ*realLog (boxLower R j)) =
       (f (boxUpper R j)-ρ*realLog (boxUpper R j)) -
       (f (boxLower R j)-ρ*realLog (boxLower R j)):= by ring
   rw [he']
   have htri:= abs_sub_le (f (boxUpper R j)-ρ*realLog (boxUpper R j)) 0
     (f (boxLower R j)-ρ*realLog (boxLower R j))
   simp only [sub_zero, zero_sub, abs_neg] at htri
   exact htri.trans (by linarith only [hh, hl])
def subProd {T:Finset ℕ} (s:Finset T):ℕ :=
 ∏ p ∈ s, (p:ℕ)
def subsetWt {T:Finset ℕ} (s:Finset T):ℝ :=
 ∏ p ∈ s, localWt p
lemma sum_sifted_subsets_eq (W:ℕ) (R:ℝ) (A:Finset ℕ)
   (hA:A ⊆ IocF 0 ⌊R⌋₊) :
   (∑ s ∈ (univF:Finset (Finset (sifted W R))).filter
     (fun s => subProd s ∈ A), subsetWt s) =
       ∑ n ∈ A, sqfreePhi W n:= by
 classical
 let T:= sifted W R
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 let S:= (univF:Finset (Finset T)).filter (fun s => subProd s ∈ A)
 have hprime:∀ s:Finset T, ∀ p ∈ s.map e, p.Prime:= by
   intro s p hp
   obtain ⟨p, _, rfl⟩:= mem_map.mp hp
   exact sifted_prime p.2
 have hndvd:∀ s:Finset T, ∀ p ∈ s.map e, ¬ p ∣ W:= by
   intro s p hp
   obtain ⟨p, _, rfl⟩:= mem_map.mp hp
   exact sifted_not_dvd p.2
 have hval (s:Finset T):(∏ p ∈ s.map e, p) = subProd s:= by rw [prod_map]; rfl
 have hinj:Injective (subProd (T:= T)):= by
   intro s t hst
   apply Finset.map_injective e
   rw [← primeFactors_prod (hprime s), ← primeFactors_prod (hprime t), hval, hval, hst]
 have hweight (s:Finset T):sqfreePhi W (subProd s) = subsetWt s:= by
   rw [← hval s, sqfreePhi_prod_primes (hprime s) (hndvd s), prod_map]
   rfl
 change (∑ s ∈ S, subsetWt s) = _
 calc
   _ = ∑ s ∈ S, sqfreePhi W (subProd s) :=
     sum_congr rfl (fun s _ => (hweight s).symm)
   _ = ∑ n ∈ S.image subProd, sqfreePhi W n:= (sum_image hinj.injOn).symm
   _ = _:= by
     refine sum_subset (fun n hn => ?_) (fun n hn hnS => ?_)
     · obtain ⟨s, hs, rfl⟩:= mem_imageF.mp hn
       exact (mem_filter.mp hs).2
     · by_contra hne
       have hgood:Squarefree n ∧ n.Coprime W:= by
         by_contra h
         exact hne (by simp [sqfreePhi, h])
       have hsub:n.primeFactors ⊆ T:= by
         intro p hp
         obtain ⟨hp', hpd, hn₀⟩:= mem_primeFactors.mp hp
         exact mem_filter.mpr ⟨memIocF.mpr ⟨hp'.pos,
           (le_of_dvdN (pos_of_ne_zeroN hn₀) hpd).trans (memIocF.mp (hA hn)).2⟩,
           hp', hp'.coprime_iff_not_dvd.mp (hgood.2.coprime_dvd_left hpd)⟩
       let s:Finset T:= T.attach.filter (fun p => (p:ℕ) ∈ n.primeFactors)
       have hs:s.map e = n.primeFactors:= by
         ext p
         constructor
         · intro hx
           obtain ⟨p, hp, rfl⟩:= mem_map.mp hx
           exact (mem_filter.mp hp).2
         · intro hp
           exact mem_map.mpr ⟨⟨p, hsub hp⟩, mem_filter.mpr
             ⟨Finset.mem_attach _ _, hp⟩, rfl⟩
       have hsn:subProd s = n:= by rw [← hval s, hs, Nat.prod_primeFactors_of_squarefree hgood.1]
       exact hnS (mem_imageF.mpr ⟨s, mem_filter.mpr
         ⟨mem_univF _, hsn.symm ▸ hn⟩, hsn⟩)
def transposeSievePair {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] :
   (β → Finset ι × Finset ι) ≃ (ι → Finset β × Finset β) where
 toFun a i:= (univF.filter (fun p => i ∈ (a p).1),
   univF.filter (fun p => i ∈ (a p).2))
 invFun b p:= (univF.filter (fun i => p ∈ (b i).1),
   univF.filter (fun i => p ∈ (b i).2))
 left_inv a:= by
   funext p
   apply Prod.ext <;> ext i <;> simp
 right_inv a:= by
   funext i
   apply Prod.ext <;> ext p <;> simp
def sieveDiagonalCell {ι:Type*} [DecidableEq ι]
   (w:ℝ) (m:Option ι) (i:ι) (a b:Finset ι):ℝ :=
 if some i = m then
   (if i ∈ a then w else 1)*(if i ∈ b then w else 1)
 else if (i ∈ a ↔ i ∈ b) then (if i ∈ a then w else 1) else 0
lemma sieveMask_mem {ι:Type*} [DecidableEq ι]
   (m:Option ι) (a:Finset ι) (i:ι) :
   i ∈ sieveMask m a ↔ some i ≠ m ∧ i ∈ a:= by
 cases m <;> simp [sieveMask]
lemma sieveDiagonal_eq_cells {ι:Type*} [Fintype ι] [DecidableEq ι]
   (w:ℝ) (m:Option ι) (a b:Finset ι) :
   sieveDiag w m (a, b) = ∏ i:ι, sieveDiagonalCell w m i a b:= by
 classical
 have he:sieveMask m a = sieveMask m b ↔
     ∀ i, some i ≠ m → (i ∈ a ↔ i ∈ b):= by
   rw [Finset.ext_iff]
   simp only [sieveMask_mem]
   constructor
   · intro h i hi
     simpa [hi] using h i
   · intro h i
     by_cases hi:some i = m
     · simp [hi]
     · simp [hi, h i hi]
 by_cases h:sieveMask m a = sieveMask m b
 · unfold sieveDiag
   rw [if_pos h]
   have hpoint:∀ i:ι, sieveDiagonalCell w m i a b =
       (if i ∈ a then w else 1)*(if some i = m ∧ i ∈ b then w else 1):= by
     intro i
     by_cases hi:some i = m
     · simp [sieveDiagonalCell, hi]
     · simp [sieveDiagonalCell, hi, (he.mp h) i hi]
   simp only [hpoint, prod_mul_distrib]
   rw [← prod_filter, ← prod_filter]
   simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, prod_const]
   have hcard:(univF.filter (fun i:ι => some i = m ∧ i ∈ b)).card =
       b.card-(sieveMask m b).card:= by
     have heq:univF.filter (fun i:ι => some i = m ∧ i ∈ b) =
         b.filter (fun i => some i = m):= by ext i; simp [and_comm]
     rw [heq]
     have herase:b.filter (fun i => some i ≠ m) = sieveMask m b:= by
       ext i
       simp [sieveMask_mem, and_comm]
     have hsplit:= Finset.card_filter_add_card_filter_not
       (s:= b) (p:= fun i => some i = m)
     rw [herase] at hsplit
     omega
   rw [hcard, ← pow_add, ← h]
   have hle:(sieveMask m a).card ≤ b.card:= h ▸ card_le_cardF (sieveMask_subset m b)
   congr 1
   omega
 · unfold sieveDiag
   rw [if_neg h]
   obtain ⟨i, hn⟩:= not_forall.mp (he.not.mp h)
   have hi:some i ≠ m:= fun hi => hn (fun hh => (hh hi).elim)
   have hab:¬ (i ∈ a ↔ i ∈ b):= fun hh => hn (fun _ => hh)
   symm
   exact prod_eq_zero (mem_univF i) (by simp [sieveDiagonalCell, hi, hab])
def coordDiag {β ι:Type*} [DecidableEq β] [DecidableEq ι]
   (w:β → ℝ) (m:Option ι) (i:ι) (st:Finset β × Finset β):ℝ :=
 if some i = m then (∏ p ∈ st.1, w p)*(∏ p ∈ st.2, w p)
 else if st.1 = st.2 then ∏ p ∈ st.1, w p else 0
lemma prod_sieveDiagonal_transpose {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] (w:β → ℝ) (m:Option ι)
   (a:β → Finset ι × Finset ι) :
   (∏ p:β, sieveDiag (w p) m (a p)) =
     ∏ i:ι, coordDiag w m i (transposeSievePair a i):= by
 classical
 have hc:(∏ p:β, sieveDiag (w p) m (a p)) =
     ∏ p:β, ∏ i:ι, sieveDiagonalCell (w p) m i (a p).1 (a p).2:= by
   exact prod_congr rfl (fun p _ => sieveDiagonal_eq_cells _ _ _ _)
 rw [hc, Finset.prod_comm]
 refine prod_congr rfl (fun i _ => ?_)
 let s:Finset β:= univF.filter (fun p => i ∈ (a p).1)
 let t:Finset β:= univF.filter (fun p => i ∈ (a p).2)
 change (∏ p:β, sieveDiagonalCell (w p) m i (a p).1 (a p).2) =
   coordDiag w m i (s, t)
 by_cases hi:some i = m
 · simp only [sieveDiagonalCell, coordDiag, if_pos hi, prod_mul_distrib]
   rw [← prod_filter, ← prod_filter]
 · simp only [sieveDiagonalCell, coordDiag, if_neg hi]
   have he:s = t ↔ ∀ p:β, i ∈ (a p).1 ↔ i ∈ (a p).2:= by
     rw [Finset.ext_iff]
     simp [s, t]
   by_cases h:s = t
   · rw [if_pos h]
     simp only [if_pos (he.mp h _)]
     rw [← prod_filter]
   · rw [if_neg h]
     obtain ⟨p, hp⟩:= not_forall.mp (he.not.mp h)
     exact prod_eq_zero (mem_univF p) (if_neg hp)
lemma sum_sieveDiagonal_transpose {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] (w:β → ℝ) (m:Option ι)
   (v:(ι → Finset β × Finset β) → ℝ) :
   (∑ a:β → Finset ι × Finset ι, v (transposeSievePair a)*∏ p:β, sieveDiag (w p) m (a p)) =
     ∑ b:ι → Finset β × Finset β, v b*∏ i:ι, coordDiag w m i (b i):= by
 apply sum_equivT transposeSievePair
 intro a
 rw [prod_sieveDiagonal_transpose]
def resRange (N q a:ℕ):Finset ℕ :=
 (rangeF (N+1)).filter (fun n => n ≡ a [MOD q])
lemma residueRange_card_bounds {N q a:ℕ} (hq:0 < q) :
   N/q ≤ (resRange N q a).card ∧ (resRange N q a).card ≤ N/q+1:= by
 constructor
 · rw [← card_range (N/q)]
   refine Finset.card_le_card_of_injOn (fun j => q*j+a % q) (fun j hj => ?_) ?_
   · change q*j+a % q ∈ resRange N q a
     have hj':= mem_rangeF.mp hj
     have hm:= mod_ltN a hq
     have hmul:q*(j+1) ≤ q*(N/q):= Nat.mul_le_mul_left q (by omega)
     have hle:= div_add_modN N q
     refine mem_filter.mpr ⟨mem_rangeF.mpr ?_, ?_⟩
     · rw [Nat.mul_succ] at hmul
       omega
     · exact (Nat.modEq_modulus_mul_add_iff.mpr (Nat.mod_modEq _ _).symm).symm
   · intro i _ j _ h
     change q*i+a % q = q*j+a % q at h
     have hmul:q*i = q*j:= by omega
     exact Nat.eq_of_mul_eq_mul_left hq hmul
 · rw [← card_range (N/q+1)]
   refine Finset.card_le_card_of_injOn (fun n => n/q) (fun n hn => ?_) ?_
   · have hn':= mem_rangeF.mp (mem_filter.mp hn).1
     exact mem_rangeF.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
   · intro m hm n hn h
     change m/q = n/q at h
     have he:m % q = n % q :=
       (mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm
     rw [← div_add_modN m q, ← div_add_modN n q, h, he]
lemma residueRange_error {x:ℝ} (hx:0 ≤ x) {q a:ℕ} (hq:0 < q) :
   |((resRange ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)| ≤ 1:= by
 obtain ⟨hl, hu⟩:= residueRange_card_bounds (N:= ⌊x⌋₊) (a:= a) hq
 have hnn:0 ≤ x/(q:ℝ):= div_nonneg hx (cast_nonneg q)
 have hf:(⌊x⌋₊/q:ℕ) = ⌊x/(q:ℝ)⌋₊:= (Nat.floor_div_natCast _ _).symm
 rw [hf] at hl hu
 have hrl:(↑⌊x/(q:ℝ)⌋₊:ℝ) ≤ (resRange ⌊x⌋₊ q a).card:= by exact_mod_cast hl
 have hru:((resRange ⌊x⌋₊ q a).card:ℝ) ≤ ↑⌊x/(q:ℝ)⌋₊+1:= by exact_mod_cast hu
 rw [abs_le]
 constructor
 · linarith [lt_floor_add_one (x/(q:ℝ))]
 · linarith [floor_le hnn]
lemma residueInterval_error {x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y) {q a:ℕ} (hq:0 < q) :
   |(((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ)| ≤ 2:= by
 have he:resRange ⌊x⌋₊ q a ∪
     ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])) = resRange ⌊y⌋₊ q a:= by
   ext n
   simp only [resRange, mem_unionF, mem_filter, mem_rangeF, memIocF]
   have hh:= floor_mono hxy
   constructor
   · rintro (⟨h, hr⟩ | ⟨⟨_, h⟩, hr⟩)
     · exact ⟨by omega, hr⟩
     · exact ⟨by omega, hr⟩
   · rintro ⟨hn, hr⟩
     by_cases hn':n ≤ ⌊x⌋₊
     · exact Or.inl ⟨by omega, hr⟩
     · exact Or.inr ⟨⟨by omega, by omega⟩, hr⟩
 have hdis:Disjoint (resRange ⌊x⌋₊ q a)
     ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])):= by
   refine disjoint_leftF.mpr (fun n hn hn' => ?_)
   have hl:= mem_rangeF.mp (mem_filter.mp hn).1
   have hh:= (memIocF.mp (mem_filter.mp hn').1).1
   omega
 have heq:= Finset.card_union_of_disjoint hdis
 rw [he] at heq
 have hcast:= congrArg (fun n:ℕ => (n:ℝ)) heq
 push_cast at hcast
 have hdiff:(((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ) =
   (((resRange ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) -
     (((resRange ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)):= by
   rw [sub_div]
   linarith only [hcast]
 rw [hdiff]
 have htri:= abs_sub_le (((resRange ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) 0
   (((resRange ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ))
 simp only [sub_zero, zero_sub, abs_neg] at htri
 exact htri.trans (by
   have h:= add_le_add (residueRange_error (hx.trans hxy) (a:= a) hq)
     (residueRange_error hx (a:= a) hq)
   norm_num at h ⊢
   exact h)
def thetaAP (x:ℝ) (q a:ℕ):ℝ :=
 ∑ p ∈ (rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD q]), realLog p
def apError (x:ℝ) (q a:ℕ):ℝ :=
 |thetaAP x q a-x/(q.totient:ℝ)|
def coprimeResidues (q:ℕ):Finset ℕ :=
 (rangeF (q+2)).filter (fun a => a.Coprime q)
lemma coprimeResidues_nonempty (q:ℕ):(coprimeResidues q).Nonempty :=
 ⟨1, mem_filter.mpr ⟨mem_rangeF.mpr (by omega), Nat.coprime_one_left _⟩⟩
def worstErr (x:ℝ) (q:ℕ):ℝ :=
 ((coprimeResidues q).image (apError x q)).max'
   ((coprimeResidues_nonempty q).image _)
lemma exists_worst_ap_residue (x:ℝ) (q:ℕ) :
   ∃ a:ℕ, a.Coprime q ∧ worstErr x q = apError x q a:= by
 have h:= Finset.max'_mem ((coprimeResidues q).image (apError x q))
   ((coprimeResidues_nonempty q).image _)
 obtain ⟨a, ha, he⟩:= mem_imageF.mp h
 exact ⟨a, (mem_filter.mp ha).2, he.symm⟩
lemma worstAPError_nonneg (x:ℝ) (q:ℕ):0 ≤ worstErr x q:= by
 obtain ⟨a, -, ha⟩:= exists_worst_ap_residue x q
 exact ha ▸ abs_nonneg _
lemma apError_le_worst {x:ℝ} {q a:ℕ} (hq:0 < q) (ha:a.Coprime q) :
   apError x q a ≤ worstErr x q:= by
 have hcop:(a % q).Coprime q:= by
   change Nat.gcd (a % q) q = 1
   rw [← Nat.gcd_rec, Nat.gcd_comm]
   exact ha
 have hamem:a % q ∈ coprimeResidues q :=
   mem_filter.mpr ⟨mem_rangeF.mpr ((mod_ltN _ hq).trans (by omega)), hcop⟩
 have he:apError x q (a % q) = apError x q a:= by
   unfold apError thetaAP
   have hsets:((rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p ≡ a % q [MOD q])) =
       (rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD q]):= by
     ext p
     simp only [mem_filter]
     change (_ ∧ _ ∧ p % q = (a % q) % q) ↔ (_ ∧ _ ∧ p % q = a % q)
     rw [Nat.mod_mod]
   rw [hsets]
 rw [← he]
 exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hamem)
lemma apError_crude {x:ℝ} (hx:2 ≤ x) {q a:ℕ} (hq:0 < q)
   (hqx:(q:ℝ) ≤ x) :
   apError x q a ≤ (2*realLog x+1)*(x/(q.totient:ℝ)):= by
 have hq':(0:ℝ) < q:= cast_posN.mpr hq
 have hφ:(0:ℝ) < q.totient:= cast_posN.mpr (totient_pos.mpr hq)
 have hlog:0 ≤ realLog x:= log_nonnegR (by linarith)
 have hpos:0 ≤ thetaAP x q a:= sum_nonneg (fun p _ => log_natCast_nonneg p)
 have hsize:= (abs_le.mp (residueRange_error (by linarith:0 ≤ x) (a:= a) hq)).2
 have hsz:((resRange ⌊x⌋₊ q a).card:ℝ) ≤ 2*(x/(q.totient:ℝ)):= by
   have h₁:1 ≤ x/(q:ℝ):= (le_div_iff₀ hq').mpr (by simpa using hqx)
   have h₂:x/(q:ℝ) ≤ x/(q.totient:ℝ) :=
     divLeft_le (by linarith) hφ (cast_le.mpr (Nat.totient_le q))
   linarith
 have ht:thetaAP x q a ≤ (2*(x/(q.totient:ℝ)))*realLog x:= by
   have hsub:(rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD q]) ⊆
       resRange ⌊x⌋₊ q a:= fun p hp =>
     mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2⟩
   apply (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => log_natCast_nonneg p)).trans
   have hterm:∀ p ∈ resRange ⌊x⌋₊ q a, realLog p ≤ realLog x:= by
     intro p hp
     by_cases hp₀:p = 0
     · simpa [hp₀] using hlog
     · have hp':= mem_rangeF.mp (mem_filter.mp hp).1
       exact log_le_log (cast_posN.mpr (pos_of_ne_zeroN hp₀))
         ((cast_le.mpr (Nat.le_of_lt_succ hp')).trans (floor_le (by linarith)))
   calc
     _ ≤ ∑ _p ∈ resRange ⌊x⌋₊ q a, realLog x:= sum_le_sum hterm
     _ = ((resRange ⌊x⌋₊ q a).card:ℝ)*realLog x:= by simp [nsmul_eq_mul]
     _ ≤ _:= mulRight_le hsz hlog
 unfold apError
 rw [abs_le]
 constructor <;> nlinarith only [hpos, ht, div_nonneg (show 0 ≤ x by linarith) hφ.le,
   mul_nonneg (div_nonneg (show 0 ≤ x by linarith) hφ.le) hlog]
lemma worstAPError_crude {x:ℝ} (hx:2 ≤ x) {q:ℕ} (hq:0 < q)
   (hqx:(q:ℝ) ≤ x) :
   worstErr x q ≤ (2*realLog x+1)*(x/(q.totient:ℝ)):= by
 obtain ⟨a, -, ha⟩:= exists_worst_ap_residue x q
 rw [ha]
 exact apError_crude hx hq hqx
def HasBombieriVinogradov:Prop :=
 ∀ A:ℝ, 0 < A → ∃ B C:ℝ, ∀ x:ℝ, 2 ≤ x →
   ∀ a:ℕ → ℕ, (∀ q, (a q).Coprime q) →
     ∑ q ∈ IccF 1 ⌊sqrtR x/realLog x^B⌋₊, apError x q (a q)
       ≤ C*x/realLog x^A
lemma sum_worstAPError {hbv:HasBombieriVinogradov} {A:ℝ} (hA:0 < A) :
   ∃ B C:ℝ, ∀ x:ℝ, 2 ≤ x → ∀ Q:ℕ, Q ≤ ⌊sqrtR x/realLog x^B⌋₊ →
     ∑ q ∈ IccF 1 Q, worstErr x q ≤ C*x/realLog x^A:= by
 obtain ⟨B, C, h⟩:= hbv A hA
 refine ⟨B, C, fun x hx Q hQ => ?_⟩
 choose a ha he using (exists_worst_ap_residue x)
 have hsum:= h x hx a ha
 calc
   _ ≤ ∑ q ∈ IccF 1 ⌊sqrtR x/realLog x^B⌋₊, worstErr x q :=
     sum_le_sum_of_subset_of_nonneg
       (fun q hq => memIccF.mpr ⟨(memIccF.mp hq).1, (memIccF.mp hq).2.trans hQ⟩)
       (fun q _ _ => worstAPError_nonneg x q)
   _ ≤ _:= by simp_rw [he]; exact hsum
def tupleBoxWt {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (R:ℝ) (c:(ι → Fin L) → ℝ) (n:ι → ℕ):ℝ :=
 ∑ a:ι → Fin L, c a*∏ i:ι, (if n i ∈ logBox R (a i) then 1 else 0)
lemma tupleBoxWt_eq_sum_filter {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (R:ℝ) (c:(ι → Fin L) → ℝ) (n:ι → ℕ) :
   tupleBoxWt R c n = ∑ a ∈ univF.filter (fun a => ∀ i, n i ∈ logBox R (a i)), c a:= by
 classical
 unfold tupleBoxWt
 rw [sum_filter]
 refine sum_congr rfl (fun a _ => ?_)
 by_cases ha:∀ i, n i ∈ logBox R (a i)
 · simp [ha]
 · obtain ⟨i, hi⟩:= not_forall.mp ha
   have he:(∏ j:ι, (if n j ∈ logBox R (a j) then (1:ℝ) else 0)) = 0 :=
     prod_eq_zero (mem_univF i) (if_neg hi)
   rw [he, mul_zero]
   exact (if_neg ha).symm
lemma abs_tupleBoxWt_le {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   {R:ℝ} (hR:1 ≤ R) (c:(ι → Fin L) → ℝ) {C:ℝ} (hC:0 ≤ C)
   (hc:∀ a, |c a| ≤ C) (n:ι → ℕ) :
   |tupleBoxWt R c n| ≤ C:= by
 classical
 rw [tupleBoxWt_eq_sum_filter]
 let S:Finset (ι → Fin L):= univF.filter (fun a => ∀ i, n i ∈ logBox R (a i))
 have hsub:S.card ≤ 1:= by
   apply card_le_one.mpr
   intro a ha b hb
   funext i
   by_contra hn
   exact disjoint_leftF.mp (logBox_disj hR hn) ((mem_filter.mp ha).2 i)
     ((mem_filter.mp hb).2 i)
 change |∑ a ∈ S, c a| ≤ C
 calc
   _ ≤ ∑ a ∈ S, |c a|:= abs_sum_le_sum_abs _ _
   _ ≤ ∑ _a ∈ S, C:= sum_le_sum (fun a _ => hc a)
   _ ≤ C:= by
     rw [sum_const, nsmul_eq_mul]
     exact (mulRight_le (by exact_mod_cast hsub) hC).trans_eq (one_mul _)
lemma tupleBoxWt_support {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (hL:0 < L) {R:ℝ} (hR:1 ≤ R) (c:(ι → Fin L) → ℝ)
   (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) (n:ι → ℕ)
   (hn:R < ∏ i, (n i:ℝ)):tupleBoxWt R c n = 0:= by
 classical
 rw [tupleBoxWt_eq_sum_filter]
 refine sum_eq_zero (fun a ha => ?_)
 apply hc
 by_contra! h
 exact (not_le_of_gt hn) (logBox_product_le hL hR h (mem_filter.mp ha).2)
lemma integrate_two_product_wts {ι:Type*} [Fintype ι] [DecidableEq ι]
   {σ δ:Type*} [Fintype σ] [Fintype δ]
   (a b:(ι → σ) → ℝ) (f g:ι → σ → δ → ℝ) (K:ι → δ → ℝ) :
   ∑ z:ι → δ,
     (∑ x:ι → σ, a x*∏ i, f i (x i) (z i)) *
       (∑ y:ι → σ, b y*∏ i, g i (y i) (z i))*∏ i, K i (z i) =
     ∑ x:ι → σ, ∑ y:ι → σ, a x*b y *
       ∏ i, ∑ t:δ, f i (x i) t*g i (y i) t*K i t:= by
 calc
   _ = ∑ z:ι → δ, ∑ x:ι → σ, ∑ y:ι → σ,
       a x*b y*∏ i, (f i (x i) (z i)*g i (y i) (z i)*K i (z i)):= by
     refine sum_congr rfl (fun z _ => ?_)
     rw [sum_mul, sum_mul]
     simp only [mul_sum, sum_mul]
     refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
     simp only [prod_mul_distrib]
     ring
   _ = _:= by
     rw [sum_comm]
     refine sum_congr rfl (fun x _ => ?_)
     rw [sum_comm]
     refine sum_congr rfl (fun y _ => ?_)
     rw [← mul_sum, ← prod_sumT (fun i t => f i (x i) t*g i (y i) t*K i t)]
def boxMass {L:ℕ} (W:ℕ) (R:ℝ) (j:Fin L):ℝ :=
 ∑ n ∈ logBox R j, sqfreePhi W n
lemma sifted_box_mass {L W:ℕ} {R:ℝ} (hR:1 ≤ R) (j:Fin L) :
   (∑ s:Finset (sifted W R),
     (if subProd s ∈ logBox R j then 1 else 0)*subsetWt s) =
     boxMass W R j:= by
 simp only [ite_mul, one_mul, zero_mul]
 rw [← sum_filter]
 exact sum_sifted_subsets_eq W R (logBox R j) (logBox_subset hR j)
lemma coordinateDiagonal_box_int {ι:Type*} [DecidableEq ι]
   {W L:ℕ} {R:ℝ} (hR:1 ≤ R) (m:Option ι) (i:ι) (a b:Fin L) :
   (∑ s:Finset (sifted W R) × Finset (sifted W R),
     (if subProd s.1 ∈ logBox R a then 1 else 0) *
       (if subProd s.2 ∈ logBox R b then 1 else 0) *
       coordDiag (fun p:sifted W R => localWt p) m i s) =
     if some i = m then boxMass W R a*boxMass W R b
     else if a = b then boxMass W R a else 0:= by
 classical
 let T:= sifted W R
 let f:Finset T → ℝ:= fun s => if subProd s ∈ logBox R a then 1 else 0
 let g:Finset T → ℝ:= fun s => if subProd s ∈ logBox R b then 1 else 0
 change (∑ s:Finset T × Finset T, f s.1*g s.2 *
   coordDiag (fun p:T => localWt p) m i s) = _
 rw [sum_prod_type]
 by_cases hi:some i = m
 · simp only [coordDiag, if_pos hi]
   have hp:∀ s t:Finset T,
       f s*g t*(subsetWt s*subsetWt t) =
       (f s*subsetWt s)*(g t*subsetWt t):= fun _ _ => by ring
   change (∑ s:Finset T, ∑ t:Finset T,
     f s*g t*(subsetWt s*subsetWt t)) = _
   simp_rw [hp]
   rw [← Finset.sum_mul_sum, sifted_box_mass hR a, sifted_box_mass hR b]
 · simp only [coordDiag, if_neg hi]
   have hs:∀ s:Finset T,
        (∑ t:Finset T, f s*g t*(if s = t then subsetWt s else 0)) =
          f s*g s*subsetWt s:= by
     intro s
     rw [sum_eq_single s]
     · rw [if_pos rfl]
     · intro t _ ht
       rw [if_neg ht.symm, mul_zero]
     · simp
   change (∑ s:Finset T, ∑ t:Finset T,
     f s*g t*(if s = t then subsetWt s else 0)) = _
   simp_rw [hs]
   by_cases hab:a = b
   · subst b
     rw [if_pos rfl, ← sifted_box_mass hR a]
     refine sum_congr rfl (fun s _ => ?_)
     change (if subProd s ∈ logBox R a then (1:ℝ) else 0) *
         (if subProd s ∈ logBox R a then (1:ℝ) else 0)*subsetWt s =
       (if subProd s ∈ logBox R a then (1:ℝ) else 0)*subsetWt s
     split <;> simp
   · rw [if_neg hab]
     refine sum_eq_zero (fun s _ => ?_)
     by_cases ha:subProd s ∈ logBox R a
     · have hb:subProd s ∉ logBox R b:= fun hb =>
         disjoint_leftF.mp (logBox_disj hR hab) ha hb
       simp [f, g, ha, hb]
     · simp [f, g, ha]
def boxPoly {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) (m:Option ι) (x:Fin L → ℝ):ℝ :=
 ∑ a:ι → Fin L, ∑ b:ι → Fin L, c a*c b *
   ∏ i:ι, (if some i = m then x (a i)*x (b i) else if a i = b i then x (a i) else 0)
lemma diagonal_eq_boxMomentPoly {ι:Type*} [Fintype ι] [DecidableEq ι]
   {W L:ℕ} {R:ℝ} (hR:1 ≤ R) (c:(ι → Fin L) → ℝ) (m:Option ι) :
   (∑ z:sifted W R → Finset ι × Finset ι,
     (let z':= transposeSievePair z
      tupleBoxWt R c (fun i => subProd (z' i).1) *
      tupleBoxWt R c (fun i => subProd (z' i).2)) *
        ∏ p:sifted W R, sieveDiag (localWt p) m (z p)) =
     boxPoly c m (boxMass W R):= by
 rw [sum_sieveDiagonal_transpose (v:= fun z =>
   tupleBoxWt R c (fun i => subProd (z i).1) *
   tupleBoxWt R c (fun i => subProd (z i).2))]
 unfold tupleBoxWt boxPoly
 let T:= sifted W R
 rw [integrate_two_product_wts c c
   (fun _ j (s:Finset T × Finset T) => if subProd s.1 ∈ logBox R j then 1 else 0)
   (fun _ j (s:Finset T × Finset T) => if subProd s.2 ∈ logBox R j then 1 else 0)
   (fun i => coordDiag (fun p:T => localWt p) m i)]
 refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
 congr 1
 exact prod_congr rfl (fun i _ => coordinateDiagonal_box_int hR m i (a i) (b i))
lemma modEq_prod_iff {ι:Type*} [DecidableEq ι] (S:Finset ι) (q:ι → ℕ)
   (hcop:Set.Pairwise (S:Set ι) (fun i j => (q i).Coprime (q j))) (a b:ℕ) :
   a ≡ b [MOD ∏ i ∈ S, q i] ↔ ∀ i ∈ S, a ≡ b [MOD q i]:= by
 induction S using Finset.induction with
 | empty => simp [ModEq, Nat.mod_one]
 | insert i S hi ih =>
   have hsub:Set.Pairwise (S:Set ι) (fun i j => (q i).Coprime (q j)) :=
     hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert i S))
   have hcop':(q i).Coprime (∏ j ∈ S, q j) :=
     Nat.Coprime.prod_right (fun j hj => hcop (mem_insert_selfF i S)
       (mem_insert_of_memF hj) (by
         intro h
         exact hi (h ▸ hj)))
   rw [prod_insert hi, ← Nat.modEq_and_modEq_iff_modEq_mul hcop', ih hsub]
   simp
lemma exists_sieve_residue {W ν:ℕ} (hW:0 < W) (S:Finset ℕ)
   (hp:∀ p ∈ S, p.Prime) (hndvd:∀ p ∈ S, ¬ p ∣ W) (a:ℕ → ℕ) :
   ∃ z:ℕ, (∀ n, n ≡ z [MOD W*(∏ p ∈ S, p)] ↔
     n ≡ ν [MOD W] ∧ ∀ p ∈ S, p ∣ n+a p):= by
 classical
 let L:= insert 0 S
 let q:ℕ → ℕ:= fun p => if p = 0 then W else p
 let r:ℕ → ℕ:= fun p => if p = 0 then ν else p*(a p+1)-a p
 have hzero:0 ∉ S:= fun h => (hp 0 h).ne_zero rfl
 have hq:∀ p ∈ L, q p ≠ 0:= by
   intro p h
   rcases mem_insertF.mp h with (rfl | h)
   · simpa [q] using hW.ne'
   · have hp₀:= (hp p h).ne_zero
     simpa [q, hp₀] using hp₀
 have hcop:Set.Pairwise (L:Set ℕ) (fun p s => (q p).Coprime (q s)):= by
   intro p hpl s hsl hne
   rcases mem_insertF.mp hpl with (rfl | hps) <;>
     rcases mem_insertF.mp hsl with (rfl | hss)
   · exact (hne rfl).elim
   · simpa [q, (hp s hss).ne_zero] using ((hp s hss).coprime_iff_not_dvd.mpr (hndvd s hss)).symm
   · simpa [q, (hp p hps).ne_zero] using (hp p hps).coprime_iff_not_dvd.mpr (hndvd p hps)
   · simpa [q, (hp p hps).ne_zero, (hp s hss).ne_zero] using
       (Nat.coprime_primes (hp p hps) (hp s hss)).mpr hne
 let z:= Nat.chineseRemainderOfFinset r q L hq hcop
 refine ⟨z, fun n => ?_⟩
 have hprod:∏ p ∈ L, q p = W*(∏ p ∈ S, p):= by
   rw [show L = insert 0 S from rfl, prod_insert hzero]
   simp only [q, if_pos rfl]
   congr 1
   exact prod_congr rfl (fun p h => if_neg (hp p h).ne_zero)
 rw [← hprod, modEq_prod_iff L q hcop]
 have hpoint:(∀ p ∈ L, n ≡ (z:ℕ) [MOD q p]) ↔ ∀ p ∈ L, n ≡ r p [MOD q p] :=
   ⟨fun h p hp => (h p hp).trans (z.2 p hp), fun h p hp => (h p hp).trans (z.2 p hp).symm⟩
 rw [hpoint]
 have hroot:∀ p ∈ S, (n ≡ r p [MOD q p]) ↔ p ∣ n+a p:= by
   intro p hps
   have pp:= hp p hps
   have hle:a p ≤ p*(a p+1):= by
     have:= Nat.mul_le_mul_right (a p+1) pp.one_le
     omega
   have hdiv:p ∣ r p+a p:= by
     rw [show r p = p*(a p+1)-a p from if_neg pp.ne_zero, Nat.sub_add_cancel hle]
     exact dvd_mul_right _ _
   have hz:= modEq_zero_iff_dvd.mpr hdiv
   change (n ≡ r p [MOD if p = 0 then W else p]) ↔ _
   rw [if_neg pp.ne_zero, ← modEq_zero_iff_dvd]
   exact ⟨fun h => (h.add_right _).trans hz,
     fun h => ModEq.add_right_cancel' _ (h.trans hz.symm)⟩
 constructor
 · intro h
   refine ⟨?_, fun p hp => (hroot p hp).mp (h p (mem_insert_of_memF hp))⟩
   simpa [q, r] using h 0 (mem_insert_selfF _ _)
 · rintro ⟨hn, hs⟩ p hp
   rcases mem_insertF.mp hp with (rfl | hp)
   · simpa [q, r] using hn
   · exact (hroot p hp).mpr (hs p hp)
lemma sieve_residue_shift_coprime {W ν:ℕ} (S:Finset ℕ)
   (hp:∀ p ∈ S, p.Prime) (hn:∀ p ∈ S, ¬ p ∣ W) (a:ℕ → ℕ)
   {z c:ℕ} (hz:z ≡ ν [MOD W] ∧ ∀ p ∈ S, p ∣ z+a p)
   (hc:(ν+c).Coprime W)
   (hsep:∀ p ∈ S, a p % p ≠ c % p) :
   (z+c).Coprime (W*∏ p ∈ S, p):= by
 apply (Nat.coprime_mul_iff_right).mpr
 constructor
 · by_contra h
   obtain ⟨p, hpp, hdc, hdW⟩:= Nat.Prime.not_coprime_iff_dvd.mp h
   have hmod:= ((hz.1.of_dvd hdW).add_right c).symm.trans (modEq_zero_iff_dvd.mpr hdc)
   exact hpp.not_dvd_one (Nat.dvd_gcd (modEq_zero_iff_dvd.mp hmod) hdW |>.trans (by rw [hc.gcd_eq_one]))
 · apply Nat.Coprime.prod_right
   intro p hpS
   rw [Nat.coprime_comm, (hp p hpS).coprime_iff_not_dvd]
   intro hdc
   have h₁:= modEq_zero_iff_dvd.mpr (hz.2 p hpS)
   have h₂:= modEq_zero_iff_dvd.mpr hdc
   exact hsep p hpS (ModEq.add_left_cancel' z (h₁.trans h₂.symm))
lemma thetaAP_interval {x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y)
   (q a c:ℕ) :
   (∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]), primeLog (n+c)) =
     thetaAP (y+c) q (a+c)-thetaAP (x+c) q (a+c):= by
 classical
 let P:ℕ → Prop:= fun p => p.Prime ∧ p ≡ a+c [MOD q]
 let I:= (IocF (⌊x⌋₊+c) (⌊y⌋₊+c)).filter P
 let S:= ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])).filter
   (fun n => (n+c).Prime)
 have he:(∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]), primeLog (n+c)) =
     ∑ n ∈ S, realLog ((n+c:ℕ):ℝ):= by simp only [S, sum_filter, primeLog]
 rw [he]
 have hbij:(∑ n ∈ S, realLog ((n+c:ℕ):ℝ)) = ∑ p ∈ I, realLog p:= by
   refine sum_nbij' (fun n => n+c) (fun p => p-c) ?_ ?_ ?_ ?_ ?_
   · intro n hn
     rcases mem_filter.mp hn with ⟨hn, hprime⟩
     rcases mem_filter.mp hn with ⟨hn, ha⟩
     rcases memIocF.mp hn with ⟨hl, hu⟩
     exact mem_filter.mpr ⟨memIocF.mpr ⟨by omega, by omega⟩,
       hprime, ha.add_right c⟩
   · intro p hp
     obtain ⟨hi, hprime, ha⟩:= mem_filter.mp hp
     obtain ⟨hl, hu⟩:= memIocF.mp hi
     have hpc:p-c+c = p:= by omega
     have hmod:p-c ≡ a [MOD q]:= ModEq.add_right_cancel' c (hpc.symm ▸ ha)
     exact mem_filter.mpr ⟨mem_filter.mpr
       ⟨memIocF.mpr ⟨by omega, by omega⟩, hmod⟩, hpc.symm ▸ hprime⟩
   · intro n _
     omega
   · intro p hp
     have hl:= (memIocF.mp (mem_filter.mp hp).1).1
     omega
   · intro _ _
     rfl
 rw [hbij, thetaAP, thetaAP, Nat.floor_add_natCast hx,
   Nat.floor_add_natCast (hx.trans hxy)]
 let B:= (rangeF (⌊x⌋₊+c+1)).filter P
 let A:= (rangeF (⌊y⌋₊+c+1)).filter P
 change _ = (∑ p ∈ A, realLog p)-∑ p ∈ B, realLog p
 have huu:= floor_mono hxy
 have hu:B ∪ I = A:= by
   ext n
   simp only [B, I, A, mem_unionF, mem_filter, mem_rangeF, memIocF]
   constructor
   · rintro (⟨hl, hp⟩ | ⟨⟨_, hr⟩, hp⟩)
     · exact ⟨by omega, hp⟩
     · exact ⟨by omega, hp⟩
   · rintro ⟨hh, hp⟩
     by_cases h:n ≤ ⌊x⌋₊+c
     · exact Or.inl ⟨by omega, hp⟩
     · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
 have hd:Disjoint B I:= by
   apply disjoint_leftF.mpr
   intro p hp hp'
   have hl:= mem_rangeF.mp (mem_filter.mp hp).1
   have hr:= (memIocF.mp (mem_filter.mp hp').1).1
   omega
 rw [← hu, sum_union hd, add_sub_cancel_left]
lemma primeResidueInterval_error {x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y)
   {q a c:ℕ} (hq:0 < q) (ha:(a+c).Coprime q) :
   |(∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]), primeLog (n+c)) -
     (y-x)/(q.totient:ℝ)| ≤
     worstErr (y+c) q+worstErr (x+c) q:= by
 rw [thetaAP_interval hx hxy]
 have he:thetaAP (y+c) q (a+c)-thetaAP (x+c) q (a+c) -
     (y-x)/(q.totient:ℝ) =
   (thetaAP (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) -
   (thetaAP (x+c) q (a+c)-(x+c)/(q.totient:ℝ)):= by
   rw [sub_div, add_div, add_div]
   ring
 rw [he]
 have htri:= abs_sub_le
   (thetaAP (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) 0
   (thetaAP (x+c) q (a+c)-(x+c)/(q.totient:ℝ))
 simp only [sub_zero, zero_sub, abs_neg] at htri
 exact htri.trans (add_le_add (apError_le_worst hq ha) (apError_le_worst hq ha))
lemma card_le_one_cases {ι:Type*} [DecidableEq ι] {s:Finset ι} (h:s.card ≤ 1) :
   s = ∅ ∨ ∃ i, s = {i}:= by
 rcases s.eq_empty_or_nonempty with he | ⟨i, hi⟩
 · exact Or.inl he
 · exact Or.inr ⟨i, Finset.Subset.antisymm (fun j hj => mem_singletonF.mpr
     (card_le_one.mp h j hj i hi)) (Finset.singleton_subset_iff.mpr hi)⟩
def sieveCoeff {ι:Type*} [DecidableEq ι]
   (p:ℝ) (r d:Finset ι):ℝ :=
 if r.card ≤ 1 ∧ d ⊆ r then ((p-1)⁻¹)^r.card*(-p)^d.card else 0
def pairMean {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (d e:Finset ι):ℝ :=
 if d ∪ e = ∅ then 1
 else if (d ∪ e).card = 1 ∧ sieveMask m (d ∪ e) = d ∪ e
   then (m.elim p (fun _ => p-1))⁻¹ else 0
lemma localSieveCoeff_empty {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (f:Finset ι → ℝ) :
   (∑ d:Finset ι, sieveCoeff p ∅ d*f d) = f ∅:= by
 rw [sum_eq_single ∅]
 · simp [sieveCoeff]
 · intro d _ hd
   have hn:¬d ⊆ ∅:= fun h => hd (Finset.subset_empty.mp h)
   simp [sieveCoeff, hn]
 · simp
lemma localSieveCoeff_singleton {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (i:ι) (f:Finset ι → ℝ) :
   (∑ d:Finset ι, sieveCoeff p {i} d*f d) = (p-1)⁻¹*(f ∅-p*f {i}):= by
 classical
 rw [← sum_subset (s₁:= (univF.filter (fun d:Finset ι => d ⊆ {i})))
   (filter_subset _ _)]
 · have he:(univF.filter (fun d:Finset ι => d ⊆ {i})) = {∅, {i}}:= by
     ext d
     simp only [mem_filter, mem_univF, true_and, mem_insertF, mem_singletonF]
     constructor
     · intro hd
       by_cases hi:i ∈ d
       · exact Or.inr (Finset.Subset.antisymm hd (Finset.singleton_subset_iff.mpr hi))
       · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr
           (fun j hj => hi ((mem_singletonF.mp (hd hj)) ▸ hj)))
     · rintro (rfl | rfl) <;> simp
   rw [he, sum_insert (by simp), Finset.sum_singleton]
   simp [sieveCoeff]
   ring
 · intro d _ hd
   have hn:¬ d ⊆ {i}:= fun h => hd (mem_filter.mpr ⟨mem_univF _, h⟩)
   simp [sieveCoeff, hn]
lemma sieveMask_singleton {ι:Type*} [DecidableEq ι] (m:Option ι) (i:ι) :
   sieveMask m {i} = if some i = m then ∅ else {i}:= by
 by_cases h:some i = m
 · subst m
   simp [sieveMask]
 · cases m with
   | none => simp [sieveMask]
   | some j =>
     rw [if_neg h]
     ext a
     have hij:i ≠ j:= fun he => h (congrArg some he)
     simp [sieveMask, mem_eraseF, mem_singletonF, and_iff_right_of_imp
       (fun ha:a = i => ha ▸ hij)]
lemma pairMean_empty {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) :
   pairMean p m (∅:Finset ι) ∅ = 1:= by simp [pairMean]
lemma pairMean_union_singleton {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {d e:Finset ι} {i:ι} (h:d ∪ e = {i}) :
   pairMean p m d e = if some i = m then 0 else (m.elim p (fun _ => p-1))⁻¹:= by
 unfold pairMean
 rw [h, sieveMask_singleton]
 by_cases hi:some i = m <;> simp [hi]
lemma pairMean_two {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {i j:ι} (hij:i ≠ j) :
   pairMean p m {i} {j} = 0:= by
 have htwo:({i} ∪ {j}:Finset ι).card = 2:= by
   rw [Finset.singleton_union, Finset.card_insert_of_notMem (by simpa using hij)]
   simp
 have he:({i} ∪ {j}:Finset ι) ≠ ∅:= fun h => by simp [h] at htwo
 unfold pairMean
 rw [if_neg he, if_neg (fun h => by have:= h.1; omega)]
lemma local_kernel_as_coeff_sum {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (m:Option ι) (a b:Finset ι) :
   (∑ d:Finset ι, ∑ e:Finset ι, sieveCoeff p a d*sieveCoeff p b e *
     pairMean p m d e) = sieveKernel p m (a, b):= by
 classical
 by_cases ha:a.card ≤ 1
 · by_cases hb:b.card ≤ 1
   · let q:= m.elim p (fun _ => p-1)
     let M:= pairMean p m
     let C:= sieveCoeff (ι:= ι) p
     have hsum:(∑ d:Finset ι, ∑ e:Finset ι, C a d*C b e*M d e) =
         ∑ d:Finset ι, C a d*(∑ e:Finset ι, C b e*M d e):= by
       refine sum_congr rfl (fun d _ => ?_)
       simp only [mul_sum, mul_assoc]
     change (∑ d:Finset ι, ∑ e:Finset ι, C a d*C b e*M d e) = _
     rw [hsum]
     rcases card_le_one_cases ha with (rfl | ⟨i, rfl⟩) <;>
       rcases card_le_one_cases hb with (rfl | ⟨j, rfl⟩)
     · cases m <;> simp [C, M, localSieveCoeff_empty, pairMean_empty, sieveKernel, sieveMask]
     · dsimp only [C, M]
       rw [localSieveCoeff_empty, localSieveCoeff_singleton, pairMean_empty,
         pairMean_union_singleton p m (by simp:(∅:Finset ι) ∪ {j} = {j})]
       by_cases h:some j = m <;>
         simp [sieveKernel, sieveMask_singleton, h, show sieveMask m (∅:Finset ι) = ∅ by cases m <;> simp [sieveMask],
           div_eq_mul_inv] <;> ring_nf <;> simp
     · dsimp only [C, M]
       rw [localSieveCoeff_singleton]
       simp_rw [localSieveCoeff_empty]
       rw [pairMean_empty, pairMean_union_singleton p m (by simp:({i}:Finset ι) ∪ ∅ = {i})]
       by_cases h:some i = m <;>
         simp [sieveKernel, sieveMask_singleton, h, show sieveMask m (∅:Finset ι) = ∅ by cases m <;> simp [sieveMask],
           div_eq_mul_inv] <;> ring_nf <;> simp
     · dsimp only [C, M]
       rw [localSieveCoeff_singleton]
       simp_rw [localSieveCoeff_singleton]
       rw [pairMean_empty,
         pairMean_union_singleton p m (by simp:(∅:Finset ι) ∪ {j} = {j}),
         pairMean_union_singleton p m (by simp:({i}:Finset ι) ∪ ∅ = {i})]
       by_cases hij:i = j
       · subst j
         rw [pairMean_union_singleton p m (by simp:({i}:Finset ι) ∪ {i} = {i})]
         by_cases hi:some i = m <;>
           simp [sieveKernel, sieveMask_singleton, hi, div_eq_mul_inv, pow_succ] <;> ring
       · rw [pairMean_two p m hij]
         by_cases hi:some i = m <;> by_cases hj:some j = m
         · exact (hij (Option.some.inj (hi.trans hj.symm))).elim
         all_goals simp [sieveKernel, sieveMask_singleton, hi, hj, Ne.symm hij, Finset.inter_singleton,
           div_eq_mul_inv, pow_succ] <;> ring
   · simp [sieveCoeff, sieveKernel, hb]
 · simp [sieveCoeff, sieveKernel, ha]
def expandedWt {β ι:Type*} [Fintype β] [DecidableEq β]
   [Fintype ι] [DecidableEq ι] (p:β → ℝ) (y:(β → Finset ι) → ℝ)
   (d:β → Finset ι):ℝ :=
 ∑ r:β → Finset ι, y r*∏ j:β, sieveCoeff (p j) (r j) (d j)
def sievePairEquiv (β ι:Type*) :
   ((β → Finset ι) × (β → Finset ι)) ≃ (β → Finset ι × Finset ι) where
 toFun d j:= (d.1 j, d.2 j)
 invFun z:= (fun j => (z j).1, fun j => (z j).2)
 left_inv d:= Prod.ext rfl rfl
 right_inv z:= funext (fun _ => Prod.eta _)
lemma expanded_modelMoment_eq_kernel {β ι:Type*} [Fintype β] [DecidableEq β]
   [Fintype ι] [DecidableEq ι] (p:β → ℝ) (y:(β → Finset ι) → ℝ) (m:Option ι) :
   (∑ d:β → Finset ι, ∑ e:β → Finset ι,
     expandedWt p y d*expandedWt p y e *
       ∏ j:β, pairMean (p j) m (d j) (e j)) =
     ∑ a:β → Finset ι × Finset ι, y (fun j => (a j).1)*y (fun j => (a j).2) *
       ∏ j:β, sieveKernel (p j) m (a j):= by
 classical
 rw [← Fintype.sum_prod_type' (fun (d e:β → Finset ι) =>
   expandedWt p y d*expandedWt p y e *
     ∏ j:β, pairMean (p j) m (d j) (e j))]
 calc
   (∑ d:(β → Finset ι) × (β → Finset ι), expandedWt p y d.1 *
     expandedWt p y d.2*∏ j:β, pairMean (p j) m (d.1 j) (d.2 j)) =
       ∑ z:β → Finset ι × Finset ι,
         expandedWt p y (fun j => (z j).1)*expandedWt p y (fun j => (z j).2) *
           ∏ j:β, pairMean (p j) m (z j).1 (z j).2:= by
     exact sum_equivT (sievePairEquiv β ι) _ _ (fun _ => rfl)
   _ = ∑ r:β → Finset ι, ∑ s:β → Finset ι, y r*y s *
       ∏ j:β, sieveKernel (p j) m (r j, s j):= by
     unfold expandedWt
     rw [integrate_two_product_wts y y
       (fun j r (z:Finset ι × Finset ι) => sieveCoeff (p j) r z.1)
       (fun j s (z:Finset ι × Finset ι) => sieveCoeff (p j) s z.2)
       (fun j z => pairMean (p j) m z.1 z.2)]
     refine sum_congr rfl (fun r _ => sum_congr rfl (fun s _ => ?_))
     congr 1
     refine prod_congr rfl (fun j _ => ?_)
     rw [sum_prod_type]
     exact local_kernel_as_coeff_sum (p j) m (r j) (s j)
   _ = _:= by
     rw [← Fintype.sum_prod_type' (fun (r s:β → Finset ι) =>
       y r*y s*∏ j:β, sieveKernel (p j) m (r j, s j))]
     exact sum_equivT (sievePairEquiv β ι) _ _ (fun _ => rfl)
def transposeSieveSets {β ι:Type*} [Fintype β] [DecidableEq ι]
   (a:β → Finset ι) (i:ι):Finset β :=
 univF.filter (fun p => i ∈ a p)
def selPrimes {T:Finset ℕ} {ι:Type*} [DecidableEq ι]
   (a:T → Finset ι):Finset T :=
 univF.filter (fun p => a p ≠ ∅)
lemma subsetProd_mono {T:Finset ℕ}
   (hT:∀ p ∈ T, 0 < p) {s t:Finset T} (hst:s ⊆ t) :
   subProd s ≤ subProd t :=
 Finset.prod_le_prod_of_subset_of_one_le' hst (fun p _ _ => hT p p.2)
lemma selPrimes_le_product {ι:Type*} [Fintype ι] [DecidableEq ι]
   {T:Finset ℕ} (hT:∀ p ∈ T, 0 < p) (a:T → Finset ι) :
   subProd (selPrimes a) ≤
     ∏ i:ι, subProd (transposeSieveSets a i):= by
 classical
 unfold subProd selPrimes transposeSieveSets
 simp only [prod_filter]
 rw [Finset.prod_comm]
 refine Finset.prod_le_prod' (fun p _ => ?_)
 rw [← prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, prod_const]
 by_cases h:a p = ∅
 · simp [h]
 · rw [if_pos h]
   have hc:1 ≤ (a p).card:= Finset.card_pos.mpr (nonempty_iff_ne_emptyF.mpr h)
   exact (pow_one (p:ℕ)).symm.trans_le
     (Nat.pow_le_pow_right (hT p p.2) hc)
def boxArrayWt {T:Finset ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
   {L:ℕ} (R:ℝ) (c:(ι → Fin L) → ℝ) (a:T → Finset ι):ℝ :=
 tupleBoxWt R c (fun i => subProd (transposeSieveSets a i))
lemma boxArrayWt_support {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 0 < p) {L:ℕ} (hL:0 < L) {R:ℝ} (hR:1 ≤ R)
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0)
   {r:T → Finset ι} (hr:boxArrayWt R c r ≠ 0) :
   (subProd (selPrimes r):ℝ) ≤ R:= by
 by_contra! h
 apply hr
 unfold boxArrayWt
 apply tupleBoxWt_support hL hR c hc
 apply h.trans_le
 rw [← cast_prod]
 exact_mod_cast selPrimes_le_product hT r
lemma expandedSieveWt_support {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 0 < p) (y:(T → Finset ι) → ℝ) (R:ℝ)
   (hy:∀ r, y r ≠ 0 → (subProd (selPrimes r):ℝ) ≤ R)
   {d:T → Finset ι} (hd:expandedWt (fun p:T => (p:ℕ)) y d ≠ 0) :
   (∀ p, (d p).card ≤ 1) ∧ (subProd (selPrimes d):ℝ) ≤ R:= by
 classical
 obtain ⟨r, hr⟩:∃ r:T → Finset ι, y r*∏ p:T,
     sieveCoeff (p:ℕ) (r p) (d p) ≠ 0:= by
   by_contra! hh
   exact hd (sum_eq_zero (fun r _ => hh r))
 have hr₁:∀ p:T, (r p).card ≤ 1 ∧ d p ⊆ r p:= by
   intro p
   by_contra h
   have hzero:sieveCoeff (p:ℕ) (r p) (d p) = 0:= if_neg h
   exact hr (by rw [prod_eq_zero (mem_univF p) hzero, mul_zero])
 have hr₂:y r ≠ 0:= fun h => hr (by rw [h, zero_mul])
 have hsub:selPrimes d ⊆ selPrimes r:= by
   intro p hp
   have hd':= (mem_filter.mp hp).2
   apply mem_filter.mpr
   refine ⟨mem_univF _, fun he => ?_⟩
   exact hd' (Finset.subset_empty.mp (he ▸ (hr₁ p).2))
 exact ⟨fun p => (card_le_cardF (hr₁ p).2).trans (hr₁ p).1,
   (cast_le.mpr (subsetProd_mono hT hsub)).trans (hy r hr₂)⟩
def boxScale (W L:ℕ) (R:ℝ):ℝ :=
 ((W.totient:ℝ)/(W:ℝ))*realLog R/(L:ℝ)
lemma boxScale_pos {W L:ℕ} (hW:0 < W) (hL:0 < L) {R:ℝ} (hR:1 < R) :
   0 < boxScale W L R :=
 div_pos (mul_pos (div_pos (cast_posN.mpr (totient_pos.mpr hW)) (cast_posN.mpr hW))
   (log_posR hR)) (cast_posN.mpr hL)
lemma tendsto_boxScale_atTop {W L:ℕ} (hW:0 < W) (hL:0 < L) :
   Tendsto (boxScale W L) atTop atTop:= by
 have hρ:(0:ℝ) < W.totient/(W:ℝ) :=
   div_pos (cast_posN.mpr (totient_pos.mpr hW)) (cast_posN.mpr hW)
 have ht:= tendsto_log_atTop.const_mul_atTop hρ
 exact ht.atTop_div_const (cast_posN.mpr hL)
lemma tendsto_boxMass_div_scale {W L:ℕ} (hW:0 < W) (j:Fin L) :
   Tendsto (fun R:ℝ => boxMass W R j/boxScale W L R) atTop (𝓝 1):= by
 obtain ⟨C, _, hC⟩:= logBox_mass_asymp hW
 have hL:0 < L:= Nat.zero_lt_of_lt j.isLt
 have habs:∀ᶠ R:ℝ in atTop, |boxMass W R j-boxScale W L R| ≤ C:= by
   filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
   exact hC R hR j
 have ht:Tendsto (fun R:ℝ =>
     (boxMass W R j-boxScale W L R)/boxScale W L R) atTop (𝓝 0) :=
   tendsto_bdd_div_atTop_nhds_zero
     (habs.mono (fun t h => (abs_le.mp h).1))
     (habs.mono (fun t h => (abs_le.mp h).2))
     (tendsto_boxScale_atTop hW hL)
 have ht':= ht.add (tendsto_const_nhds (x:= (1:ℝ)) (f:= (atTop:Filter ℝ)))
 have he:(fun R:ℝ => (boxMass W R j-boxScale W L R)/boxScale W L R+1)
     =ᶠ[atTop] (fun R:ℝ => boxMass W R j/boxScale W L R):= by
   filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
   rw [sub_div, div_self (boxScale_pos hW hL hR).ne', sub_add_cancel]
 simpa only [zero_add] using ht'.congr' he
def sieveDegree {ι:Type*} [Fintype ι] (m:Option ι):ℕ :=
 Fintype.card ι+m.elim 0 (fun _ => 1)
lemma boxMomentPoly_scale {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) (m:Option ι) (u:ℝ) (x:Fin L → ℝ) :
   boxPoly c m (fun j => u*x j) =
     u^sieveDegree m*boxPoly c m x:= by
 classical
 have hprod:(∏ i:ι, u*(if some i = m then u else 1)) = u^sieveDegree m:= by
   rw [prod_mul_distrib, prod_const, card_univ]
   cases m with
   | none => simp [sieveDegree]
   | some j =>
     rw [show (∏ i:ι, if some i = some j then u else 1) = u by
       rw [Finset.prod_eq_single j]
       · simp
       · intro i _ h
         simp [h]
       · simp]
     simp [sieveDegree, pow_succ]
 unfold boxPoly
 simp only [mul_sum]
 refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
 have hpoint:∀ i:ι,
     (if some i = m then (u*x (a i))*(u*x (b i))
       else if a i = b i then u*x (a i) else 0) =
     (u*(if some i = m then u else 1)) *
       (if some i = m then x (a i)*x (b i) else if a i = b i then x (a i) else 0):= by
   intro i
   by_cases hi:some i = m
   · simp only [hi, if_true]
     ring
   · by_cases hab:a i = b i <;> simp [hi, hab]
 simp only [hpoint, prod_mul_distrib, hprod]
 ring
lemma tendsto_normalized_boxMoment {ι:Type*} [Fintype ι] [DecidableEq ι]
   {W L:ℕ} (hW:0 < W) (c:(ι → Fin L) → ℝ) (m:Option ι) :
   Tendsto (fun R:ℝ => boxPoly c m (fun j => boxMass W R j/boxScale W L R))
     atTop (𝓝 (boxPoly c m (fun _ => 1))):= by
 unfold boxPoly
 apply tendsto_finsetSum _ (fun a _ => ?_)
 apply tendsto_finsetSum _ (fun b _ => ?_)
 apply Tendsto.const_mul
 apply tendsto_finsetProd _ (fun i _ => ?_)
 have h₁:= tendsto_boxMass_div_scale hW (a i)
 have h₂:= tendsto_boxMass_div_scale hW (b i)
 by_cases hi:some i = m
 · simpa only [hi, if_true] using h₁.mul h₂
 · by_cases hab:a i = b i
   · simpa only [hi, if_false, hab, if_true] using h₁
   · simpa only [hi, if_false, hab] using
       (tendsto_const_nhds (x:= (0:ℝ)) (f:= (atTop:Filter ℝ)))
lemma boxMomentPoly_one_none {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) :
   boxPoly c (none:Option ι) (fun _ => 1) = ∑ a:ι → Fin L, (c a)^2:= by
 classical
 unfold boxPoly
 simp only [Option.some_ne_none, if_false]
 refine sum_congr rfl (fun a _ => ?_)
 rw [sum_eq_single a]
 · simp [pow_two]
 · intro b _ hb
   have hne:¬ ∀ i, a i = b i:= fun h => hb (funext h).symm
   obtain ⟨i, hi⟩:= not_forall.mp hne
   rw [prod_eq_zero (mem_univF i) (if_neg hi), mul_zero]
 · simp
lemma sum_agree_off_coordinate {ι σ:Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
   (a:ι → σ) (m:ι) (c:(ι → σ) → ℝ) :
   (∑ b ∈ (univF:Finset (ι → σ)).filter (fun b => ∀ i, i ≠ m → a i = b i), c b) =
     ∑ j:σ, c (update a m j):= by
 classical
 refine sum_nbij' (fun b:ι → σ => b m) (update a m) ?_ ?_ ?_ ?_ ?_
 · simp
 · intro j _
   exact mem_filter.mpr ⟨mem_univF _, fun i hi => (update_of_ne hi j a).symm⟩
 · intro b hb
   funext i
   by_cases hi:i = m
   · subst i
     simp
   · rw [update_of_ne hi]
     exact (mem_filter.mp hb).2 i hi
 · simp
 · intro b hb
   congr
   funext i
   by_cases hi:i = m
   · subst i
     simp
   · rw [update_of_ne hi]
     exact ((mem_filter.mp hb).2 i hi).symm
lemma boxMomentPoly_one_some {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) (m:ι) (j₀:Fin L) :
   boxPoly c (some m) (fun _ => 1) =
     ∑ a ∈ (univF:Finset (ι → Fin L)).filter (fun a => a m = j₀),
       (∑ j:Fin L, c (update a m j))^2:= by
 classical
 unfold boxPoly
 have hprod (a b:ι → Fin L) :
     (∏ i:ι, (if some i = some m then (1:ℝ)*1 else if a i = b i then 1 else 0)) =
       if ∀ i, i ≠ m → a i = b i then 1 else 0:= by
   by_cases h:∀ i, i ≠ m → a i = b i
   · rw [if_pos h]
     apply Finset.prod_eq_one
     intro i _
     by_cases hi:i = m
     · simp [hi]
     · simp [hi, h i hi]
   · rw [if_neg h]
     obtain ⟨i, hh⟩:= not_forall.mp h
     have hi:i ≠ m:= fun he => hh (fun hn => (hn he).elim)
     have hab:a i ≠ b i:= fun he => hh (fun _ => he)
     exact prod_eq_zero (mem_univF i) (by simp [hi, hab])
 change (∑ a:ι → Fin L, ∑ b:ι → Fin L, c a*c b *
   ∏ i:ι, (if some i = some m then (1:ℝ)*1 else if a i = b i then 1 else 0)) = _
 simp_rw [hprod, mul_assoc, ← mul_sum]
 have hinner (a:ι → Fin L) :
     (∑ b:ι → Fin L, c b*(if ∀ i, i ≠ m → a i = b i then 1 else 0)) =
       ∑ j:Fin L, c (update a m j):= by
   simp only [mul_ite, mul_one, mul_zero]
   rw [← sum_filter]
   exact sum_agree_off_coordinate a m c
 simp_rw [hinner]
 let U:= (univF:Finset (ι → Fin L)).filter (fun a => a m = j₀)
 let e:(ι → Fin L) ≃ U × Fin L :=
   { toFun:= fun a => (⟨update a m j₀, by simp [U]⟩, a m)
     invFun:= fun af => update af.1 m af.2
     left_inv:= fun a => by
       funext i
       by_cases hi:i = m <;> simp [hi, update_of_ne]
     right_inv:= fun af => by
       apply Prod.ext
       · apply Subtype.ext
         funext i
         have ha:(af.1:ι → Fin L) m = j₀:= (mem_filter.mp af.1.2).2
         by_cases hi:i = m <;> simp [hi, ha, update_of_ne]
       · simp }
 have heq:(∑ a:ι → Fin L, c a*∑ j:Fin L, c (update a m j)) =
     ∑ af:U × Fin L, c (update af.1 m af.2) *
       ∑ j:Fin L, c (update af.1 m j):= by
   apply sum_equivT e
   intro a
   change c a*(∑ j:Fin L, c (update a m j)) =
     c (update (update a m j₀) m (a m)) *
       ∑ j:Fin L, c (update (update a m j₀) m j)
   simp [Function.update_idem]
 rw [heq, sum_prod_type]
 change _ = ∑ a ∈ U, _
 rw [Finset.sum_subtype U (fun _ => Iff.rfl)]
 refine sum_congr rfl (fun a _ => ?_)
 change (∑ y:Fin L, c (update (a:ι → Fin L) m y) *
   ∑ j:Fin L, c (update (a:ι → Fin L) m j)) = _
 rw [← sum_mul, pow_two]
lemma localSieveCoeff_sum_abs_le {ι:Type*} [Fintype ι] [DecidableEq ι]
   {p:ℝ} (hp:2 ≤ p) (d:Finset ι) :
   (∑ r:Finset ι, |sieveCoeff p r d|) ≤ (1+(p-1)⁻¹)^Fintype.card ι:= by
 classical
 let w:= (p-1)⁻¹
 have hw:0 ≤ w:= inv_nonneg.mpr (by linarith)
 by_cases hd:d.card ≤ 1
 · rcases card_le_one_cases hd with (rfl | ⟨i, rfl⟩)
   · rw [← sum_pow_card_finset w]
     refine sum_le_sum (fun r _ => ?_)
     unfold sieveCoeff
     split
     · rw [Finset.card_empty, pow_zero, mul_one, abs_of_nonneg (pow_nonneg hw _)]
     · rw [abs_zero]
       exact pow_nonneg hw _
   · rw [sum_eq_single ({i}:Finset ι)]
     · have he:w*p = 1+w:= by
         unfold w
         field_simp [show p-1 ≠ 0 by linarith]
         ring
       simp only [sieveCoeff, Finset.card_singleton, le_refl, Finset.Subset.rfl, and_self,
         if_true, pow_one, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ (p-1)⁻¹ from hw), abs_of_nonneg (show 0 ≤ p by linarith)]
       change w*p ≤ (1+w)^Fintype.card ι
       rw [he]
       apply le_self_pow₀ (by linarith)
       exact Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨i⟩)
     · intro r _ hr
       have h:¬ (r.card ≤ 1 ∧ ({i}:Finset ι) ⊆ r):= by
         rintro ⟨hc, hsub⟩
         exact hr (Finset.eq_of_subset_of_card_le hsub (by simpa using hc)).symm
       rw [sieveCoeff, if_neg h, abs_zero]
     · simp
 · have hz:∀ r:Finset ι, sieveCoeff p r d = 0:= by
     intro r
     unfold sieveCoeff
     rw [if_neg (fun h => hd ((card_le_cardF h.2).trans h.1))]
   simp only [hz, abs_zero, Finset.sum_const_zero]
   exact pow_nonneg (by linarith) _
lemma expandedSieveWt_abs_le {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 2 ≤ p) (y:(T → Finset ι) → ℝ) {C:ℝ} (hC:0 ≤ C)
   (hy:∀ r, |y r| ≤ C) (d:T → Finset ι) :
   |expandedWt (fun p:T => (p:ℕ)) y d| ≤
     C*(∏ p:T, (1+localWt p))^Fintype.card ι:= by
 classical
 unfold expandedWt
 calc
     _ ≤ ∑ r:T → Finset ι, |y r*∏ p:T, sieveCoeff (p:ℕ) (r p) (d p)| :=
       abs_sum_le_sum_abs _ _
     _ ≤ ∑ r:T → Finset ι, C*∏ p:T, |sieveCoeff (p:ℕ) (r p) (d p)|:= by
       refine sum_le_sum (fun r _ => ?_)
       rw [abs_mul, Finset.abs_prod]
       exact mulRight_le (hy r) (prod_nonneg (fun _ _ => abs_nonneg _))
     _ = C*∏ p:T, (∑ a:Finset ι, |sieveCoeff (p:ℕ) a (d p)|):= by
       rw [← mul_sum, ← prod_sumT (fun (p:T) (r:Finset ι) =>
         |sieveCoeff (p:ℕ) r (d p)|)]
     _ ≤ _:= by
       rw [← prod_pow]
       apply mulLeft_le _ hC
       refine prod_le_prod (fun p _ => sum_nonneg (fun _ _ => abs_nonneg _)) (fun p _ => ?_)
       exact localSieveCoeff_sum_abs_le (by exact_mod_cast hT p p.2) (d p)
lemma selPrimes_union_value_le {T:Finset ℕ} (hT:∀ p ∈ T, 0 < p)
   (s t:Finset T) :
   subProd (s ∪ t) ≤ subProd s*subProd t:= by
 classical
 have he:= Finset.prod_union_inter (s₁:= s) (s₂:= t) (f:= fun p:T => (p:ℕ))
 change subProd (s ∪ t)*subProd (s ∩ t) =
   subProd s*subProd t at he
 rw [← he]
 exact Nat.le_mul_of_pos_right _ (prod_pos (fun p _ => hT p p.2))
lemma count_supported_sels {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 2 ≤ p) {R:ℝ} (hR:0 ≤ R) (S:Finset (T → Finset ι))
   (hS:∀ d ∈ S, (∀ p, (d p).card ≤ 1) ∧ (subProd (selPrimes d):ℝ) ≤ R) :
   (S.card:ℝ) ≤ R*(∏ p:T, (1+localWt p))^Fintype.card ι:= by
 classical
 let g:T → Finset ι → ℝ:= fun p d => (localWt p)^d.card
 have hlocal:∀ p:T, 0 ≤ localWt p:= by
   intro p
   have h:(2:ℝ) ≤ (p:ℕ):= by exact_mod_cast hT p p.2
   exact inv_nonneg.mpr (by linarith)
 calc
   _ = ∑ _d ∈ S, (1:ℝ):= by simp
   _ ≤ ∑ d ∈ S, R*∏ p:T, g p (d p):= by
     refine sum_le_sum (fun d hd => ?_)
     obtain ⟨hvalid, hR'⟩:= hS d hd
     have hpos:(0:ℝ) < subProd (selPrimes d):= by exact cast_posN.mpr (prod_pos (fun p _ => by have:= hT p p.2; omega))
     have hprod:((subProd (selPrimes d):ℕ):ℝ)⁻¹ ≤ ∏ p:T, g p (d p):= by
       rw [subProd, cast_prod, ← prod_inv_distrib, selPrimes, prod_filter]
       refine prod_le_prod (fun p _ => by split <;> positivity) (fun p _ => ?_)
       by_cases hp:d p = ∅
       · simp [hp, g]
       · have hc:(d p).card = 1:= le_antisymm (hvalid p)
           (Finset.card_pos.mpr (nonempty_iff_ne_emptyF.mpr hp))
         simp only [if_pos hp, g, hc, pow_one]
         have h:(2:ℝ) ≤ (p:ℕ):= by exact_mod_cast hT p p.2
         exact inv_anti₀ (by linarith) (by linarith)
     calc
       1 = (subProd (selPrimes d):ℝ) *
           (subProd (selPrimes d):ℝ)⁻¹:= (mul_inv_cancel₀ hpos.ne').symm
       _ ≤ R*(∏ p:T, g p (d p)):= mul_le_mul hR' hprod (inv_nonneg.mpr hpos.le) hR
   _ ≤ ∑ d:T → Finset ι, R*∏ p:T, g p (d p) :=
     sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun d _ _ =>
       mul_nonneg hR (prod_nonneg (fun p _ => pow_nonneg (hlocal p) _)))
   _ = _:= by
     rw [← mul_sum, ← prod_sumT g, ← prod_pow]
     simp only [g, sum_pow_card_finset]
def selRootWt {ι:Type*} {T:Finset ℕ}
   (h:ι → ℕ) (n:ℕ) (d:T → Finset ι):ℝ:= by
 classical
 exact if ∀ p:T, ∀ i ∈ d p, (p:ℕ) ∣ n+h i then 1 else 0
lemma selRootWt_mul {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (h:ι → ℕ) (n:ℕ) (d e:T → Finset ι) :
   selRootWt h n d*selRootWt h n e =
     selRootWt h n (fun p => d p ∪ e p):= by
 classical
 have he:(∀ p:T, ∀ i ∈ d p ∪ e p, (p:ℕ) ∣ n+h i) ↔
     (∀ p:T, ∀ i ∈ d p, (p:ℕ) ∣ n+h i) ∧ (∀ p:T, ∀ i ∈ e p, (p:ℕ) ∣ n+h i):= by
   constructor
   · exact fun hh => ⟨fun p i hi => hh p i (Finset.mem_union_left _ hi),
       fun p i hi => hh p i (Finset.mem_union_right _ hi)⟩
   · rintro ⟨hd, he⟩ p i hi
     exact (mem_unionF.mp hi).elim (hd p i) (he p i)
 unfold selRootWt
 by_cases hd:∀ p:T, ∀ i ∈ d p, (p:ℕ) ∣ n+h i
 · by_cases he':∀ p:T, ∀ i ∈ e p, (p:ℕ) ∣ n+h i
   · rw [if_pos hd, if_pos he', if_pos (he.mpr ⟨hd, he'⟩), one_mul]
   · rw [if_pos hd, if_neg he', if_neg (fun h => he' (he.mp h).2), mul_zero]
 · rw [if_neg hd, if_neg (fun h => hd (he.mp h).1), zero_mul]
def observable {ι:Type*} (h:ι → ℕ) (m:Option ι) (n:ℕ):ℝ :=
 m.elim 1 (fun i => primeLog (n+h i))
def sieveObservedWt {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (h:ι → ℕ) (coeff:(T → Finset ι) → ℝ) (n:ℕ):ℝ :=
 ∑ d:T → Finset ι, coeff d*selRootWt h n d
lemma sum_observedMoment_expanded {ι:Type*} [Fintype ι] [DecidableEq ι]
   {T:Finset ℕ} (h:ι → ℕ) (coeff:(T → Finset ι) → ℝ) (S:Finset ℕ) (m:Option ι) :
   (∑ n ∈ S, sieveObservedWt h coeff n^2*observable h m n) =
     ∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e *
       ∑ n ∈ S, selRootWt h n (fun p => d p ∪ e p)*observable h m n:= by
 classical
 calc
   _ = ∑ n ∈ S, ∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e *
         (selRootWt h n (fun p => d p ∪ e p)*observable h m n):= by
     refine sum_congr rfl (fun n _ => ?_)
     rw [pow_two, sieveObservedWt, Finset.sum_mul_sum, sum_mul]
     simp only [sum_mul]
     refine sum_congr rfl (fun d _ => sum_congr rfl (fun e _ => ?_))
     rw [← selRootWt_mul]
     ring
   _ = _:= by
     rw [sum_comm]
     refine sum_congr rfl (fun d _ => ?_)
     rw [sum_comm]
     refine sum_congr rfl (fun e _ => ?_)
     rw [mul_sum]
def selMod {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (W:ℕ) (d:T → Finset ι):ℕ :=
 W*subProd (selPrimes d)
lemma phi_selMod {W:ℕ} {T:Finset ℕ}
   (hp:∀ p ∈ T, p.Prime) (hndvd:∀ p ∈ T, ¬ p ∣ W) (s:Finset T) :
   (W*subProd s).totient = W.totient*∏ p ∈ s, ((p:ℕ)-1):= by
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 have hmap:subProd s = ∏ p ∈ s.map e, p:= by rw [prod_map]; rfl
 have hprime:∀ p ∈ s.map e, p.Prime:= by
   intro p pp
   obtain ⟨p, _, rfl⟩:= mem_map.mp pp
   exact hp p p.2
 have hcop:W.Coprime (subProd s) :=
   Nat.Coprime.prod_right (fun p _ => ((hp p p.2).coprime_iff_not_dvd.mpr (hndvd p p.2)).symm)
 rw [Nat.totient_mul hcop, hmap, Nat.totient_eq_div_primeFactors_mul (∏ p ∈ s.map e, p),
   primeFactors_prod hprime, Nat.div_self (prod_pos (fun p hp => (hprime p hp).pos)),
   one_mul, prod_map]
 rfl
lemma selMod_pos {ι:Type*} [DecidableEq ι] {W:ℕ} {T:Finset ℕ}
   (hW:0 < W) (hp:∀ p ∈ T, p.Prime) (d:T → Finset ι) :
   0 < selMod W d :=
 mul_posN hW (prod_pos (fun p _ => (hp p p.2).pos))
def sieveTermError {ι:Type*} (h:ι → ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):ℝ :=
 m.elim 2 (fun i => worstErr (y+h i) q+worstErr (x+h i) q)
lemma sieveTermError_nonneg {ι:Type*} (h:ι → ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):0 ≤ sieveTermError h m x y q:= by
 cases m with
 | none => norm_num [sieveTermError]
 | some i => exact add_nonneg (worstAPError_nonneg _ _) (worstAPError_nonneg _ _)
lemma sieve_single_term_est {ι:Type*} [DecidableEq ι] {W ν:ℕ}
   (hW:0 < W) (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W)
   {R x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y) (hRx:R ≤ x)
   (hsep:∀ p ∈ sifted W R, Injective (fun i => h i % p))
   (m:Option ι) (d:sifted W R → Finset ι) :
   |(∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W]),
     selRootWt h n d*observable h m n) -
     ((y-x)/(m.elim (W:ℝ) (fun _ => (W.totient:ℝ)))) *
     (∏ p:sifted W R, pairMean (p:ℕ) m (d p) ∅)| ≤
     sieveTermError h m x y (selMod W d):= by
 classical
 let T:= sifted W R
 let P:= selPrimes d
 let Q:= selMod W d
 let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W])
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 have hp:∀ p ∈ T, p.Prime:= fun p hp => sifted_prime hp
 have hn:∀ p ∈ T, ¬ p ∣ W:= fun p hp => sifted_not_dvd hp
 by_cases hg:∀ p:T, (d p).card ≤ 1 ∧ sieveMask m (d p) = d p
 · let iₚ:(p:T) → p ∈ P → ι:= fun p hp =>
     (nonempty_iff_ne_emptyF.mpr (mem_filter.mp hp).2).choose
   have hip (p:T) (hp:p ∈ P):iₚ p hp ∈ d p :=
     (nonempty_iff_ne_emptyF.mpr (mem_filter.mp hp).2).choose_spec
   let a:ℕ → ℕ:= fun p =>
     if hp:p ∈ T then if hs:(⟨p, hp⟩:T) ∈ P then h (iₚ _ hs) else 0 else 0
   have ha (p:T) (hs:p ∈ P):a p = h (iₚ p hs):= by
     unfold a
     rw [dif_pos p.2, dif_pos hs]
   have hQ:Q = W*∏ p ∈ P.map e, p:= by
     rw [prod_map]
     rfl
   obtain ⟨z, hz⟩:= exists_sieve_residue (ν:= ν) hW (P.map e)
     (fun p hp' => by obtain ⟨p, _, rfl⟩:= mem_map.mp hp'; exact hp p p.2)
     (fun p hp' => by obtain ⟨p, _, rfl⟩:= mem_map.mp hp'; exact hn p p.2) a
   rw [← hQ] at hz
   have hroot:∀ n:ℕ,
       (∀ p:T, ∀ j ∈ d p, (p:ℕ) ∣ n+h j) ↔
         ∀ p ∈ P.map e, p ∣ n+a p:= by
     intro n
     constructor
     · intro hh p hp'
       obtain ⟨p, hs, rfl⟩:= mem_map.mp hp'
       change (p:ℕ) ∣ n+a p
       rw [ha p hs]
       exact hh p _ (hip p hs)
     · intro hh p j hj
       have hs:p ∈ P:= mem_filter.mpr ⟨mem_univF _,
         fun h => by simpa [h] using hj⟩
       have hdiv:= hh p (Finset.mem_map_of_mem _ hs)
       rw [ha p hs] at hdiv
       rwa [card_le_one.mp (hg p).1 _ (hip p hs) _ hj] at hdiv
   have hsum:(∑ n ∈ I, selRootWt h n d*observable h m n) =
       ∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ z [MOD Q]), observable h m n:= by
     have heq:I.filter (fun n => ∀ p:T, ∀ j ∈ d p, (p:ℕ) ∣ n+h j) =
         (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ z [MOD Q]):= by
       ext n
       simp only [I, mem_filter, hroot, hz, and_assoc]
     simp only [selRootWt, ite_mul, one_mul, zero_mul]
     rw [← sum_filter, heq]
   have hmean:(∏ p:T, pairMean (p:ℕ) m (d p) ∅) =
       ∏ p ∈ P, (m.elim (p:ℝ) (fun _ => (p:ℝ)-1))⁻¹:= by
     rw [show P = univF.filter (fun p => d p ≠ ∅) from rfl, prod_filter]
     refine prod_congr rfl (fun p _ => ?_)
     by_cases hu:d p = ∅
     · simp [hu, pairMean_empty]
     · have hc:(d p).card = 1:= le_antisymm (hg p).1
         (Finset.card_pos.mpr (nonempty_iff_ne_emptyF.mpr hu))
       simp [pairMean, hu, hc, (hg p).2]
   rw [hsum, hmean]
   have hQpos:= selMod_pos hW hp d
   cases m with
   | none =>
     simp only [observable, sieveTermError, Option.elim_none, sum_const, nsmul_eq_mul, mul_one]
     have hscale:(y-x)/(W:ℝ)*∏ p ∈ P, (↑(p:ℕ):ℝ)⁻¹ = (y-x)/(Q:ℝ):= by
       rw [prod_inv_distrib, div_eq_mul_inv, mul_assoc, ← mul_inv]
       congr 1
       simp only [Q, selMod, subProd, P, cast_mul, cast_prod]
     rw [hscale]
     exact residueInterval_error hx hxy hQpos
   | some j =>
     simp only [observable, sieveTermError, Option.elim_some]
     have hscale:(y-x)/(W.totient:ℝ)*∏ p ∈ P, ((↑(p:ℕ):ℝ)-1)⁻¹ =
         (y-x)/(Q.totient:ℝ):= by
       rw [prod_inv_distrib, div_eq_mul_inv, mul_assoc, ← mul_inv]
       congr 1
       rw [show Q = W*subProd P from rfl, phi_selMod hp hn,
         cast_mul, cast_prod]
       congr 1
       apply congrArg (fun x:ℝ => (W.totient:ℝ)*x)
       exact prod_congr rfl (fun p _ => by rw [cast_subN (hp p p.2).one_le, cast_one])
     rw [hscale]
     apply primeResidueInterval_error hx hxy hQpos
     change (z+h j).Coprime Q
     rw [hQ]
     have hzm:= (hz z).mp (ModEq.refl _)
     apply sieve_residue_shift_coprime _ (fun p hp' => by
       obtain ⟨p, _, rfl⟩:= mem_map.mp hp'
       exact hp p p.2) (fun p hp' => by
       obtain ⟨p, _, rfl⟩:= mem_map.mp hp'
       exact hn p p.2) a hzm (hcop j)
     intro p hs
     obtain ⟨p, hp', rfl⟩:= mem_map.mp hs
     change a p % (p:ℕ) ≠ h j % (p:ℕ)
     rw [ha p hp']
     intro he
     have hj:iₚ p hp' = j:= hsep p p.2 he
     have hi:= hip p hp'
     rw [hj, ← (hg p).2, sieveMask_mem] at hi
     exact hi.1 rfl
 · obtain ⟨p, hpbad⟩:= not_forall.mp hg
   have hne:d p ≠ ∅:= by
     intro h
     apply hpbad
     rw [h]
     cases m <;> simp [sieveMask]
   have hpzero:pairMean (p:ℕ) m (d p) ∅ = 0:= by
     simp only [pairMean, Finset.union_empty, if_neg hne]
     rw [if_neg (fun hh => hpbad ⟨hh.1.le, hh.2⟩)]
   have hzero:∑ n ∈ I, selRootWt h n d*observable h m n = 0:= by
     refine sum_eq_zero (fun n hnI => ?_)
     by_cases hs:∀ q:T, ∀ i ∈ d q, (q:ℕ) ∣ n+h i
     · rw [selRootWt, if_pos hs, one_mul]
       have hc:(d p).card ≤ 1:= card_le_one.mpr (fun i hi j hj => by
         apply hsep p p.2
         exact ModEq.add_left_cancel' n ((modEq_zero_iff_dvd.mpr (hs p i hi)).trans
           (modEq_zero_iff_dvd.mpr (hs p j hj)).symm))
       have hmask:sieveMask m (d p) ≠ d p:= fun he => hpbad ⟨hc, he⟩
       cases m with
       | none => exact (hmask rfl).elim
       | some j =>
         have hj:j ∈ d p:= by
           by_contra h
           exact hmask (erase_eq_of_notMem h)
         have hdvd:= hs p j hj
         have hnlarge:x < (n:ℝ) :=
           (Nat.floor_lt hx).mp (memIocF.mp (mem_filter.mp hnI).1).1
         have hpR:((p:ℕ):ℝ) ≤ R :=
           (cast_le.mpr (memIocF.mp (mem_of_mem_filter _ p.2)).2).trans
             (floor_le (by
               by_contra! hneg
               have h0:= Nat.floor_eq_zero.mpr (show R < 1 by linarith)
               have hmem:= (memIocF.mp (mem_of_mem_filter _ p.2)).2
               have hpos:= (hp p p.2).pos
               omega))
         have hlt:(p:ℕ) < n+h j:= by
           have hpn:(p:ℕ) < n:= by exact_mod_cast hpR.trans_lt (hRx.trans_lt hnlarge)
           omega
         have hnprime:¬ (n+h j).Prime:= by
           intro hprime
           rcases (Nat.dvd_prime hprime).mp hdvd with h1 | he
           · exact (hp p p.2).ne_one h1
           · omega
         exact if_neg hnprime
     · rw [selRootWt, if_neg hs, zero_mul]
   rw [hzero, prod_eq_zero (mem_univF p) hpzero, mul_zero, sub_zero, abs_zero]
   exact sieveTermError_nonneg _ _ _ _ _
lemma wted_pair_discr {α:Type*} [Fintype α] (coeff:α → ℝ)
   (obs pred err:α × α → ℝ) {B:ℝ} (hB:0 ≤ B) (hc:∀ d, |coeff d| ≤ B)
   (he:∀ d, |obs d-pred d| ≤ err d) :
   |(∑ d:α × α, coeff d.1*coeff d.2*obs d) -
     ∑ d:α × α, coeff d.1*coeff d.2*pred d| ≤
     B^2*∑ d ∈ (univF.filter (fun d => coeff d ≠ 0)) ×ˢ
       (univF.filter (fun d => coeff d ≠ 0)), err d:= by
 classical
 let S:= (univF:Finset α).filter (fun d => coeff d ≠ 0)
 let f:α × α → ℝ:= fun d => coeff d.1*coeff d.2*(obs d-pred d)
 have hdiff:(∑ d:α × α, coeff d.1*coeff d.2*obs d) -
     (∑ d:α × α, coeff d.1*coeff d.2*pred d) = ∑ d:α × α, f d:= by
   rw [← sum_sub_distrib]
   exact sum_congr rfl (fun _ _ => (mul_sub ..).symm)
 rw [hdiff, ← sum_subset (s₁:= S ×ˢ S) (s₂:= univF) (subset_univ _)]
 · calc
     _ ≤ ∑ d ∈ S ×ˢ S, |f d|:= abs_sum_le_sum_abs _ _
     _ ≤ ∑ d ∈ S ×ˢ S, B^2*err d:= by
       refine sum_le_sum (fun d _ => ?_)
       simp only [f, abs_mul, pow_two]
       exact mul_le_mul (mul_le_mul (hc _) (hc _) (abs_nonneg _) hB) (he d) (abs_nonneg _)
         (mul_nonneg hB hB)
     _ = _:= (mul_sum ..).symm
 · intro d _ hd
   have hzero:coeff d.1 = 0 ∨ coeff d.2 = 0:= by
     by_contra! hn
     exact hd (mem_productF.mpr ⟨mem_filter.mpr ⟨mem_univF _, hn.1⟩,
       mem_filter.mpr ⟨mem_univF _, hn.2⟩⟩)
   rcases hzero with h | h <;> simp [f, h]
lemma pairMean_union {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (d e:Finset ι) :
   pairMean p m d e = pairMean p m (d ∪ e) ∅:= by
 simp only [pairMean, Finset.union_empty]
def modelMoment {ι:Type*} [Fintype ι] [DecidableEq ι]
   (W:ℕ) (R:ℝ) (y:(sifted W R → Finset ι) → ℝ) (m:Option ι):ℝ :=
 ∑ a:sifted W R → Finset ι × Finset ι, y (fun p => (a p).1)*y (fun p => (a p).2) *
   ∏ p:sifted W R, sieveKernel (p:ℕ) m (a p)
set_option maxHeartbeats 1500000 in
lemma sieve_observed_difference_le {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν:ℕ}
   (hW:0 < W) (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W)
   {R x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y) (hRx:R ≤ x)
   (hsep:∀ p ∈ sifted W R, Injective (fun i => h i % p))
   (a:(sifted W R → Finset ι) → ℝ)
   (m:Option ι) {B:ℝ} (hB:0 ≤ B)
   (hcoeff:∀ d, |expandedWt (fun p:sifted W R => (p:ℕ)) a d| ≤ B) :
   let T:= sifted W R;
   let coeff:= expandedWt (fun p:T => (p:ℕ)) a;
   let S:Finset (T → Finset ι):= univF.filter (fun d => coeff d ≠ 0);
   let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W]);
   |(∑ n ∈ I, sieveObservedWt h coeff n^2*observable h m n) -
     ((y-x)/m.elim (W:ℝ) (fun _ => (W.totient:ℝ)))*modelMoment W R a m| ≤
     B^2*(∑ de ∈ S ×ˢ S, sieveTermError h m x y (selMod W (fun p => de.1 p ∪ de.2 p))):= by
 classical
 dsimp only
 let T:= sifted W R
 let coeff:= expandedWt (fun p:T => (p:ℕ)) a
 let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W])
 let F:= (y-x)/m.elim (W:ℝ) (fun _ => (W.totient:ℝ))
 let obs:(T → Finset ι) × (T → Finset ι) → ℝ:= fun de =>
   ∑ n ∈ I, selRootWt h n (fun p => de.1 p ∪ de.2 p)*observable h m n
 let pred:(T → Finset ι) × (T → Finset ι) → ℝ:= fun de =>
   F*∏ p:T, pairMean (p:ℕ) m (de.1 p) (de.2 p)
 let err:(T → Finset ι) × (T → Finset ι) → ℝ:= fun de =>
   sieveTermError h m x y (selMod W (fun p => de.1 p ∪ de.2 p))
 have he:∀ de, |obs de-pred de| ≤ err de:= by
   intro de
   unfold obs pred err
   have he':(∏ p:T, pairMean (p:ℕ) m (de.1 p) (de.2 p)) =
       ∏ p:T, pairMean (p:ℕ) m (de.1 p ∪ de.2 p) ∅ :=
     prod_congr rfl (fun p _ => pairMean_union _ _ _ _)
   rw [he']
   exact sieve_single_term_est hW h hcop hx hxy hRx hsep m _
 change |(∑ n ∈ I, sieveObservedWt h coeff n^2*observable h m n) -
   F*modelMoment W R a m| ≤ _
 rw [sum_observedMoment_expanded, modelMoment, ← expanded_modelMoment_eq_kernel]
 have hobs:(∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e*obs (d, e)) =
     ∑ de:(T → Finset ι) × (T → Finset ι), coeff de.1*coeff de.2*obs de :=
   (Fintype.sum_prod_type' (fun (d e:T → Finset ι) => coeff d*coeff e*obs (d, e))).symm
 have hpred:F*(∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e *
     ∏ p:T, pairMean (p:ℕ) m (d p) (e p)) =
     ∑ de:(T → Finset ι) × (T → Finset ι), coeff de.1*coeff de.2*pred de:= by
   rw [sum_prod_type]
   simp only [mul_sum]
   exact sum_congr rfl (fun d _ => sum_congr rfl (fun e _ => by unfold pred; ring))
 change |(∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e*obs (d, e)) -
   F*(∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e *
     ∏ p:T, pairMean (p:ℕ) m (d p) (e p))| ≤ _
 rw [hobs, hpred]
 exact wted_pair_discr coeff obs pred err hB hcoeff he
lemma selPrimes_of_union {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (d e:T → Finset ι) :
   selPrimes (fun p => d p ∪ e p) = selPrimes d ∪ selPrimes e:= by
 classical
 ext p
 simp [selPrimes, Finset.union_eq_empty]
 tauto
lemma sel_pair_sum_by_mod {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 0 < p) (S:Finset (T → Finset ι)) (W:ℕ) {R:ℝ}
   (hS:∀ d ∈ S, (subProd (selPrimes d):ℝ) ≤ R)
   (E:ℕ → ℝ) (hE:∀ q, 0 ≤ E q) :
   (∑ de ∈ S ×ˢ S, E (selMod W (fun p => de.1 p ∪ de.2 p))) ≤
     ∑ s ∈ (univF:Finset (Finset T)).filter (fun s => (subProd s:ℝ) ≤ R^2),
       ((Fintype.card (Finset ι × Finset ι):ℝ)^s.card)*E (W*subProd s):= by
 classical
 let P:((T → Finset ι) × (T → Finset ι)) → Finset T :=
   fun de => selPrimes de.1 ∪ selPrimes de.2
 let Z:= (univF:Finset (Finset T)).filter (fun s => (subProd s:ℝ) ≤ R^2)
 have hmap:∀ de ∈ S ×ˢ S, P de ∈ Z:= by
   intro de hde
   obtain ⟨hd, he⟩:= mem_productF.mp hde
   have hna:= cast_nonneg (α:= ℝ) (subProd (selPrimes de.2))
   have hR:0 ≤ R:= hna.trans (hS _ he)
   refine mem_filter.mpr ⟨mem_univF _, ?_⟩
   have hu:= (cast_le.mpr (selPrimes_union_value_le hT _ _) :
     ((subProd (P de):ℕ):ℝ) ≤
       ↑(subProd (selPrimes de.1)*subProd (selPrimes de.2)))
   rw [cast_mul] at hu
   exact hu.trans ((mul_le_mul (hS _ hd) (hS _ he) hna hR).trans_eq ((pow_two R).symm))
 simp only [selMod, selPrimes_of_union]
 change (∑ de ∈ S ×ˢ S, E (W*subProd (P de))) ≤ _
 rw [← Finset.sum_fiberwise_of_maps_to' hmap (fun s => E (W*subProd s))]
 refine sum_le_sum (fun s _ => ?_)
 let F:= (S ×ˢ S).filter (fun de => P de = s)
 change (∑ _de ∈ F, E (W*subProd s)) ≤ _
 rw [sum_const, nsmul_eq_mul]
 apply mulRight_le _ (hE _)
 have hinj:Injective (fun de:F =>
     fun p:s => ((de.val.1 p, de.val.2 p):Finset ι × Finset ι)):= by
   intro de de' h
   apply Subtype.ext
   have hs:P de.val = s:= (mem_filter.mp de.2).2
   have hs':P de'.val = s:= (mem_filter.mp de'.2).2
   have hzero (de:(T → Finset ι) × (T → Finset ι)) (he:P de = s) {p:T}
       (hp:p ∉ s):de.1 p = ∅ ∧ de.2 p = ∅:= by
     have hh:p ∉ P de:= he.symm ▸ hp
     constructor
     · by_contra hd
       exact hh (Finset.mem_union_left _ (mem_filter.mpr ⟨mem_univF _, hd⟩))
     · by_contra hd
       exact hh (Finset.mem_union_right _ (mem_filter.mpr ⟨mem_univF _, hd⟩))
   have hpt (p:T):(de.val.1 p, de.val.2 p) = (de'.val.1 p, de'.val.2 p):= by
     by_cases hp:p ∈ s
     · exact congrFun h ⟨p, hp⟩
     · obtain ⟨h₁, h₂⟩:= hzero _ hs hp
       obtain ⟨h₃, h₄⟩:= hzero _ hs' hp
       rw [h₁, h₂, h₃, h₄]
   exact Prod.ext (funext (fun p => congrArg Prod.fst (hpt p)))
     (funext (fun p => congrArg Prod.snd (hpt p)))
 have hcard:= Fintype.card_le_of_injective _ hinj
 rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe] at hcard
 exact_mod_cast hcard
lemma subsetProd_injective {T:Finset ℕ} (hp:∀ p ∈ T, p.Prime) :
   Injective (subProd (T:= T)):= by
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 have hprime (s:Finset T):∀ p ∈ s.map e, p.Prime:= by
   intro p pp
   obtain ⟨p, _, rfl⟩:= mem_map.mp pp
   exact hp p p.2
 have he (s:Finset T):(subProd s).primeFactors = s.map e:= by
   rw [show subProd s = ∏ p ∈ s.map e, p by rw [prod_map]; rfl,
     primeFactors_prod (hprime s)]
 intro s t h
 apply Finset.map_injective e
 rw [← he, ← he, h]
lemma phi_moment_subsets_le {W:ℕ} {T:Finset ℕ}
   (hW:0 < W) (hp:∀ p ∈ T, p.Prime) (hndvd:∀ p ∈ T, ¬ p ∣ W)
   (K:ℕ) (Z:Finset (Finset T)) :
   (∑ s ∈ Z, ((K:ℝ)^s.card)^2/((W*subProd s).totient:ℝ)) ≤
     (1/(W.totient:ℝ))*(∏ p:T, (1+localWt p))^(K^2):= by
 let w:T → ℝ:= fun p => localWt p
 let z:T → ℝ:= fun p => (K:ℝ)^2*w p
 have hφ:(0:ℝ) < W.totient:= cast_posN.mpr (totient_pos.mpr hW)
 have hw:∀ p:T, 0 ≤ w p:= fun p => localWt_nonneg (hp p p.2)
 have he (s:Finset T):((K:ℝ)^s.card)^2/((W*subProd s).totient:ℝ) =
     (1/(W.totient:ℝ))*∏ p ∈ s, z p:= by
   rw [phi_selMod hp hndvd, cast_mul, cast_prod]
   have hprod:(∏ p ∈ s, (((p:ℕ)-1:ℕ):ℝ)) = (∏ p ∈ s, (((p:ℕ):ℝ)-1)):= by
     refine prod_congr (rfl:s = s) (fun (p:T) _ => ?_)
     rw [cast_subN (hp p p.2).one_le, cast_one]
   rw [hprod]
   unfold z w localWt
   rw [prod_mul_distrib, prod_const, prod_inv_distrib,
     ← pow_mul, mul_comm s.card 2, pow_mul, div_eq_mul_inv, mul_inv, one_div]
   ring
 simp_rw [he, ← mul_sum]
 apply mulLeft_le _ (one_div_nonneg.mpr hφ.le)
 calc
   _ ≤ ∑ s:Finset T, ∏ p ∈ s, z p :=
     sum_le_sum_of_subset_of_nonneg (subset_univ _)
       (fun s _ _ => prod_nonneg (fun p _ => mul_nonneg (sq_nonneg _) (hw p)))
   _ = ∏ p:T, (1+z p):= by simpa only [Finset.powerset_univ] using (prod_one_add (f:= z) univF).symm
   _ ≤ _:= by
     rw [← prod_pow]
     refine prod_le_prod (fun p _ => add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (hw p))) (fun p _ => ?_)
     have h:= one_add_mul_le_pow (a:= w p) (show -2 ≤ w p by linarith [hw p]) (K^2)
     simpa [z, cast_pow] using h
lemma wted_ap_sq_of_injection {α:Type*} (S:Finset α)
   (q:α → ℕ) (hq:Set.InjOn q S) (w:α → ℝ) {x:ℝ} (hx:2 ≤ x) {Q:ℕ}
   (hQ:(Q:ℝ) ≤ x) (hmap:∀ s ∈ S, q s ∈ IccF 1 Q) :
   (∑ s ∈ S, w s*worstErr x (q s))^2 ≤
     (∑ q ∈ IccF 1 Q, worstErr x q)*((2*realLog x+1)*x) *
     ∑ s ∈ S, (w s)^2/((q s).totient:ℝ):= by
 classical
 let E:= worstErr x
 have hE:∀ j, 0 ≤ E j:= worstAPError_nonneg x
 have hs:∑ s ∈ S, E (q s) ≤ ∑ j ∈ IccF 1 Q, E j:= by
   rw [← sum_image hq]
   exact sum_le_sum_of_subset_of_nonneg
     (fun j hj => by obtain ⟨s, hs, rfl⟩:= mem_imageF.mp hj; exact hmap s hs)
     (fun j _ _ => hE j)
 have hg:∑ s ∈ S, (w s)^2*E (q s) ≤
     ((2*realLog x+1)*x)*∑ s ∈ S, (w s)^2/((q s).totient:ℝ):= by
   rw [mul_sum]
   refine sum_le_sum (fun s hs => ?_)
   obtain ⟨hl, hu⟩:= memIccF.mp (hmap s hs)
   have h:= worstAPError_crude hx hl ((cast_le.mpr hu).trans hQ)
   exact (mulLeft_le h (sq_nonneg _)).trans_eq (by ring)
 have hlog:0 ≤ realLog x:= log_nonnegR (by linarith)
 calc
   _ ≤ (∑ s ∈ S, E (q s))*∑ s ∈ S, (w s)^2*E (q s):= by
     exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun s _ => hE (q s))
       (fun s _ => mul_nonneg (sq_nonneg _) (hE (q s))) (fun s _ => by ring_nf; exact le_rfl)
   _ ≤ _:= by
     rw [mul_assoc]
     exact mul_le_mul hs hg (sum_nonneg (fun s _ => mul_nonneg (sq_nonneg _) (hE (q s))))
       (sum_nonneg (fun j _ => hE j))
lemma wted_bv_algebra {x z C D l A B:ℝ} {d j:ℕ}
   (hx:0 ≤ x) (hl:1 ≤ l) (hC:0 ≤ C) (hD:0 ≤ D)
   (hA:0 ≤ A) (hB:0 ≤ B)
   (ha:A ≤ C*x/l^(d+2*j+1)) (hb:B ≤ D*l^d)
   (hz:z^2 ≤ A*((2*l+1)*x)*B) :
   z ≤ sqrtR (3*C*D)*(x/l^j):= by
 have hl₀:0 < l:= by linarith
 have hcl:0 ≤ C*x/l^(d+2*j+1):= div_nonneg (mul_nonneg hC hx) (by positivity)
 have hdl:0 ≤ D*l^d:= mul_nonneg hD (pow_nonneg hl₀.le _)
 have hm:(2*l+1)*x ≤ 3*l*x:= mulRight_le (by linarith) hx
 have hbound:z^2 ≤ (C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d):= by
   apply hz.trans
   exact mul_le_mul (mul_le_mul ha hm (by positivity) hcl) hb hB
     (mul_nonneg hcl (by positivity))
 have he:(C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d) =
     (3*C*D)*(x/l^j)^2:= by
   have hlp:l^(2*j) = (l^j)^2:= by rw [← pow_mul, Nat.mul_comm]
   rw [pow_add, pow_add, hlp, pow_one, div_pow]
   field_simp
 rw [he] at hbound
 have hnn:0 ≤ 3*C*D:= by positivity
 have hright:0 ≤ sqrtR (3*C*D)*(x/l^j):= by positivity
 apply le_of_abs_le
 rw [← abs_of_nonneg hright, ← sq_le_sq]
 rw [mul_pow, sq_sqrt hnn]
 exact hbound
lemma wted_ap_from_bv (hbv:HasBombieriVinogradov) (d j:ℕ) :
   ∃ B C:ℝ, 0 ≤ C ∧ ∀ {α:Type} (S:Finset α) (q:α → ℕ) (w:α → ℝ)
     {t D:ℝ} {Q:ℕ}, 2 ≤ t → 1 ≤ realLog t → (Q:ℝ) ≤ t →
     Q ≤ ⌊sqrtR t/realLog t^B⌋₊ →
     Set.InjOn q S → (∀ s ∈ S, q s ∈ IccF 1 Q) → 0 ≤ D →
     (∑ s ∈ S, (w s)^2/((q s).totient:ℝ)) ≤ D*(realLog t)^d →
     ∑ s ∈ S, w s*worstErr t (q s) ≤
       sqrtR (3*C*D)*(t/(realLog t)^j):= by
 have hA:(0:ℝ) < ((d+2*j+1:ℕ):ℝ):= by positivity
 obtain ⟨B, C, h⟩:= sum_worstAPError (hbv:= hbv) hA
 refine ⟨B, max C 0, le_max_right _ _, ?_⟩
 intro α S q w t D Q ht hlog hQt hQ hinj hmap hD htot
 have ha:= h t ht Q hQ
 rw [rpow_natCast] at ha
 have ham:∑ q ∈ IccF 1 Q, worstErr _ q ≤
     max C 0*t/(realLog t)^(d+2*j+1):= ha.trans
   (divRight_le (mulRight_le (le_max_left _ _) (by linarith)) (by positivity))
 exact wted_bv_algebra (show 0 ≤ t by linarith) hlog (le_max_right _ _) hD
   (sum_nonneg (fun _ _ => worstAPError_nonneg _ _))
   (sum_nonneg (fun s _ => div_nonneg (sq_nonneg _) (cast_nonneg _)))
   ham htot (wted_ap_sq_of_injection S q hinj w ht hQt hmap)
def coeffBound {α:Type*} [Fintype α] (c:α → ℝ):ℝ :=
 1+∑ a:α, |c a|
lemma coeffBound_pos {α:Type*} [Fintype α] (c:α → ℝ) :
   0 < coeffBound c:= by
 unfold coeffBound
 linarith [sum_nonneg (s:= (univF:Finset α)) (fun a _ => abs_nonneg (c a))]
lemma abs_coeff_le_bound {α:Type*} [Fintype α] (c:α → ℝ) (a:α) :
   |c a| ≤ coeffBound c :=
 (Finset.single_le_sum (fun a _ => abs_nonneg (c a)) (mem_univF a)).trans
   (by unfold coeffBound; linarith)
def eulerProd (W:ℕ) (R:ℝ):ℝ :=
 ∏ p ∈ sifted W R, (1+localWt p)
lemma sieveEulerProduct_ge_one (W:ℕ) (R:ℝ):1 ≤ eulerProd W R :=
 Finset.one_le_prod (fun p hp => by linarith [localWt_nonneg (sifted_prime hp)])
lemma sieveEulerProduct_subtype (W:ℕ) (R:ℝ) :
   (∏ p:sifted W R, (1+localWt p)) = eulerProd W R :=
 (Finset.prod_subtype (sifted W R) (fun _ => Iff.rfl) (fun p => 1+localWt p)).symm
lemma exists_sieveEulerProduct_log_bound {W:ℕ} (hW:0 < W) :
   ∃ A:ℝ, 0 < A ∧ ∀ R:ℝ, 2 ≤ R → eulerProd W R ≤ A*realLog R:= by
 obtain ⟨C, hC⟩:= sifted_euler_product_le hW
 let ρ:= (W.totient:ℝ)/W
 have hρ:0 ≤ ρ:= by positivity
 let A:= 8*ρ+max C 0/realLog 2+1
 have hl₂:0 < realLog 2:= log_posR (by norm_num)
 refine ⟨A, by dsimp [A]; positivity, fun R hR => ?_⟩
 have hl:0 ≤ realLog R:= log_nonnegR (by linarith)
 have hc:max C 0 ≤ max C 0/realLog 2*realLog R:= by
   calc
     _ = max C 0/realLog 2*realLog 2:= (div_mul_cancel₀ _ hl₂.ne').symm
     _ ≤ _:= mulLeft_le (log_le_log (by norm_num) hR)
       (div_nonneg (le_max_right _ _) hl₂.le)
 have hh:eulerProd W R ≤ 8*ρ*realLog R+C:= hC R hR
 dsimp [A]
 linarith [le_max_left C 0]
lemma eventual_sieveEulerProduct_le_scale {W L:ℕ} (hW:0 < W) (hL:0 < L) :
   ∀ᶠ R:ℝ in atTop, eulerProd W R ≤ (9*(L:ℝ))*boxScale W L R:= by
 obtain ⟨C, hC⟩:= sifted_euler_product_le hW
 have hg:= (tendsto_boxScale_atTop (L:= 1) hW Nat.one_pos).eventually_ge_atTop C
 filter_upwards [eventually_ge_atTop (2:ℝ), hg] with R hR hc
 have hmain:eulerProd W R ≤ 8*((W.totient:ℝ)/W)*realLog R+C:= hC R hR
 simp only [boxScale, cast_one, div_one] at hc
 have hl:(L:ℝ) ≠ 0:= cast_ne_zero.mpr hL.ne'
 have he:9*(L:ℝ)*boxScale W L R = 9*((W.totient:ℝ)/W)*realLog R:= by
   unfold boxScale
   calc
     _ = 9*((((W.totient:ℝ)/W)*realLog R/L)*L):= by ring
     _ = _:= by rw [div_mul_cancel₀ _ hl]; ring
 rw [he]
 linarith only [hc, hmain]
lemma normalized_error_bound {a b A U K C ε:ℝ} {n:ℕ}
   (hU:0 < U) (hA:0 ≤ A) (hK:0 ≤ K) (hC:0 ≤ C) (hε:0 ≤ ε)
   (h:|a-b| ≤ C*A^n*ε) (hAK:A ≤ K*U) :
   |a/U^n-b/U^n| ≤ C*K^n*ε:= by
 rw [← sub_div, abs_div, abs_of_pos (pow_pos hU _), div_le_iff₀ (pow_pos hU _)]
 calc
   _ ≤ C*A^n*ε:= h
   _ ≤ C*(K*U)^n*ε :=
     mulRight_le (mulLeft_le (pow_le_pow_left₀ hA hAK _) hC) hε
   _ = _:= by rw [mul_pow]; ring
lemma exists_sieve_model_approximation {ι:Type*} [Fintype ι] [DecidableEq ι]
   {L:ℕ} (hL:0 < L) (c:(ι → Fin L) → ℝ) {ε:ℝ} (hε:0 < ε) :
   ∃ D:ℕ, 2 ≤ D ∧ ∀ W:ℕ, 0 < W → (∀ p ≤ D, p.Prime → p ∣ W) →
     ∀ᶠ R:ℝ in atTop, ∀ m:Option ι,
       |modelMoment W R (boxArrayWt R c) m/boxScale W L R^sieveDegree m -
         boxPoly c m (fun _ => 1)| ≤ ε:= by
 classical
 let C:= coeffBound c
 let K:ℝ:= 8*Fintype.card (Finset ι × Finset ι)
 let B:ℝ:= C^2*(9*(L:ℝ))^(Fintype.card ι+1)
 have hB:0 ≤ B:= by dsimp [B]; positivity
 have ht:Tendsto (fun D:ℕ => K/(D:ℝ)) atTop (𝓝 0) :=
   (tendsto_natCast_atTop_atTop (R:= ℝ)).const_div_atTop K
 have ht':Tendsto (fun D:ℕ => B*(Real.exp (K/(D:ℝ))-1)) atTop (𝓝 0):= by
   have he:= Real.tendsto_exp_nhds_zero_nhds_one.comp ht
   simpa only [Function.comp_def, sub_self, mul_zero] using (he.sub (tendsto_const_nhds (x:= (1:ℝ)))).const_mul B
 obtain ⟨D, hD, hsmall⟩:= ((eventually_ge_atTop (2:ℕ)).and
   (ht'.eventually (eventually_lt_nhds (show (0:ℝ) < ε/2 by linarith)))).exists
 refine ⟨D, hD, fun W hW hWD => ?_⟩
 apply eventually_all.mpr
 intro m
 let n:= sieveDegree m
 let U:= boxScale W L
 let Tail:= Real.exp (K/(D:ℝ))-1
 have hTail:0 ≤ Tail:= sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by dsimp [K]; positivity))
 have hK:(1:ℝ) ≤ 9*(L:ℝ):= by
   have hh:(1:ℝ) ≤ L:= by exact_mod_cast hL
   linarith
 have hn:n ≤ Fintype.card ι+1:= by cases m <;> simp [n, sieveDegree]
 have hlim:= tendsto_normalized_boxMoment hW c m
 have herr:∀ᶠ R:ℝ in atTop,
     |boxPoly c m (fun j => boxMass W R j/U R) -
       boxPoly c m (fun _ => 1)| < ε/2:= by
   simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hlim _ (show (0:ℝ) < ε/2 by linarith)
 filter_upwards [eventually_gt_atTop (1:ℝ), eventual_sieveEulerProduct_le_scale hW hL, herr]
   with R hR hA hlimR
 have hU:0 < U R:= boxScale_pos hW hL hR
 have hUn:0 < U R^n:= pow_pos hU _
 have hC:0 ≤ C:= (coeffBound_pos c).le
 let T:= sifted W R
 let v:(T → Finset ι × Finset ι) → ℝ:= fun z =>
   boxArrayWt R c (fun p => (z p).1)*boxArrayWt R c (fun p => (z p).2)
 have hv:∀ z, |v z| ≤ C^2:= by
   intro z
   dsimp only [v]
   rw [abs_mul, pow_two]
   exact mul_le_mul
     (abs_tupleBoxWt_le hR.le c hC (abs_coeff_le_bound c) _)
     (abs_tupleBoxWt_le hR.le c hC (abs_coeff_le_bound c) _) (abs_nonneg _) hC
 have h:= global_sieve_kernel_difference hD hWD R m v (sq_nonneg C) hv
 have hd:(∑ z:T → Finset ι × Finset ι, v z *
     ∏ p:T, sieveDiag (localWt p) m (z p)) = boxPoly c m (boxMass W R) :=
   diagonal_eq_boxMomentPoly hR.le c m
 rw [hd] at h
 have hlhs:|modelMoment W R (boxArrayWt R c) m -
     boxPoly c m (boxMass W R)| ≤ C^2*eulerProd W R^n*Tail:= h
 have hpoly:boxPoly c m (fun j => boxMass W R j/U R) =
     boxPoly c m (boxMass W R)/U R^n:= by
   have he:boxMass W R = fun j:Fin L => U R*(boxMass W R j/U R):= by
     funext j
     rw [mul_div_left_comm, div_self hU.ne', mul_one]
   have hm:= boxMomentPoly_scale c m (U R) (fun j => boxMass W R j/U R)
   rw [← he] at hm
   exact (eq_div_iff hUn.ne').mpr (by rw [mul_comm]; exact hm.symm)
 have hnorm:= normalized_error_bound hU (le_trans zero_le_one (sieveEulerProduct_ge_one W R))
   (zero_le_one.trans hK) (sq_nonneg C) hTail hlhs hA
 rw [← hpoly] at hnorm
 have hnorm':_ ≤ B*Tail:= hnorm.trans
   (mulRight_le (mulLeft_le (pow_le_pow_right₀ hK hn) (sq_nonneg C)) hTail)
 have htri:= abs_sub_le
   (modelMoment W R (boxArrayWt R c) m/U R^n)
   (boxPoly c m (fun j => boxMass W R j/U R))
   (boxPoly c m (fun _ => 1))
 exact htri.trans (by linarith only [hnorm', hlimR, hsmall])
def sieveRad (X:ℝ):ℝ:= X^(1/8:ℝ)
lemma tendsto_sieveRadius:Tendsto sieveRad atTop atTop :=
 tendsto_rpow_atTop (by norm_num)
lemma sieveRadius_sq {X:ℝ} (hX:0 ≤ X) :
   sieveRad X^(2:ℕ) = X^(1/4:ℝ):= by
 unfold sieveRad
 rw [← rpow_natCast, ← rpow_mul hX]
 norm_num
lemma eventually_sieveRadius_geometry :
   ∀ᶠ X:ℝ in atTop, 2 ≤ sieveRad X ∧ sieveRad X ≤ X/2:= by
 have hlarge:= (tendsto_rpow_atTop (y:= 7/8) (by norm_num)).eventually_ge_atTop 2
 filter_upwards [tendsto_sieveRadius.eventually_ge_atTop 2, hlarge, eventually_ge_atTop (0:ℝ)]
   with X hX hpow hX₀
 refine ⟨hX, (le_div_iff₀ (by norm_num:(0:ℝ) < 2)).mpr ?_⟩
 calc
   sieveRad X*2 ≤ X^(1/8:ℝ)*X^(7/8:ℝ) :=
     mulLeft_le hpow (by exact zero_le_two.trans hX)
   _ = X:= by rw [← Real.rpow_add_of_nonneg hX₀ (by norm_num) (by norm_num)]; norm_num
lemma eventually_log_power_le_rpow (a:ℝ) {b c:ℝ} (hb:0 < b) (hc:0 < c) :
   ∀ᶠ t:ℝ in atTop, realLog t^a ≤ c*t^b:= by
 have ht:= (isLittleO_log_rpow_rpow_atTop a hb).bound hc
 filter_upwards [ht, eventually_ge_atTop (1:ℝ)] with t h ht₁
 have hn:0 ≤ realLog t:= log_nonnegR ht₁
 simpa only [Real.norm_of_nonneg (rpow_nonneg hn _),
   Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans ht₁) _)] using h
lemma eventually_rpow_quarter_bv_range {A B:ℝ} (hA:0 < A) :
   ∀ᶠ t:ℝ in atTop,
     A*t^(1/4:ℝ) ≤ t ∧ A*t^(1/4:ℝ) ≤ sqrtR t/realLog t^B:= by
 have h₁:= (tendsto_rpow_atTop (y:= 3/4) (by norm_num)).eventually_ge_atTop A
 have h₂:= eventually_log_power_le_rpow B (b:= 1/4) (by norm_num) (inv_pos.mpr hA)
 filter_upwards [h₁, h₂, eventually_gt_atTop (1:ℝ)] with t ht₁ ht₂ ht
 have ht₀:0 < t:= by linarith
 have hpow:0 ≤ t^(1/4:ℝ):= rpow_nonneg ht₀.le _
 constructor
 · calc
     A*t^(1/4:ℝ) ≤ t^(3/4:ℝ)*t^(1/4:ℝ) :=
       mulRight_le ht₁ hpow
     _ = t:= by rw [← rpow_add ht₀]; norm_num
 · rw [le_div_iff₀ (rpow_pos_of_pos (log_posR ht) _), sqrt_eq_rpow]
   calc
     A*t^(1/4:ℝ)*realLog t^B ≤
         A*t^(1/4:ℝ)*(A⁻¹*t^(1/4:ℝ)) :=
       mulLeft_le ht₂ (mul_nonneg hA.le hpow)
     _ = t^(1/4:ℝ)*t^(1/4:ℝ):= by rw [mul_mul_mul_comm, mul_inv_cancel₀ hA.ne', one_mul]
     _ = t^(1/2:ℝ):= by rw [← rpow_add ht₀]; norm_num
lemma quarter_growth_of_endpt {X t:ℝ} (hX:0 ≤ X) (ht:X/2 ≤ t) :
   sieveRad X^(2:ℕ) ≤ 2*t^(1/4:ℝ):= by
 have ht':0 ≤ t:= by linarith
 rw [sieveRadius_sq hX]
 calc
   X^(1/4:ℝ) ≤ (2*t)^(1/4:ℝ) :=
     rpow_le_rpow hX (by linarith) (by norm_num)
   _ = (2:ℝ)^(1/4:ℝ)*t^(1/4:ℝ):= mul_rpow (by norm_num) ht'
   _ ≤ _:= by
     refine mulRight_le ?_ (rpow_nonneg ht' _)
     conv_rhs => rw [← rpow_one (2:ℝ)]
     exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
lemma tendsto_endpt {η:ℝ} (hη:0 < η) (c:ℕ) :
   Tendsto (fun X:ℝ => η*X+(c:ℝ)) atTop atTop :=
 (tendsto_id.const_mul_atTop hη).atTop_add tendsto_const_nhds
lemma eventual_bv_sieve_cutoff {W:ℕ} (hW:0 < W) (B:ℝ) {η:ℝ}
   (hη:(1/2:ℝ) ≤ η) (c:ℕ) :
   ∀ᶠ X:ℝ in atTop,
     let t:= η*X+(c:ℝ)
     (⌊(W:ℝ)*sieveRad X^(2:ℕ)⌋₊:ℝ) ≤ t ∧
     ⌊(W:ℝ)*sieveRad X^(2:ℕ)⌋₊ ≤ ⌊sqrtR t/realLog t^B⌋₊:= by
 have hη':0 < η:= by linarith
 have hW':(0:ℝ) < W:= cast_posN.mpr hW
 have h:= (tendsto_endpt hη' c).eventually
   (eventually_rpow_quarter_bv_range (B:= B) (show 0 < 2*(W:ℝ) by positivity))
 filter_upwards [h, eventually_ge_atTop (0:ℝ)] with X hQ hX
 let t:= η*X+(c:ℝ)
 have ht:X/2 ≤ t:= by
   dsimp [t]
   nlinarith [mul_nonneg (sub_nonneg.mpr hη) hX, cast_nonneg (α:= ℝ) c]
 have hbound:(W:ℝ)*sieveRad X^(2:ℕ) ≤ (2*(W:ℝ))*t^(1/4:ℝ):= by
   have hmul:= mulLeft_le (quarter_growth_of_endpt hX ht) hW'.le
   simpa only [← mul_assoc, mul_comm (W:ℝ) 2] using hmul
 have hf:(⌊(W:ℝ)*sieveRad X^(2:ℕ)⌋₊:ℝ) ≤ (W:ℝ)*sieveRad X^(2:ℕ) :=
   floor_le (by positivity)
 exact ⟨hf.trans (hbound.trans hQ.1), le_floor (hf.trans (hbound.trans hQ.2))⟩
def sieveWtAt {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (W:ℕ) (R:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ):ℕ → ℝ :=
 sieveObservedWt h (expandedWt (fun p:sifted W R => (p:ℕ)) (boxArrayWt R c))
def sieveInterval (W ν:ℕ) (X:ℝ):Finset ℕ :=
 (IocF ⌊X/2⌋₊ ⌊X⌋₊).filter (fun n => n ≡ ν [MOD W])
def momentAt {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (W ν:ℕ) (X:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ) (m:Option ι):ℝ :=
 ∑ n ∈ sieveInterval W ν X, sieveWtAt W (sieveRad X) c h n^2*observable h m n
lemma apply_observed_error {ι:Type*} [Fintype ι] [DecidableEq ι] {L W ν:ℕ}
   (hW:0 < W) (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W) {X:ℝ}
   (hX:0 ≤ X) (hR:1 ≤ sieveRad X) (hRX:sieveRad X ≤ X/2)
   (hsep:∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (m:Option ι) :
   let R:= sieveRad X;
   let T:= sifted W R;
   let coeff:= expandedWt (fun p:T => (p:ℕ)) (boxArrayWt R c);
   let S:Finset (T → Finset ι):= univF.filter (fun d => coeff d ≠ 0);
   |momentAt W ν X c h m -
       ((X/2)/m.elim (W:ℝ) (fun _ => (W.totient:ℝ))) *
       modelMoment W R (boxArrayWt R c) m| ≤
     (coeffBound c*eulerProd W R^Fintype.card ι)^2 *
       (∑ de ∈ S ×ˢ S, sieveTermError h m (X/2) X (selMod W (fun p => de.1 p ∪ de.2 p))):= by
 classical
 dsimp only
 let R:= sieveRad X
 let T:= sifted W R
 let C:= coeffBound c
 let A:= eulerProd W R
 have hC:= (coeffBound_pos c).le
 have hA:= (sieveEulerProduct_ge_one W R).trans' zero_le_one
 have ha:∀ d, |expandedWt (fun p:T => (p:ℕ)) (boxArrayWt R c) d| ≤ C*A^Fintype.card ι:= by
   intro d
   change _ ≤ C*eulerProd W R^Fintype.card ι
   rw [← sieveEulerProduct_subtype W R]
   exact expandedSieveWt_abs_le (fun p hp => (sifted_prime hp).two_le)
     (boxArrayWt R c) hC (fun a => abs_tupleBoxWt_le hR c hC (abs_coeff_le_bound c) _) d
 have he:= sieve_observed_difference_le hW h hcop (show 0 ≤ X/2 by linarith)
   (show X/2 ≤ X by linarith) hRX
   (fun p hp => hsep p (sifted_prime hp) (sifted_not_dvd hp))
   (boxArrayWt R c) m (mul_nonneg hC (pow_nonneg hA _)) ha
 dsimp only at he
 rw [show X-X/2 = X/2 by ring] at he
 exact he
lemma eventually_observed_none_error {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν L:ℕ}
   (hW:0 < W) (hL:0 < L) (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W)
   (hsep:∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) :
   ∀ᶠ X:ℝ in atTop,
     |momentAt W ν X c h none -
       (X/2/(W:ℝ)) *
       modelMoment W (sieveRad X) (boxArrayWt (sieveRad X) c) none| ≤ X:= by
 classical
 obtain ⟨A₀, hA₀, hA⟩:= exists_sieveEulerProduct_log_bound hW
 let k:= Fintype.card ι
 let C:= coeffBound c
 let K:= 2*C^2*A₀^(4*k)
 have hK:0 < K:= by
   have hC:0 < C:= coeffBound_pos c
   dsimp [K]
   positivity
 have hlog:= eventually_log_power_le_rpow (↑(4*k:ℕ)) (b:= 1/2) (by norm_num) (inv_pos.mpr hK)
 filter_upwards [eventually_sieveRadius_geometry, eventually_ge_atTop (1:ℝ), hlog] with X hgeom hX hlogX
 let R:= sieveRad X
 let A:= eulerProd W R
 let T:= sifted W R
 let coeff:= expandedWt (fun p:T => (p:ℕ)) (boxArrayWt R c)
 let S:Finset (T → Finset ι):= univF.filter (fun d => coeff d ≠ 0)
 have hR1:1 ≤ R:= one_le_two.trans hgeom.1
 have hR0:0 ≤ R:= zero_le_one.trans hR1
 have hA':0 ≤ A:= zero_le_one.trans (sieveEulerProduct_ge_one W R)
 have hp:∀ p ∈ T, Nat.Prime p:= fun p hp => sifted_prime hp
 have hcount:= count_supported_sels (T:= T) (fun p hp' => (hp p hp').two_le) hR0 S
   (fun d hd => expandedSieveWt_support (fun p hp' => (hp p hp').pos)
     (boxArrayWt R c) R (fun _ hr => boxArrayWt_support (fun p hp' => (hp p hp').pos)
       hL hR1 c hc hr) (mem_filter.mp hd).2)
 rw [sieveEulerProduct_subtype] at hcount
 have herror:= apply_observed_error hW h hcop (zero_le_one.trans hX) hR1 hgeom.2 hsep c none
 dsimp only at herror
 have hsum:(∑ de ∈ S ×ˢ S, sieveTermError h none (X/2) X
     (selMod W (fun p => de.1 p ∪ de.2 p))) = 2*(S.card:ℝ)^2:= by
   simp only [sieveTermError, Option.elim_none, sum_const, nsmul_eq_mul,
     Finset.card_product, cast_mul]
   ring
 have h₁:= herror.trans (show (C*A^k)^2 *
     (∑ de ∈ S ×ˢ S, sieveTermError h none (X/2) X
       (selMod W (fun p => de.1 p ∪ de.2 p))) ≤
     2*C^2*R^2*A^(4*k) by
     rw [hsum]
     calc
       _ ≤ (C*A^k)^2*(2*(R*A^k)^2) :=
         mulLeft_le (mulLeft_le
           (pow_le_pow_left₀ (cast_nonneg _) hcount 2) (by norm_num)) (sq_nonneg _)
       _ = _:= by rw [pow_mul]; ring)
 have hlogR:realLog R ≤ realLog X:= log_le_log (by linarith) (by linarith only [hgeom.2, hX])
 have hAx:A ≤ A₀*realLog X:= (hA R hgeom.1).trans (mulLeft_le hlogR hA₀.le)
 rw [rpow_natCast] at hlogX
 apply h₁.trans
 calc
   _ ≤ 2*C^2*R^2*(A₀*realLog X)^(4*k) :=
     mulLeft_le (pow_le_pow_left₀ hA' hAx _) (by positivity)
   _ = K*(R^2*realLog X^(4*k)):= by unfold K; rw [mul_pow]; ring
   _ ≤ K*(R^2*(K⁻¹*X^(1/2:ℝ))):= by exact mulLeft_le (mulLeft_le hlogX (sq_nonneg _)) hK.le
   _ = X^(3/4:ℝ):= by
     rw [show R^2 = X^(1/4:ℝ) from sieveRadius_sq (by linarith)]
     calc
       _ = (K*K⁻¹)*(X^(1/4:ℝ)*X^(1/2:ℝ)):= by ring
       _ = _:= by rw [mul_inv_cancel₀ hK.ne', one_mul, ← rpow_add (by linarith)]; norm_num
   _ ≤ X:= (rpow_le_rpow_of_exponent_le hX (by norm_num:(3/4:ℝ) ≤ 1)).trans_eq (rpow_one _)
lemma bv_coeff_cancellation {C A D t l:ℝ} (hl:0 < l) (k:ℕ) :
   (C*(A*l)^k)^2*(D*(t/l^(2*k+2))) =
     ((C*A^k)^2*D)*(t/l^2):= by
 have he:l^(2*k) = (l^k)^2:= by rw [← pow_mul, Nat.mul_comm]
 rw [mul_pow, pow_add, he]
 field_simp
 ring
lemma endpt_error_arith {X t l K:ℝ} (hX:0 ≤ X) (ht:0 ≤ t) (htX:t ≤ 2*X)
   (hl:1 ≤ l) (hK:0 ≤ K) (hKl:4*K ≤ l):K*(t/l^2) ≤ X/2:= by
 have hl₀:0 < l:= by linarith
 have hl':l ≤ l^2:= by nlinarith [mul_nonneg hl₀.le (sub_nonneg.mpr hl)]
 rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hl₀)]
 have h₁:= mulLeft_le htX hK
 have h₂:= mulRight_le (hKl.trans hl') (show 0 ≤ X/2 by linarith)
 nlinarith only [h₁, h₂]
lemma eventually_endpt_wted_error {ι:Type*} [Fintype ι] [DecidableEq ι] {W L:ℕ}
   (hW:0 < W) (hbv:HasBombieriVinogradov) (c:(ι → Fin L) → ℝ)
   {η:ℝ} (hη₀:(1/2:ℝ) ≤ η) (hη₁:η ≤ 1) (v:ℕ) :
   ∀ᶠ X:ℝ in atTop,
     let R:= sieveRad X;
     let t:= η*X+(v:ℝ);
     (coeffBound c*eulerProd W R^Fintype.card ι)^2 *
       (∑ s ∈ (univF:Finset (Finset (sifted W R))).filter
         (fun s => (subProd s:ℝ) ≤ R^2),
         (Fintype.card (Finset ι × Finset ι):ℝ)^s.card *
         worstErr t (W*subProd s)) ≤ X/2:= by
 classical
 let k:= Fintype.card ι
 let K:= Fintype.card (Finset ι × Finset ι)
 let j:= 2*k+2
 let d:= K^2
 let C:= coeffBound c
 have hC:0 ≤ C:= (coeffBound_pos c).le
 obtain ⟨A₀, hA₀, hEuler⟩:= exists_sieveEulerProduct_log_bound hW
 obtain ⟨B, Cbv, hCbv, hbound⟩:= wted_ap_from_bv hbv d j
 let D:= (1/(W.totient:ℝ))*A₀^d
 have hD:0 ≤ D:= by dsimp [D]; positivity
 let N:= sqrtR (3*Cbv*D)
 let Tail:= (C*A₀^k)^2*N
 have hTail:0 ≤ Tail:= by dsimp [Tail, N]; positivity
 have hη:0 < η:= by linarith
 have ht:= tendsto_endpt hη v
 have hlog:= tendsto_log_atTop.comp ht
 filter_upwards [eventually_sieveRadius_geometry, eventually_ge_atTop ((v:ℝ)+1),
   eventual_bv_sieve_cutoff hW B hη₀ v, ht.eventually_ge_atTop 2,
   hlog.eventually_ge_atTop 1, hlog.eventually_ge_atTop (4*Tail)] with X hgeom hX hcut ht₂ hlog₁ hlogTail
 dsimp only [Function.comp_apply] at ht₂ hlog₁ hlogTail
 dsimp only
 let R:= sieveRad X
 let T:= sifted W R
 let A:= eulerProd W R
 let t:ℝ:= η*X+v
 let Z:= (univF:Finset (Finset T)).filter (fun s => (subProd s:ℝ) ≤ R^2)
 let Q:= ⌊(W:ℝ)*R^(2:ℕ)⌋₊
 let q:Finset T → ℕ:= fun s => W*subProd s
 let w:Finset T → ℝ:= fun s => (K:ℝ)^s.card
 have hX₀:0 ≤ X:= by linarith [cast_nonneg (α:= ℝ) v]
 have ht₀:0 ≤ t:= by linarith only [ht₂]
 have htX:t ≤ 2*X:= by
   dsimp only [t]
   have hmul:= mulRight_le hη₁ hX₀
   linarith only [hmul, hX]
 have hRt:R ≤ t:= hgeom.2.trans (by
   dsimp [t]
   nlinarith [mul_nonneg (sub_nonneg.mpr hη₀) hX₀, cast_nonneg (α:= ℝ) v])
 have hA:0 ≤ A:= zero_le_one.trans (sieveEulerProduct_ge_one W R)
 have hAbound:A ≤ A₀*realLog t:= (hEuler R hgeom.1).trans
   (mulLeft_le (log_le_log (by linarith only [hgeom.1]) hRt) hA₀.le)
 have hp:∀ p ∈ T, p.Prime:= fun p hp => sifted_prime hp
 have hnot:∀ p ∈ T, ¬ p ∣ W:= fun p hp => sifted_not_dvd hp
 have hinj:Injective q:= fun s t he =>
   subsetProd_injective hp (Nat.eq_of_mul_eq_mul_left hW he)
 have hmap:∀ s ∈ Z, q s ∈ IccF 1 Q:= by
   intro s hs
   have hp₀:0 < subProd s:= prod_pos (fun p _ => (hp p p.2).pos)
   refine memIccF.mpr ⟨mul_posN hW hp₀, le_floor ?_⟩
   change (↑(W*subProd s):ℝ) ≤ _
   rw [cast_mul]
   exact mulLeft_le (mem_filter.mp hs).2 (cast_nonneg W)
 have htot:= phi_moment_subsets_le hW hp hnot K Z
 rw [sieveEulerProduct_subtype] at htot
 have htotal:∑ s ∈ Z, (w s)^2/((q s).totient:ℝ) ≤ D*realLog t^d :=
   htot.trans (by
     calc
       _ ≤ (1/(W.totient:ℝ))*(A₀*realLog t)^d :=
         mulLeft_le (pow_le_pow_left₀ hA hAbound _) (by positivity)
       _ = _:= by dsimp [D]; rw [mul_pow]; ring)
 have hBV:∑ s ∈ Z, w s*worstErr t (q s) ≤ N*(t/(realLog t)^j) :=
   hbound Z q w ht₂ hlog₁ hcut.1 hcut.2 hinj.injOn hmap hD htotal
 have hE:0 ≤ ∑ s ∈ Z, w s*worstErr t (q s) :=
   sum_nonneg (fun s _ => mul_nonneg (pow_nonneg (cast_nonneg K) _) (worstAPError_nonneg _ _))
 have hcoef:(C*A^k)^2 ≤ (C*(A₀*realLog t)^k)^2 :=
   pow_le_pow_left₀ (mul_nonneg hC (pow_nonneg hA _))
     (mulLeft_le (pow_le_pow_left₀ hA hAbound _) hC) 2
 change (C*A^k)^2*(∑ s ∈ Z, w s*worstErr t (q s)) ≤ X/2
 calc
   _ ≤ (C*(A₀*realLog t)^k)^2*(N*(t/(realLog t)^j)) :=
     mul_le_mul hcoef hBV hE (sq_nonneg _)
   _ = Tail*(t/realLog t^2):= bv_coeff_cancellation (by linarith) k
   _ ≤ _:= endpt_error_arith hX₀ ht₀ htX hlog₁ hTail hlogTail
lemma eventually_observed_some_error {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν L:ℕ}
   (hW:0 < W) (hL:0 < L) (hbv:HasBombieriVinogradov)
   (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W)
   (hsep:∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) (m:ι) :
   ∀ᶠ X:ℝ in atTop,
     |momentAt W ν X c h (some m) -
       (X/2/(W.totient:ℝ)) *
       modelMoment W (sieveRad X) (boxArrayWt (sieveRad X) c) (some m)| ≤ X:= by
 classical
 have he₁:= eventually_endpt_wted_error hW hbv c (η:= 1) (by norm_num) le_rfl (h m)
 have he₂:= eventually_endpt_wted_error hW hbv c (η:= 1/2) le_rfl (by norm_num) (h m)
 filter_upwards [eventually_sieveRadius_geometry, eventually_ge_atTop (0:ℝ), he₁, he₂]
   with X hgeom hX he₁ he₂
 dsimp only at he₁ he₂
 let R:= sieveRad X
 let T:= sifted W R
 let coeff:= expandedWt (fun p:T => (p:ℕ)) (boxArrayWt R c)
 let S:Finset (T → Finset ι):= univF.filter (fun d => coeff d ≠ 0)
 let F:= (coeffBound c*eulerProd W R^Fintype.card ι)^2
 have hR1:1 ≤ R:= one_le_two.trans hgeom.1
 have hp:∀ p ∈ T, Nat.Prime p:= fun p hp => sifted_prime hp
 have hs:∀ d ∈ S, (subProd (selPrimes d):ℝ) ≤ R:= fun d hd =>
   (expandedSieveWt_support (fun p hp' => (hp p hp').pos)
     (boxArrayWt R c) R (fun _ hr => boxArrayWt_support (fun p hp' => (hp p hp').pos)
       hL hR1 c hc hr) (mem_filter.mp hd).2).2
 have hs₁:= sel_pair_sum_by_mod (fun p hp' => (hp p hp').pos) S W hs
   (worstErr (X+h m)) (worstAPError_nonneg _)
 have hs₂:= sel_pair_sum_by_mod (fun p hp' => (hp p hp').pos) S W hs
   (worstErr (X/2+h m)) (worstAPError_nonneg _)
 have herror:= apply_observed_error hW h hcop hX hR1 hgeom.2 hsep c (some m)
 dsimp only at herror
 refine herror.trans ?_
 change F*(∑ de ∈ S ×ˢ S,
   (worstErr (X+h m) (selMod W (fun p => de.1 p ∪ de.2 p)) +
   worstErr (X/2+h m) (selMod W (fun p => de.1 p ∪ de.2 p)))) ≤ X
 rw [sum_add_distrib, mul_add]
 rw [one_mul] at he₁
 rw [show (1/2:ℝ)*X = X/2 by ring] at he₂
 have hF:0 ≤ F:= sq_nonneg _
 have hb₁:= (mulLeft_le hs₁ hF).trans he₁
 have hb₂:= (mulLeft_le hs₂ hF).trans he₂
 linarith only [hb₁, hb₂]
def sieveMomentScale {ι:Type*} [Fintype ι] (W L:ℕ) (X:ℝ)
   (m:Option ι):ℝ :=
 (X/2/m.elim (W:ℝ) (fun _ => (W.totient:ℝ))) *
   boxScale W L (sieveRad X)^sieveDegree m
lemma sieveMomentScale_ratio {ι:Type*} [Fintype ι] {W L:ℕ}
   (hW:0 < W) (hL:0 < L) {X:ℝ} (hX:0 < X) (m:ι) :
   sieveMomentScale W L X (some m) =
   sieveMomentScale W L X (none:Option ι)*(realLog X/(8*(L:ℝ))):= by
 have hW':(W:ℝ) ≠ 0:= cast_ne_zero.mpr hW.ne'
 have hφ:(W.totient:ℝ) ≠ 0:= cast_ne_zero.mpr (totient_pos.mpr hW).ne'
 have hL':(L:ℝ) ≠ 0:= cast_ne_zero.mpr hL.ne'
 simp only [sieveMomentScale, sieveDegree, Option.elim_some, Option.elim_none, Nat.add_zero, pow_succ]
 have he:boxScale W L (sieveRad X) =
     ((W.totient:ℝ)/W)*(realLog X/(8*(L:ℝ))):= by
   unfold boxScale sieveRad
   rw [log_rpow hX]
   field_simp
 rw [he]
 field_simp
lemma combine_model_and_observed {e X α U a b c:ℝ} {d:ℕ}
   (hα:0 ≤ α) (hU:0 < U) (hX:X ≤ e*(α*U^d))
   (hab:|a-α*b| ≤ X) (hbc:|b/U^d-c| ≤ e) :
   (c-2*e)*(α*U^d) ≤ a ∧ a ≤ (c+2*e)*(α*U^d):= by
 have hU':0 < U^d:= pow_pos hU _
 obtain ⟨hl, hu⟩:= abs_le.mp hbc
 have hlo:(c-e)*U^d ≤ b:= (le_div_iff₀ hU').mp (by linarith)
 have hhi:b ≤ (c+e)*U^d:= (div_le_iff₀ hU').mp (by linarith)
 have hlo':= mulLeft_le hlo hα
 have hhi':= mulLeft_le hhi hα
 obtain ⟨hal, hau⟩:= abs_le.mp hab
 constructor <;> nlinarith only [hlo', hhi', hal, hau, hX]
lemma eventually_sieve_moment_between {ι:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
   {W ν L:ℕ} (hW:0 < W) (hL:0 < L) (hbv:HasBombieriVinogradov)
   (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W)
   (hsep:∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) {ε:ℝ} (hε:0 < ε)
   (hmodel:∀ᶠ R:ℝ in atTop, ∀ m:Option ι,
     |modelMoment W R (boxArrayWt R c) m/boxScale W L R^sieveDegree m -
       boxPoly c m (fun _ => 1)| ≤ ε) :
   ∀ᶠ X:ℝ in atTop, ∀ m:Option ι,
     (boxPoly c m (fun _ => 1)-2*ε)*sieveMomentScale W L X m
       ≤ momentAt W ν X c h m ∧
     momentAt W ν X c h m
       ≤ (boxPoly c m (fun _ => 1)+2*ε)*sieveMomentScale W L X m:= by
 let U:ℝ → ℝ:= fun X => boxScale W L (sieveRad X)
 have hU:= (tendsto_boxScale_atTop hW hL).comp tendsto_sieveRadius
 have hobs:∀ᶠ X:ℝ in atTop, ∀ m:Option ι,
     |momentAt W ν X c h m -
       (X/2/m.elim (W:ℝ) (fun _ => (W.totient:ℝ))) *
         modelMoment W (sieveRad X) (boxArrayWt (sieveRad X) c) m| ≤ X:= by
   apply eventually_all.mpr
   intro m
   cases m with
   | none => exact eventually_observed_none_error hW hL h hcop hsep c hc
   | some m => exact eventually_observed_some_error hW hL hbv h hcop hsep c hc m
 filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_sieveRadius.eventually hmodel,
   hU.eventually_ge_atTop (1:ℝ), hU.eventually_ge_atTop (2*(W:ℝ)/ε), hobs]
   with X hX hb hU₁ hU₂ ha
 intro m
 let P:= m.elim (W:ℝ) (fun _ => (W.totient:ℝ))
 have hP:0 < P:= by
   cases m
   · exact cast_posN.mpr hW
   · exact cast_posN.mpr (totient_pos.mpr hW)
 have hPW:P ≤ (W:ℝ):= by
   cases m
   · exact le_rfl
   · exact cast_le.mpr (Nat.totient_le W)
 have hdeg:1 ≤ sieveDegree m:= by
   have hk:= Fintype.card_pos_iff.mpr (inferInstance:Nonempty ι)
   unfold sieveDegree
   omega
 have hUpos:0 < U X:= lt_of_lt_of_le zero_lt_one hU₁
 have hpow:U X ≤ U X^sieveDegree m :=
   (pow_one (U X)).symm.trans_le (pow_le_pow_right₀ hU₁ hdeg)
 have hεpow:2*P ≤ ε*U X^sieveDegree m:= by
   have h₁:2*(W:ℝ) ≤ U X*ε:= (div_le_iff₀ hε).mp hU₂
   have h₂:= mulRight_le hpow hε.le
   have h₃:= mulLeft_le hPW (by norm_num:(0:ℝ) ≤ 2)
   linarith only [h₁, h₂, h₃]
 have hα:0 ≤ X/2/P:= div_nonneg
   (div_nonneg hX.le (show (0:ℝ) ≤ 2 by norm_num)) hP.le
 have hXs:X ≤ ε*(X/2/P*U X^sieveDegree m):= by
   have hh:= mulLeft_le hεpow hα
   have he:X/2/P*(2*P) = X:= by
     calc
       _ = (X/2*2/P)*P:= by ring
       _ = X/2*2:= div_mul_cancel₀ _ hP.ne'
       _ = X:= by ring
   rw [he] at hh
   exact hh.trans_eq (by ring)
 exact combine_model_and_observed hα hUpos hXs (ha m) (hb m)
lemma maynard_moment_gap_algebra {r I J L s ℓ b c:ℝ}
   (hr:0 ≤ r) (hI:0 < I) (hL:0 < L) (hs:0 < s) (hℓ:0 < ℓ)
   (hJ:128*(r+1)*I < J/L) (hb:b ≤ 2*I*s)
   (hc:(J/2)*(s*(ℓ/(8*L))) ≤ c) :
   r*(2*ℓ)*b < c:= by
 have hfac:0 < s*ℓ:= mul_pos hs hℓ
 have hj:4*r*I < (J/L)/16:= by nlinarith only [hJ, hI, mul_nonneg hr hI.le]
 have hh:= mul_lt_mul_of_pos_right hj hfac
 have he:(J/L)/16*(s*ℓ) = (J/2)*(s*(ℓ/(8*L))):= by ring
 calc
   _ ≤ (r*(2*ℓ))*(2*I*s) :=
     mulLeft_le hb (mul_nonneg hr (by positivity))
   _ = (4*r*I)*(s*ℓ):= by ring
   _ < (J/2)*(s*(ℓ/(8*L))):= hh.trans_eq he
   _ ≤ _:= hc
lemma small_error_budget {k:ℕ} {I:ℝ} (hI:0 < I) :
   ∃ ε:ℝ, 0 < ε ∧ 2*ε ≤ I ∧ (k:ℝ)*(2*ε) ≤ I/2:= by
 have hk:(0:ℝ) ≤ k:= cast_nonneg k
 let ε:= I/(4*((k:ℝ)+1))
 have hden:(0:ℝ) < 4*((k:ℝ)+1):= by linarith
 refine ⟨ε, div_pos hI hden, ?_, ?_⟩
 · change 2*(I/(4*((k:ℝ)+1))) ≤ I
   rw [← mul_div_assoc, div_le_iff₀ hden]
   nlinarith [mul_nonneg hk hI.le]
 · change (k:ℝ)*(2*(I/(4*((k:ℝ)+1)))) ≤ I/2
   rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hden]
   ring_nf
   linarith

-- Pintz rational-shift consecutive-prime extension of MaynardH2 (Credit: @ordinarybob)

lemma exists_maynard_wts_ge2 (M_target:ℝ) :
    ∃ (k L:ℕ) (_:2 ≤ k) (hL:1 ≤ L) (c:(Fin k → Fin L) → ℝ),
      (∀ a, 0 ≤ c a) ∧
      (∀ a, L < ∑ i:Fin k, ((a i).val+1) → c a = 0) ∧
      0 < ∑ a:Fin k → Fin L, (c a)^2 ∧
      M_target*(∑ a:Fin k → Fin L, (c a)^2) <
        (1/(L:ℝ))*∑ m:Fin k,
          ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL⟩),
            (∑ b:Fin L, c (update a m b))^2 := by
  let n:ℕ := max 2 (ceil (16*max M_target 0+32))
  let B:ℕ := 2^n
  have hn2:2 ≤ n := le_max_left _ _
  have hB4:4 ≤ B := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^n := Nat.pow_le_pow_right (by norm_num) hn2
  have hS1_gt:8*max M_target 0+16 < ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ) := by
    have h1 := harm_pow_two_ge n
    have h2:16*max M_target 0+32 ≤ (n:ℝ) := by
      calc 16*max M_target 0+32
          ≤ (ceil (16*max M_target 0+32):ℝ) := le_ceil _
        _ ≤ (n:ℝ) := by exact_mod_cast le_max_right 2 _
    linarith
  let k:ℕ := 4*B
  let L:ℕ := ceil (2*(k:ℝ) *
    ((∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)) /
     (∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2)))+B
  obtain ⟨_, hL1, c, hc⟩ := maynard_wts_from_params M_target B k L hB4 rfl hS1_gt rfl
  exact ⟨k, L, by omega, hL1, c, hc⟩

-- ### Block 1: Prime-weighted local kernel & model moment upper bound for general shifts

def pairMeanPrime {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) (d e:Finset ι):ℝ :=
  if d ∪ e = ∅ then 1
  else if (d ∪ e).card = 1 ∧ sieveMask m (d ∪ e) = d ∪ e then (p-1)⁻¹ else 0

def sieveKernelPrime {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) (ab:Finset ι × Finset ι):ℝ :=
  if ab.1.card ≤ 1 ∧ ab.2.card ≤ 1 then
    let a := sieveMask m ab.1
    let b := sieveMask m ab.2
    ((p-1)⁻¹)^(ab.1.card+ab.2.card) *
      (1+(p^2*(a ∩ b).card-p*(a.card+b.card:ℕ))/(p-1))
  else 0

lemma pairMeanPrime_empty {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) :
    pairMeanPrime p m (∅:Finset ι) ∅ = 1 := by simp [pairMeanPrime]

lemma pairMeanPrime_union {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) (d e:Finset ι) :
    pairMeanPrime p m d e = pairMeanPrime p m (d ∪ e) ∅ := by
  simp only [pairMeanPrime, Finset.union_empty]

lemma pairMeanPrime_union_singleton {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
    {d e:Finset ι} {i:ι} (h:d ∪ e = {i}) :
    pairMeanPrime p m d e = if some i = m then 0 else (p-1)⁻¹ := by
  unfold pairMeanPrime
  rw [h, sieveMask_singleton]
  by_cases hi:some i = m <;> simp [hi]

lemma pairMeanPrime_two {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) {i j:ι} (hij:i ≠ j) :
    pairMeanPrime p m {i} {j} = 0 := by
  have htwo:({i} ∪ {j}:Finset ι).card = 2 := by
    rw [Finset.singleton_union, Finset.card_insert_of_notMem (by simpa using hij)]
    simp
  have he:({i} ∪ {j}:Finset ι) ≠ ∅ := fun h => by simp [h] at htwo
  unfold pairMeanPrime
  rw [if_neg he, if_neg (fun h => by have := h.1; omega)]

lemma local_kernel_as_coeff_sum_prime {ι:Type*} [Fintype ι] [DecidableEq ι]
    (p:ℝ) (m:Option ι) (a b:Finset ι) :
    (∑ d:Finset ι, ∑ e:Finset ι, sieveCoeff p a d*sieveCoeff p b e *
      pairMeanPrime p m d e) = sieveKernelPrime p m (a, b) := by
  classical
  by_cases ha:a.card ≤ 1
  · by_cases hb:b.card ≤ 1
    · let M := pairMeanPrime p m
      let C := sieveCoeff (ι := ι) p
      have hsum:(∑ d:Finset ι, ∑ e:Finset ι, C a d*C b e*M d e) =
          ∑ d:Finset ι, C a d*(∑ e:Finset ι, C b e*M d e) := by
        refine sum_congr rfl (fun d _ => ?_)
        simp only [mul_sum, mul_assoc]
      change (∑ d:Finset ι, ∑ e:Finset ι, C a d*C b e*M d e) = _
      rw [hsum]
      rcases card_le_one_cases ha with (rfl | ⟨i, rfl⟩) <;>
        rcases card_le_one_cases hb with (rfl | ⟨j, rfl⟩)
      · cases m <;> simp [C, M, localSieveCoeff_empty, pairMeanPrime_empty, sieveKernelPrime, sieveMask]
      · dsimp only [C, M]
        rw [localSieveCoeff_empty, localSieveCoeff_singleton, pairMeanPrime_empty,
          pairMeanPrime_union_singleton p m (by simp:(∅:Finset ι) ∪ {j} = {j})]
        by_cases h:some j = m
        · simp [sieveKernelPrime, sieveMask_singleton, h,
            show sieveMask m (∅:Finset ι) = ∅ by cases m <;> simp [sieveMask],
            div_eq_mul_inv]
        · simp [sieveKernelPrime, sieveMask_singleton, h,
            show sieveMask m (∅:Finset ι) = ∅ by cases m <;> simp [sieveMask],
            div_eq_mul_inv]; ring_nf; simp
      · dsimp only [C, M]
        rw [localSieveCoeff_singleton]
        simp_rw [localSieveCoeff_empty]
        rw [pairMeanPrime_empty,
          pairMeanPrime_union_singleton p m (by simp:({i}:Finset ι) ∪ ∅ = {i})]
        by_cases h:some i = m
        · simp [sieveKernelPrime, sieveMask_singleton, h,
            show sieveMask m (∅:Finset ι) = ∅ by cases m <;> simp [sieveMask],
            div_eq_mul_inv]
        · simp [sieveKernelPrime, sieveMask_singleton, h,
            show sieveMask m (∅:Finset ι) = ∅ by cases m <;> simp [sieveMask],
            div_eq_mul_inv]; ring_nf; simp
      · dsimp only [C, M]
        rw [localSieveCoeff_singleton]
        simp_rw [localSieveCoeff_singleton]
        rw [pairMeanPrime_empty,
          pairMeanPrime_union_singleton p m (by simp:(∅:Finset ι) ∪ {j} = {j}),
          pairMeanPrime_union_singleton p m (by simp:({i}:Finset ι) ∪ ∅ = {i})]
        by_cases hij:i = j
        · subst j
          rw [pairMeanPrime_union_singleton p m (by simp:({i}:Finset ι) ∪ {i} = {i})]
          by_cases hi:some i = m
          · simp [sieveKernelPrime, sieveMask_singleton, hi, div_eq_mul_inv, pow_succ]
          · simp [sieveKernelPrime, sieveMask_singleton, hi, div_eq_mul_inv, pow_succ]; ring
        · rw [pairMeanPrime_two p m hij]
          by_cases hi:some i = m <;> by_cases hj:some j = m
          · exact (hij (Option.some.inj (hi.trans hj.symm))).elim
          all_goals (simp [sieveKernelPrime, sieveMask_singleton, hi, hj, Ne.symm hij,
            div_eq_mul_inv, pow_succ]; ring)
    · simp [sieveCoeff, sieveKernelPrime, hb]
  · simp [sieveCoeff, sieveKernelPrime, ha]

lemma expanded_modelMoment_eq_kernel_prime {β ι:Type*} [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (p:β → ℝ) (y:(β → Finset ι) → ℝ) (m:β → Option ι) :
    (∑ d:β → Finset ι, ∑ e:β → Finset ι,
      expandedWt p y d*expandedWt p y e *
        ∏ j:β, pairMeanPrime (p j) (m j) (d j) (e j)) =
      ∑ a:β → Finset ι × Finset ι, y (fun j => (a j).1)*y (fun j => (a j).2) *
        ∏ j:β, sieveKernelPrime (p j) (m j) (a j) := by
  classical
  rw [← Fintype.sum_prod_type' (fun (d e:β → Finset ι) =>
    expandedWt p y d*expandedWt p y e *
      ∏ j:β, pairMeanPrime (p j) (m j) (d j) (e j))]
  calc
    (∑ d:(β → Finset ι) × (β → Finset ι), expandedWt p y d.1 *
      expandedWt p y d.2*∏ j:β, pairMeanPrime (p j) (m j) (d.1 j) (d.2 j)) =
        ∑ z:β → Finset ι × Finset ι,
          expandedWt p y (fun j => (z j).1)*expandedWt p y (fun j => (z j).2) *
            ∏ j:β, pairMeanPrime (p j) (m j) (z j).1 (z j).2 :=
      sum_equivT (sievePairEquiv β ι) _ _ (fun _ => rfl)
    _ = ∑ r:β → Finset ι, ∑ s:β → Finset ι, y r*y s *
        ∏ j:β, sieveKernelPrime (p j) (m j) (r j, s j) := by
      unfold expandedWt
      rw [integrate_two_product_wts y y
        (fun j r (z:Finset ι × Finset ι) => sieveCoeff (p j) r z.1)
        (fun j s (z:Finset ι × Finset ι) => sieveCoeff (p j) s z.2)
        (fun j z => pairMeanPrime (p j) (m j) z.1 z.2)]
      refine sum_congr rfl (fun r _ => sum_congr rfl (fun s _ => ?_))
      congr 1
      refine prod_congr rfl (fun j _ => ?_)
      rw [sum_prod_type]
      exact local_kernel_as_coeff_sum_prime (p j) (m j) (r j) (s j)
    _ = _ := by
      rw [← Fintype.sum_prod_type' (fun (r s:β → Finset ι) =>
        y r*y s*∏ j:β, sieveKernelPrime (p j) (m j) (r j, s j))]
      exact sum_equivT (sievePairEquiv β ι) _ _ (fun _ => rfl)

lemma sieveKernelPrime_sub_diagonal_le {ι:Type*} [DecidableEq ι]
    {p:ℝ} (hp:3 ≤ p) (m:Option ι) (ab:Finset ι × Finset ι) :
    |sieveKernelPrime p m ab-sieveDiag ((p-1)⁻¹) m ab| ≤
      2*(((p-1)⁻¹)^(2:ℕ)) := by
  obtain ⟨a, b⟩ := ab
  let w := (p-1)⁻¹
  let a' := sieveMask m a
  let b' := sieveMask m b
  have hq:0 < p-1 := by linarith
  have hw₀:0 < w := inv_pos.mpr hq
  have hw₁:w ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have ha:a'.card ≤ a.card := card_le_cardF (sieveMask_subset _ _)
  have hb:b'.card ≤ b.card := card_le_cardF (sieveMask_subset _ _)
  have hia:(a' ∩ b').card ≤ a'.card := card_le_cardF Finset.inter_subset_left
  have hib:(a' ∩ b').card ≤ b'.card := card_le_cardF Finset.inter_subset_right
  have hsquare:0 ≤ w^2 := sq_nonneg w
  change |(if a.card ≤ 1 ∧ b.card ≤ 1 then
      w^(a.card+b.card) *
        (1+(p^2*(a' ∩ b').card-p*(a'.card+b'.card:ℕ))/(p-1))
      else 0) -
    (if a' = b' then w^(a.card+b.card-a'.card) else 0)| ≤ 2*w^2
  by_cases hvalid:a.card ≤ 1 ∧ b.card ≤ 1
  · rw [if_pos hvalid]
    obtain hzero | hone | htwo:a'.card+b'.card = 0 ∨ a'.card+b'.card = 1 ∨
        a'.card+b'.card = 2 := by omega
    · have ha₀:a'.card = 0 := by omega
      have hb₀:b'.card = 0 := by omega
      have he:a' = b' := (Finset.card_eq_zero.mp ha₀).trans (Finset.card_eq_zero.mp hb₀).symm
      have hi:(a' ∩ b').card = 0 := by omega
      rw [hzero, hi, if_pos he, ha₀]
      simp only [cast_zero, mul_zero, sub_self, zero_div, add_zero, mul_one, Nat.sub_zero, abs_zero]
      linarith only [hsquare]
    · have hi:(a' ∩ b').card = 0 := by omega
      have he:a' ≠ b' := by intro he; rw [he] at hone; omega
      simp only [hone, hi, cast_one, cast_zero, mul_zero, mul_one, zero_sub,
        if_neg he, sub_zero, abs_mul, abs_of_pos (pow_pos hw₀ _)]
      have hcoef:|1+-p/(p-1)| ≤ w := by
        have heq:1+-p/(p-1) = -(p-1)⁻¹ := by
          field_simp [hq.ne']
          ring
        rw [heq, abs_neg, abs_of_pos hw₀]
      have hexp:2 ≤ a.card+b.card+1 := by omega
      calc
        _ ≤ w^(a.card+b.card)*w := mulLeft_le hcoef (by positivity)
        _ = w^(a.card+b.card+1) := (pow_succ _ _).symm
        _ ≤ w^2 := pow_le_pow_of_le_one hw₀.le hw₁ hexp
        _ ≤ _ := by linarith
    · have ha₁:a'.card = 1 := by omega
      have hb₁:b'.card = 1 := by omega
      have hab:a.card+b.card = 2 := by omega
      rw [htwo, hab, ha₁]
      norm_num only [Nat.reduceSubDiff, pow_one, Nat.cast_ofNat]
      by_cases he:a' = b'
      · have hi:(a' ∩ b').card = 1 := by rw [he, Finset.inter_self, hb₁]
        rw [if_pos he, hi, cast_one, mul_one]
        have hwi:w^2*(p-1) = w := by
          unfold w
          field_simp [hq.ne']
        have heq:w^2*(1+(p^2-p*2)/(p-1))-w =
            w^2*(1+(p^2-p*2)/(p-1)-(p-1)) := by
          rw [mul_sub, hwi]
        rw [heq, abs_mul, abs_of_nonneg hsquare]
        have hcoef:|1+(p^2-p*2)/(p-1)-(p-1)| ≤ 1 := by
          have heq':1+(p^2-p*2)/(p-1)-(p-1) = (p-2)/(p-1) := by
            field_simp [hq.ne']
            ring
          rw [heq', abs_of_nonneg (div_nonneg (by linarith) hq.le)]
          exact (div_le_one₀ hq).mpr (by linarith)
        exact (mulLeft_le hcoef hsquare).trans (by linarith)
      · have hi:(a' ∩ b').card = 0 := by
          by_contra h
          have hi₁:(a' ∩ b').card = 1 := by omega
          exact he ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega :
            a'.card ≤ (a' ∩ b').card)).symm.trans
            (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega :
              b'.card ≤ (a' ∩ b').card)))
        rw [if_neg he, hi, cast_zero, mul_zero, zero_sub, sub_zero, abs_mul, abs_of_nonneg hsquare]
        have hratio:1 ≤ p/(p-1) ∧ p/(p-1) ≤ 3/2 := by
          exact ⟨(le_div_iff₀ hq).mpr (by linarith), (div_le_iff₀ hq).mpr (by linarith)⟩
        have hcoef:|1+-(p*2)/(p-1)| ≤ 2 := by
          rw [neg_div, mul_comm p (2:ℝ), mul_div_assoc, abs_le]
          constructor <;> linarith [hratio.1, hratio.2]
        simpa only [mul_comm (w^2)] using mulLeft_le hcoef hsquare
  · rw [if_neg hvalid]
    by_cases he:a' = b'
    · have hexp:2 ≤ a.card+b.card-a'.card := by
        rw [← he] at hb
        omega
      rw [if_pos he, zero_sub, abs_neg, abs_of_pos (pow_pos hw₀ _)]
      exact (pow_le_pow_of_le_one hw₀.le hw₁ hexp).trans (by linarith)
    · rw [if_neg he, sub_zero, abs_zero]
      positivity

def modelMomentPrime {ι:Type*} [Fintype ι] [DecidableEq ι]
    (W:ℕ) (R:ℝ) (y:(sifted W R → Finset ι) → ℝ) (m:sifted W R → Option ι):ℝ :=
  ∑ a:sifted W R → Finset ι × Finset ι, y (fun p => (a p).1)*y (fun p => (a p).2) *
    ∏ p:sifted W R, sieveKernelPrime (p:ℕ) (m p) (a p)

lemma modelMomentPrime_abs_le {ι:Type*} [Fintype ι] [DecidableEq ι]
    {D W:ℕ} (hD:2 ≤ D) (hWD:∀ p ≤ D, p.Prime → p ∣ W) (R:ℝ)
    (y:(sifted W R → Finset ι) → ℝ) {C:ℝ} (hC:0 ≤ C) (hy:∀ a, |y a| ≤ C)
    (m:sifted W R → Option ι) :
    |modelMomentPrime W R y m| ≤
      C^2*Real.exp (8*(Fintype.card (Finset ι × Finset ι):ℝ)/(D:ℝ)) *
        (∏ p ∈ (univF:Finset (sifted W R)).filter (fun p => (m p).isSome), (1+localWt p)) *
        eulerProd W R ^ Fintype.card ι := by
  classical
  let T := sifted W R
  let K:ℝ := Fintype.card (Finset ι × Finset ι)
  let v:(T → Finset ι × Finset ι) → ℝ := fun a => y (fun p => (a p).1)*y (fun p => (a p).2)
  have hv:∀ a, |v a| ≤ C^2 := by
    intro a
    dsimp only [v]
    rw [abs_mul, pow_two]
    exact mul_le_mul (hy _) (hy _) (abs_nonneg _) hC
  let b:T → ℝ := fun p => (1+localWt p)^(Fintype.card ι+(m p).elim 0 (fun _ => 1))
  let δ:T → ℝ := fun p => ∑ ab:Finset ι × Finset ι,
    |sieveKernelPrime (p:ℕ) (m p) ab-sieveDiag (localWt p) (m p) ab|
  have hb₁:∀ p:T, 1 ≤ b p := fun p =>
    one_le_pow₀ (by linarith [localWt_nonneg (sifted_prime p.2)])
  have hb_eq:∀ p:T, b p = ∑ ab:Finset ι × Finset ι, |sieveDiag (localWt p) (m p) ab| :=
    fun p => (sieveDiagonal_mass (localWt_nonneg (sifted_prime p.2)) (m p)).symm
  have hdiff := abs_sum_kernel_difference_le (ι := T) (α := fun _ => Finset ι × Finset ι)
    (fun p => sieveKernelPrime (p:ℕ) (m p)) (fun p => sieveDiag (localWt p) (m p))
    v (C^2) (sq_nonneg C) hv b δ hb_eq (fun _ => rfl) hb₁
  have hδ:∑ p:T, δ p ≤ 8*K/(D:ℝ) := by
    calc
      _ ≤ ∑ p:T, (2*K)*(localWt p)^2 := by
        refine sum_le_sum (fun p _ => ?_)
        have hprime := sifted_prime p.2
        have hdvd := sifted_not_dvd p.2
        have hgt:D < (p:ℕ) := lt_of_not_ge (fun he => hdvd (hWD p he hprime))
        have hp3:3 ≤ (p:ℕ) := by omega
        calc
          _ ≤ ∑ _ab:Finset ι × Finset ι, 2*(localWt p)^(2:ℕ) :=
            sum_le_sum (fun ab _ => sieveKernelPrime_sub_diagonal_le (by exact_mod_cast hp3) (m p) ab)
          _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
      _ = 2*K*∑ p ∈ T, (localWt p)^2 := by
        rw [← mul_sum]
        exact congrArg (fun x:ℝ => 2*K*x)
          (Finset.sum_subtype T (fun _ => Iff.rfl) (fun p => (localWt p)^2)).symm
      _ ≤ 2*K*(4/(D:ℝ)) := mulLeft_le (siftedPrime_square_tail (by omega) hWD R) (by positivity)
      _ = _ := by ring
  have hdiag:|∑ a:T → Finset ι × Finset ι, v a*∏ p:T, sieveDiag (localWt p) (m p) (a p)| ≤
      C^2*∏ p:T, b p := by
    calc
      _ ≤ ∑ a:T → Finset ι × Finset ι, |v a*∏ p:T, sieveDiag (localWt p) (m p) (a p)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ a:T → Finset ι × Finset ι, C^2*∏ p:T, |sieveDiag (localWt p) (m p) (a p)| := by
        refine sum_le_sum (fun a _ => ?_)
        rw [abs_mul, Finset.abs_prod]
        exact mulRight_le (hv a) (prod_nonneg (fun _ _ => abs_nonneg _))
      _ = C^2*∏ p:T, ∑ ab:Finset ι × Finset ι, |sieveDiag (localWt p) (m p) ab| := by
        rw [← mul_sum, ← prod_sumT (fun (p:T) (ab:Finset ι × Finset ι) => |sieveDiag (localWt p) (m p) ab|)]
      _ = C^2*∏ p:T, b p := by
        congr 1
        exact prod_congr rfl (fun p _ => (hb_eq p).symm)
  have hprod_b:(∏ p:T, b p) =
      (∏ p ∈ (univF:Finset T).filter (fun p => (m p).isSome), (1+localWt p)) *
        eulerProd W R ^ Fintype.card ι := by
    have hpt:∀ p:T, b p =
        (if (m p).isSome then (1+localWt p) else 1)*(1+localWt p)^Fintype.card ι := by
      intro p
      dsimp only [b]
      cases hm:m p with
      | none => simp
      | some i => simp [pow_succ, mul_comm]
    simp_rw [hpt]
    rw [prod_mul_distrib, ← prod_filter, prod_pow, sieveEulerProduct_subtype]
  have hprod_nn:0 ≤ ∏ p:T, b p := prod_nonneg (fun p _ => zero_le_one.trans (hb₁ p))
  have hdiff':|modelMomentPrime W R y m -
      ∑ a:T → Finset ι × Finset ι, v a*∏ p:T, sieveDiag (localWt p) (m p) (a p)| ≤
      C^2*(∏ p:T, b p)*(Real.exp (8*K/(D:ℝ))-1) :=
    hdiff.trans (mulLeft_le (sub_le_sub_right (exp_le_exp.mpr hδ) 1) (mul_nonneg (sq_nonneg C) hprod_nn))
  have htri := abs_add_le
    (modelMomentPrime W R y m -
      ∑ a:T → Finset ι × Finset ι, v a*∏ p:T, sieveDiag (localWt p) (m p) (a p))
    (∑ a:T → Finset ι × Finset ι, v a*∏ p:T, sieveDiag (localWt p) (m p) (a p))
  rw [sub_add_cancel] at htri
  calc
    |modelMomentPrime W R y m|
        ≤ C^2*(∏ p:T, b p)*(Real.exp (8*K/(D:ℝ))-1)+C^2*(∏ p:T, b p) := by
          linarith only [htri, hdiff', hdiag]
    _ = C^2*Real.exp (8*K/(D:ℝ))*(∏ p:T, b p) := by ring
    _ = _ := by rw [hprod_b]; ring

-- ### Block 2: Observed shift moment & uniform Bombieri-Vinogradov error bounds

def shiftMask {ι:Type*} [Fintype ι] [DecidableEq ι] (h:ι → ℕ) (t p:ℕ):Option ι :=
  if hex:∃ i:ι, t % p = h i % p then some hex.choose else none

lemma shiftMask_eq_some {ι:Type*} [Fintype ι] [DecidableEq ι]
    {h:ι → ℕ} {t p:ℕ} {i:ι} (hm:shiftMask h t p = some i) :
    t % p = h i % p := by
  unfold shiftMask at hm
  split_ifs at hm with hex
  have hi:hex.choose = i := Option.some.inj hm
  rw [← hi]
  exact hex.choose_spec

lemma shiftMask_ne_of_ne {ι:Type*} [Fintype ι] [DecidableEq ι]
    {h:ι → ℕ} {t p:ℕ} (hsep:Injective (fun i => h i % p)) {i:ι}
    (hne:some i ≠ shiftMask h t p) :
    h i % p ≠ t % p := by
  intro heq
  apply hne
  have hex:∃ j:ι, t % p = h j % p := ⟨i, heq.symm⟩
  unfold shiftMask
  rw [dif_pos hex]
  congr 1
  exact hsep (heq.trans hex.choose_spec)

def shiftMomentAt {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
    (W ν:ℕ) (X:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ) (t:ℕ):ℝ :=
  ∑ n ∈ sieveInterval W ν X, sieveWtAt W (sieveRad X) c h n^2*primeLog (n+t)

lemma sieve_single_term_est_shift {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν:ℕ}
    (hW:0 < W) (h:ι → ℕ) {t:ℕ} (hcop_t:(ν+t).Coprime W)
    {R x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y) (hRx:R ≤ x)
    (hsep:∀ p ∈ sifted W R, Injective (fun i => h i % p))
    (d:sifted W R → Finset ι) :
    |(∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W]),
      selRootWt h n d*primeLog (n+t)) -
      ((y-x)/(W.totient:ℝ)) *
      (∏ p:sifted W R, pairMeanPrime (p:ℕ) (shiftMask h t p) (d p) ∅)| ≤
      worstErr (y+t) (selMod W d)+worstErr (x+t) (selMod W d) := by
  classical
  let T := sifted W R
  let P := selPrimes d
  let Q := selMod W d
  let I := (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W])
  let e:T ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hp:∀ p ∈ T, p.Prime := fun p hp => sifted_prime hp
  have hn:∀ p ∈ T, ¬ p ∣ W := fun p hp => sifted_not_dvd hp
  by_cases hg:∀ p:T, (d p).card ≤ 1 ∧ sieveMask (shiftMask h t p) (d p) = d p
  · let iₚ:(p:T) → p ∈ P → ι := fun p hp =>
      (nonempty_iff_ne_emptyF.mpr (mem_filter.mp hp).2).choose
    have hip (p:T) (hp:p ∈ P):iₚ p hp ∈ d p :=
      (nonempty_iff_ne_emptyF.mpr (mem_filter.mp hp).2).choose_spec
    let a:ℕ → ℕ := fun p =>
      if hp:p ∈ T then if hs:(⟨p, hp⟩:T) ∈ P then h (iₚ _ hs) else 0 else 0
    have ha (p:T) (hs:p ∈ P):a p = h (iₚ p hs) := by
      unfold a
      rw [dif_pos p.2, dif_pos hs]
    have hQ:Q = W*∏ p ∈ P.map e, p := by
      rw [prod_map]
      rfl
    obtain ⟨z, hz⟩ := exists_sieve_residue (ν := ν) hW (P.map e)
      (fun p hp' => by obtain ⟨p, _, rfl⟩ := mem_map.mp hp'; exact hp p p.2)
      (fun p hp' => by obtain ⟨p, _, rfl⟩ := mem_map.mp hp'; exact hn p p.2) a
    rw [← hQ] at hz
    have hroot:∀ n:ℕ,
        (∀ p:T, ∀ j ∈ d p, (p:ℕ) ∣ n+h j) ↔
          ∀ p ∈ P.map e, p ∣ n+a p := by
      intro n
      constructor
      · intro hh p hp'
        obtain ⟨p, hs, rfl⟩ := mem_map.mp hp'
        change (p:ℕ) ∣ n+a p
        rw [ha p hs]
        exact hh p _ (hip p hs)
      · intro hh p j hj
        have hs:p ∈ P := mem_filter.mpr ⟨mem_univF _, fun h => by simp [h] at hj⟩
        have hdiv := hh p (Finset.mem_map_of_mem _ hs)
        rw [ha p hs] at hdiv
        rwa [card_le_one.mp (hg p).1 _ (hip p hs) _ hj] at hdiv
    have hsum:(∑ n ∈ I, selRootWt h n d*primeLog (n+t)) =
        ∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ z [MOD Q]), primeLog (n+t) := by
      have heq:I.filter (fun n => ∀ p:T, ∀ j ∈ d p, (p:ℕ) ∣ n+h j) =
          (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ z [MOD Q]) := by
        ext n
        simp only [I, mem_filter, hroot, hz, and_assoc]
      simp only [selRootWt, ite_mul, one_mul, zero_mul]
      rw [← sum_filter, heq]
    have hmean:(∏ p:T, pairMeanPrime (p:ℕ) (shiftMask h t p) (d p) ∅) =
        ∏ p ∈ P, ((p:ℝ)-1)⁻¹ := by
      rw [show P = univF.filter (fun p => d p ≠ ∅) from rfl, prod_filter]
      refine prod_congr rfl (fun p _ => ?_)
      by_cases hu:d p = ∅
      · simp [hu, pairMeanPrime_empty]
      · have hc:(d p).card = 1 := le_antisymm (hg p).1
          (Finset.card_pos.mpr (nonempty_iff_ne_emptyF.mpr hu))
        simp [pairMeanPrime, hu, hc, (hg p).2]
    rw [hsum, hmean]
    have hQpos := selMod_pos hW hp d
    have hscale:(y-x)/(W.totient:ℝ)*∏ p ∈ P, ((↑(p:ℕ):ℝ)-1)⁻¹ = (y-x)/(Q.totient:ℝ) := by
      rw [prod_inv_distrib, div_eq_mul_inv, mul_assoc, ← mul_inv]
      congr 1
      rw [show Q = W*subProd P from rfl, phi_selMod hp hn, cast_mul, cast_prod]
      congr 1
      apply congrArg (fun u:ℝ => (W.totient:ℝ)*u)
      exact prod_congr rfl (fun p _ => by rw [cast_subN (hp p p.2).one_le, cast_one])
    rw [hscale]
    apply primeResidueInterval_error hx hxy hQpos
    change (z+t).Coprime Q
    rw [hQ]
    have hzm := (hz z).mp (ModEq.refl _)
    apply sieve_residue_shift_coprime _
      (fun p hp' => by obtain ⟨p, _, rfl⟩ := mem_map.mp hp'; exact hp p p.2)
      (fun p hp' => by obtain ⟨p, _, rfl⟩ := mem_map.mp hp'; exact hn p p.2) a hzm hcop_t
    intro p hs
    obtain ⟨p, hp', rfl⟩ := mem_map.mp hs
    change a p % (p:ℕ) ≠ t % (p:ℕ)
    rw [ha p hp']
    have hi := hip p hp'
    rw [← (hg p).2, sieveMask_mem] at hi
    exact shiftMask_ne_of_ne (hsep p p.2) hi.1
  · obtain ⟨p, hpbad⟩ := not_forall.mp hg
    have hne:d p ≠ ∅ := by
      intro h0
      apply hpbad
      rw [h0]
      cases shiftMask h t p <;> simp [sieveMask]
    have hpzero:pairMeanPrime (p:ℕ) (shiftMask h t p) (d p) ∅ = 0 := by
      simp only [pairMeanPrime, Finset.union_empty, if_neg hne]
      rw [if_neg (fun hh => hpbad ⟨hh.1.le, hh.2⟩)]
    have hzero:∑ n ∈ I, selRootWt h n d*primeLog (n+t) = 0 := by
      refine sum_eq_zero (fun n hnI => ?_)
      by_cases hs:∀ q:T, ∀ i ∈ d q, (q:ℕ) ∣ n+h i
      · rw [selRootWt, if_pos hs, one_mul]
        have hc:(d p).card ≤ 1 := card_le_one.mpr (fun i hi j hj => by
          apply hsep p p.2
          exact ModEq.add_left_cancel' n ((modEq_zero_iff_dvd.mpr (hs p i hi)).trans
            (modEq_zero_iff_dvd.mpr (hs p j hj)).symm))
        have hmask:sieveMask (shiftMask h t p) (d p) ≠ d p := fun he => hpbad ⟨hc, he⟩
        cases hm:shiftMask h t p with
        | none =>
          rw [hm] at hmask
          exact (hmask rfl).elim
        | some j =>
          rw [hm] at hmask
          have hj:j ∈ d p := by
            by_contra hnot
            exact hmask (erase_eq_of_notMem hnot)
          have hdvd_h := hs p j hj
          have hmod_th:t % (p:ℕ) = h j % (p:ℕ) := shiftMask_eq_some hm
          have hdvd_t:(p:ℕ) ∣ n+t := by
            rw [← modEq_zero_iff_dvd]
            have h1:n+t ≡ n+h j [MOD (p:ℕ)] := ModEq.add_left n hmod_th
            exact h1.trans (modEq_zero_iff_dvd.mpr hdvd_h)
          have hnlarge:x < (n:ℝ) :=
            (Nat.floor_lt hx).mp (memIocF.mp (mem_filter.mp hnI).1).1
          have hpR:((p:ℕ):ℝ) ≤ R :=
            (cast_le.mpr (memIocF.mp (mem_of_mem_filter _ p.2)).2).trans
              (floor_le (by
                by_contra! hneg
                have h0 := Nat.floor_eq_zero.mpr (show R < 1 by linarith)
                have hmem := (memIocF.mp (mem_of_mem_filter _ p.2)).2
                have hpos := (hp p p.2).pos
                omega))
          have hlt:(p:ℕ) < n+t := by
            have hpn:(p:ℕ) < n := by exact_mod_cast hpR.trans_lt (hRx.trans_lt hnlarge)
            omega
          have hnprime:¬ (n+t).Prime := by
            intro hprime
            rcases (Nat.dvd_prime hprime).mp hdvd_t with h1 | he
            · exact (hp p p.2).ne_one h1
            · omega
          exact if_neg hnprime
      · rw [selRootWt, if_neg hs, zero_mul]
    rw [hzero, prod_eq_zero (mem_univF p) hpzero, mul_zero, sub_zero, abs_zero]
    exact add_nonneg (worstAPError_nonneg _ _) (worstAPError_nonneg _ _)

set_option maxHeartbeats 1500000 in
lemma apply_observed_shift_error {ι:Type*} [Fintype ι] [DecidableEq ι] {L W ν:ℕ}
    (hW:0 < W) (h:ι → ℕ) {t:ℕ} (hcop_t:(ν+t).Coprime W) {X:ℝ}
    (_hX:0 ≤ X) (hR:1 ≤ sieveRad X) (hRX:sieveRad X ≤ X/2)
    (hsep:∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p))
    (c:(ι → Fin L) → ℝ) :
    let R := sieveRad X;
    let T := sifted W R;
    let coeff := expandedWt (fun p:T => (p:ℕ)) (boxArrayWt R c);
    let S:Finset (T → Finset ι) := univF.filter (fun d => coeff d ≠ 0);
    |shiftMomentAt W ν X c h t -
        ((X/2)/(W.totient:ℝ)) *
        modelMomentPrime W R (boxArrayWt R c) (fun p => shiftMask h t p)| ≤
      (coeffBound c*eulerProd W R^Fintype.card ι)^2 *
        (∑ de ∈ S ×ˢ S,
          (worstErr (X+t) (selMod W (fun p => de.1 p ∪ de.2 p)) +
           worstErr (X/2+t) (selMod W (fun p => de.1 p ∪ de.2 p)))) := by
  classical
  dsimp only
  let R := sieveRad X
  let T := sifted W R
  let C := coeffBound c
  let A := eulerProd W R
  let a := boxArrayWt (T := T) R c
  let coeff := expandedWt (fun p:T => (p:ℕ)) a
  let I := sieveInterval W ν X
  let F := (X/2)/(W.totient:ℝ)
  have hC := (coeffBound_pos c).le
  have hA := (sieveEulerProduct_ge_one W R).trans' zero_le_one
  have ha:∀ d, |coeff d| ≤ C*A^Fintype.card ι := by
    intro d
    change _ ≤ C*eulerProd W R^Fintype.card ι
    rw [← sieveEulerProduct_subtype W R]
    exact expandedSieveWt_abs_le (fun p hp => (sifted_prime hp).two_le)
      a hC (fun r => abs_tupleBoxWt_le hR c hC (abs_coeff_le_bound c) _) d
  let obs:(T → Finset ι) × (T → Finset ι) → ℝ := fun de =>
    ∑ n ∈ I, selRootWt h n (fun p => de.1 p ∪ de.2 p)*primeLog (n+t)
  let pred:(T → Finset ι) × (T → Finset ι) → ℝ := fun de =>
    F*∏ p:T, pairMeanPrime (p:ℕ) (shiftMask h t p) (de.1 p) (de.2 p)
  let err:(T → Finset ι) × (T → Finset ι) → ℝ := fun de =>
    worstErr (X+t) (selMod W (fun p => de.1 p ∪ de.2 p)) +
    worstErr (X/2+t) (selMod W (fun p => de.1 p ∪ de.2 p))
  have he:∀ de, |obs de-pred de| ≤ err de := by
    intro de
    unfold obs pred err
    have he':(∏ p:T, pairMeanPrime (p:ℕ) (shiftMask h t p) (de.1 p) (de.2 p)) =
        ∏ p:T, pairMeanPrime (p:ℕ) (shiftMask h t p) (de.1 p ∪ de.2 p) ∅ :=
      prod_congr rfl (fun p _ => pairMeanPrime_union _ _ _ _)
    rw [he']
    have h1 := sieve_single_term_est_shift hW h hcop_t (show 0 ≤ X/2 by linarith)
      (show X/2 ≤ X by linarith) hRX
      (fun p hp => hsep p (sifted_prime hp) (sifted_not_dvd hp)) (fun p => de.1 p ∪ de.2 p)
    rw [show X-X/2 = X/2 by ring] at h1
    exact h1
  have hexp:shiftMomentAt W ν X c h t =
      ∑ de:(T → Finset ι) × (T → Finset ι), coeff de.1*coeff de.2*obs de := by
    have h1:shiftMomentAt W ν X c h t =
        ∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e*obs (d, e) := by
      unfold shiftMomentAt sieveWtAt
      calc
        _ = ∑ n ∈ I, ∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e *
              (selRootWt h n (fun p => d p ∪ e p)*primeLog (n+t)) := by
          refine sum_congr rfl (fun n _ => ?_)
          rw [pow_two, sieveObservedWt, Finset.sum_mul_sum, sum_mul]
          simp only [sum_mul]
          refine sum_congr rfl (fun d _ => sum_congr rfl (fun e _ => ?_))
          rw [← selRootWt_mul]; ring
        _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl (fun d _ => ?_)
          rw [sum_comm]
          refine sum_congr rfl (fun e _ => ?_)
          rw [mul_sum]
    rw [h1, ← Fintype.sum_prod_type' (fun d e => coeff d*coeff e*obs (d, e))]
  have hpred:F*modelMomentPrime W R a (fun p => shiftMask h t p) =
      ∑ de:(T → Finset ι) × (T → Finset ι), coeff de.1*coeff de.2*pred de := by
    rw [modelMomentPrime, ← expanded_modelMoment_eq_kernel_prime]
    rw [sum_prod_type]
    simp only [mul_sum]
    exact sum_congr rfl (fun d _ => sum_congr rfl (fun e _ => by unfold pred; ring))
  rw [hexp, hpred]
  exact wted_pair_discr coeff obs pred err (mul_nonneg hC (pow_nonneg hA _)) ha he

lemma eventually_endpt_wted_error_uniform {ι:Type*} [Fintype ι] [DecidableEq ι] {W L:ℕ}
    (hW:0 < W) (hbv:HasBombieriVinogradov) (c:(ι → Fin L) → ℝ)
    {η:ℝ} (hη₀:(1/2:ℝ) ≤ η) (hη₁:η ≤ 1) :
    ∀ᶠ X:ℝ in atTop, ∀ v:ℕ, (v:ℝ) ≤ X →
      let R := sieveRad X;
      let t := η*X+(v:ℝ);
      (coeffBound c*eulerProd W R^Fintype.card ι)^2 *
        (∑ s ∈ (univF:Finset (Finset (sifted W R))).filter
          (fun s => (subProd s:ℝ) ≤ R^2),
          (Fintype.card (Finset ι × Finset ι):ℝ)^s.card *
          worstErr t (W*subProd s)) ≤ X/2 := by
  classical
  let k := Fintype.card ι
  let K := Fintype.card (Finset ι × Finset ι)
  let j := 2*k+2
  let d := K^2
  let C := coeffBound c
  have hC:0 ≤ C := (coeffBound_pos c).le
  obtain ⟨A₀, hA₀, hEuler⟩ := exists_sieveEulerProduct_log_bound hW
  obtain ⟨B, Cbv, hCbv, hbound⟩ := wted_ap_from_bv hbv d j
  let D := (1/(W.totient:ℝ))*A₀^d
  have hD:0 ≤ D := by dsimp [D]; positivity
  let N := sqrtR (3*Cbv*D)
  let Tail := (C*A₀^k)^2*N
  have hTail:0 ≤ Tail := by dsimp [Tail, N]; positivity
  have hW':(0:ℝ) < W := cast_posN.mpr hW
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (eventually_rpow_quarter_bv_range (B := B) (show 0 < 2*(W:ℝ) by positivity))
  let X₀:ℝ := max (2*T₀) (max 4 (max (2*Real.exp 1) (2*Real.exp (4*Tail))))
  filter_upwards [eventually_sieveRadius_geometry, eventually_ge_atTop X₀]
    with X hgeom hXX₀
  intro v hvX
  dsimp only
  let R := sieveRad X
  let T := sifted W R
  let A := eulerProd W R
  let t:ℝ := η*X+(v:ℝ)
  let Z := (univF:Finset (Finset T)).filter (fun s => (subProd s:ℝ) ≤ R^2)
  let Q := ⌊(W:ℝ)*R^(2:ℕ)⌋₊
  let q:Finset T → ℕ := fun s => W*subProd s
  let w:Finset T → ℝ := fun s => (K:ℝ)^s.card
  have hX4:4 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hXX₀)
  have hX₀:0 ≤ X := by linarith
  have ht_ge:X/2 ≤ t := by
    dsimp only [t]
    nlinarith [mul_nonneg (sub_nonneg.mpr hη₀) hX₀, cast_nonneg (α := ℝ) v]
  have ht₂:2 ≤ t := by linarith
  have ht₀:0 ≤ t := by linarith
  have htX:t ≤ 2*X := by
    dsimp only [t]
    have hmul := mulRight_le hη₁ hX₀
    linarith only [hmul, hvX]
  have htT₀:T₀ ≤ t := by
    have : 2*T₀ ≤ X := (le_max_left _ _).trans hXX₀
    linarith
  have hQ_range := hT₀ t htT₀
  have hlog₁:1 ≤ realLog t := by
    have h1:2*Real.exp 1 ≤ X :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hXX₀))
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have hlogTail:4*Tail ≤ realLog t := by
    have h1:2*Real.exp (4*Tail) ≤ X :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hXX₀))
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have hboundQ:(W:ℝ)*R^(2:ℕ) ≤ (2*(W:ℝ))*t^(1/4:ℝ) := by
    have hmul := mulLeft_le (quarter_growth_of_endpt hX₀ ht_ge) hW'.le
    simpa only [← mul_assoc, mul_comm (W:ℝ) 2] using hmul
  have hfQ:(Q:ℝ) ≤ (W:ℝ)*R^(2:ℕ) := floor_le (by positivity)
  have hcut1:(Q:ℝ) ≤ t := hfQ.trans (hboundQ.trans hQ_range.1)
  have hcut2:Q ≤ ⌊sqrtR t/realLog t^B⌋₊ := le_floor (hfQ.trans (hboundQ.trans hQ_range.2))
  have hRt:R ≤ t := hgeom.2.trans ht_ge
  have hA:0 ≤ A := zero_le_one.trans (sieveEulerProduct_ge_one W R)
  have hAbound:A ≤ A₀*realLog t := (hEuler R hgeom.1).trans
    (mulLeft_le (log_le_log (by linarith only [hgeom.1]) hRt) hA₀.le)
  have hp:∀ p ∈ T, p.Prime := fun p hp => sifted_prime hp
  have hnot:∀ p ∈ T, ¬ p ∣ W := fun p hp => sifted_not_dvd hp
  have hinj:Injective q := fun s t' he =>
    subsetProd_injective hp (Nat.eq_of_mul_eq_mul_left hW he)
  have hmap:∀ s ∈ Z, q s ∈ IccF 1 Q := by
    intro s hs
    have hp₀:0 < subProd s := prod_pos (fun p _ => (hp p p.2).pos)
    refine memIccF.mpr ⟨mul_posN hW hp₀, le_floor ?_⟩
    change (↑(W*subProd s):ℝ) ≤ _
    rw [cast_mul]
    exact mulLeft_le (mem_filter.mp hs).2 (cast_nonneg W)
  have htot := phi_moment_subsets_le hW hp hnot K Z
  rw [sieveEulerProduct_subtype] at htot
  have htotal:∑ s ∈ Z, (w s)^2/((q s).totient:ℝ) ≤ D*realLog t^d :=
    htot.trans (by
      calc
        _ ≤ (1/(W.totient:ℝ))*(A₀*realLog t)^d :=
          mulLeft_le (pow_le_pow_left₀ hA hAbound _) (by positivity)
        _ = _ := by dsimp [D]; rw [mul_pow]; ring)
  have hBV:∑ s ∈ Z, w s*worstErr t (q s) ≤ N*(t/(realLog t)^j) :=
    hbound Z q w ht₂ hlog₁ hcut1 hcut2 hinj.injOn hmap hD htotal
  have hE:0 ≤ ∑ s ∈ Z, w s*worstErr t (q s) :=
    sum_nonneg (fun s _ => mul_nonneg (pow_nonneg (cast_nonneg K) _) (worstAPError_nonneg _ _))
  have hcoef:(C*A^k)^2 ≤ (C*(A₀*realLog t)^k)^2 :=
    pow_le_pow_left₀ (mul_nonneg hC (pow_nonneg hA _))
      (mulLeft_le (pow_le_pow_left₀ hA hAbound _) hC) 2
  change (C*A^k)^2*(∑ s ∈ Z, w s*worstErr t (q s)) ≤ X/2
  calc
    _ ≤ (C*(A₀*realLog t)^k)^2*(N*(t/(realLog t)^j)) :=
      mul_le_mul hcoef hBV hE (sq_nonneg _)
    _ = Tail*(t/realLog t^2) := bv_coeff_cancellation (by linarith) k
    _ ≤ _ := endpt_error_arith hX₀ ht₀ htX hlog₁ hTail hlogTail

lemma eventually_observed_none_error_uniform {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν L:ℕ}
    (hW:0 < W) (hL:0 < L)
    (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) :
    ∀ᶠ X:ℝ in atTop, ∀ (h:ι → ℕ),
      (∀ i, (ν+h i).Coprime W) →
      (∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p)) →
      |momentAt W ν X c h none -
        (X/2/(W:ℝ)) *
        modelMoment W (sieveRad X) (boxArrayWt (sieveRad X) c) none| ≤ X := by
  classical
  obtain ⟨A₀, hA₀, hA⟩ := exists_sieveEulerProduct_log_bound hW
  let k := Fintype.card ι
  let C := coeffBound c
  let K := 2*C^2*A₀^(4*k)
  have hK:0 < K := by
    have hC:0 < C := coeffBound_pos c
    dsimp [K]
    positivity
  have hlog := eventually_log_power_le_rpow (↑(4*k:ℕ)) (b := 1/2) (by norm_num) (inv_pos.mpr hK)
  filter_upwards [eventually_sieveRadius_geometry, eventually_ge_atTop (1:ℝ), hlog]
    with X hgeom hX hlogX
  intro h hcop hsep
  let R := sieveRad X
  let A := eulerProd W R
  let T := sifted W R
  let coeff := expandedWt (fun p:T => (p:ℕ)) (boxArrayWt R c)
  let S:Finset (T → Finset ι) := univF.filter (fun d => coeff d ≠ 0)
  have hR1:1 ≤ R := one_le_two.trans hgeom.1
  have hR0:0 ≤ R := zero_le_one.trans hR1
  have hA':0 ≤ A := zero_le_one.trans (sieveEulerProduct_ge_one W R)
  have hp:∀ p ∈ T, Nat.Prime p := fun p hp => sifted_prime hp
  have hcount := count_supported_sels (T := T) (fun p hp' => (hp p hp').two_le) hR0 S
    (fun d hd => expandedSieveWt_support (fun p hp' => (hp p hp').pos)
      (boxArrayWt R c) R (fun _ hr => boxArrayWt_support (fun p hp' => (hp p hp').pos)
        hL hR1 c hc hr) (mem_filter.mp hd).2)
  rw [sieveEulerProduct_subtype] at hcount
  have herror := apply_observed_error hW h hcop (zero_le_one.trans hX) hR1 hgeom.2 hsep c none
  dsimp only at herror
  have hsum:(∑ de ∈ S ×ˢ S, sieveTermError h none (X/2) X
      (selMod W (fun p => de.1 p ∪ de.2 p))) = 2*(S.card:ℝ)^2 := by
    simp only [sieveTermError, Option.elim_none, sum_const, nsmul_eq_mul,
      Finset.card_product, cast_mul]
    ring
  have h₁ := herror.trans (show (C*A^k)^2 *
      (∑ de ∈ S ×ˢ S, sieveTermError h none (X/2) X
        (selMod W (fun p => de.1 p ∪ de.2 p))) ≤
      2*C^2*R^2*A^(4*k) by
      rw [hsum]
      calc
        _ ≤ (C*A^k)^2*(2*(R*A^k)^2) :=
          mulLeft_le (mulLeft_le
            (pow_le_pow_left₀ (cast_nonneg _) hcount 2) (by norm_num)) (sq_nonneg _)
        _ = _ := by rw [pow_mul]; ring)
  have hlogR:realLog R ≤ realLog X := log_le_log (by linarith) (by linarith only [hgeom.2, hX])
  have hAx:A ≤ A₀*realLog X := (hA R hgeom.1).trans (mulLeft_le hlogR hA₀.le)
  rw [rpow_natCast] at hlogX
  apply h₁.trans
  calc
    _ ≤ 2*C^2*R^2*(A₀*realLog X)^(4*k) :=
      mulLeft_le (pow_le_pow_left₀ hA' hAx _) (by positivity)
    _ = K*(R^2*realLog X^(4*k)) := by unfold K; rw [mul_pow]; ring
    _ ≤ K*(R^2*(K⁻¹*X^(1/2:ℝ))) := mulLeft_le (mulLeft_le hlogX (sq_nonneg _)) hK.le
    _ = X^(3/4:ℝ) := by
      rw [show R^2 = X^(1/4:ℝ) from sieveRadius_sq (by linarith)]
      calc
        _ = (K*K⁻¹)*(X^(1/4:ℝ)*X^(1/2:ℝ)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hK.ne', one_mul, ← rpow_add (by linarith)]; norm_num
    _ ≤ X := (rpow_le_rpow_of_exponent_le hX (by norm_num:(3/4:ℝ) ≤ 1)).trans_eq (rpow_one _)

lemma eventually_observed_some_error_uniform {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν L:ℕ}
    (hW:0 < W) (hL:0 < L) (hbv:HasBombieriVinogradov)
    (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) :
    ∀ᶠ X:ℝ in atTop, ∀ (h:ι → ℕ),
      (∀ i, (ν+h i).Coprime W) →
      (∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p)) →
      (∀ i, (h i:ℝ) ≤ X) →
      ∀ m:ι,
      |momentAt W ν X c h (some m) -
        (X/2/(W.totient:ℝ)) *
        modelMoment W (sieveRad X) (boxArrayWt (sieveRad X) c) (some m)| ≤ X := by
  classical
  have he₁ := eventually_endpt_wted_error_uniform hW hbv c (η := 1) (by norm_num) le_rfl
  have he₂ := eventually_endpt_wted_error_uniform hW hbv c (η := 1/2) le_rfl (by norm_num)
  filter_upwards [eventually_sieveRadius_geometry, eventually_ge_atTop (0:ℝ), he₁, he₂]
    with X hgeom hX he₁ he₂
  intro h hcop hsep hbound m
  have he₁m := he₁ (h m) (hbound m)
  have he₂m := he₂ (h m) (hbound m)
  dsimp only at he₁m he₂m
  let R := sieveRad X
  let T := sifted W R
  let coeff := expandedWt (fun p:T => (p:ℕ)) (boxArrayWt R c)
  let S:Finset (T → Finset ι) := univF.filter (fun d => coeff d ≠ 0)
  let F := (coeffBound c*eulerProd W R^Fintype.card ι)^2
  have hR1:1 ≤ R := one_le_two.trans hgeom.1
  have hp:∀ p ∈ T, Nat.Prime p := fun p hp => sifted_prime hp
  have hs:∀ d ∈ S, (subProd (selPrimes d):ℝ) ≤ R := fun d hd =>
    (expandedSieveWt_support (fun p hp' => (hp p hp').pos)
      (boxArrayWt R c) R (fun _ hr => boxArrayWt_support (fun p hp' => (hp p hp').pos)
        hL hR1 c hc hr) (mem_filter.mp hd).2).2
  have hs₁ := sel_pair_sum_by_mod (fun p hp' => (hp p hp').pos) S W hs
    (worstErr (X+h m)) (worstAPError_nonneg _)
  have hs₂ := sel_pair_sum_by_mod (fun p hp' => (hp p hp').pos) S W hs
    (worstErr (X/2+h m)) (worstAPError_nonneg _)
  have herror := apply_observed_error hW h hcop hX hR1 hgeom.2 hsep c (some m)
  dsimp only at herror
  refine herror.trans ?_
  change F*(∑ de ∈ S ×ˢ S,
    (worstErr (X+h m) (selMod W (fun p => de.1 p ∪ de.2 p)) +
    worstErr (X/2+h m) (selMod W (fun p => de.1 p ∪ de.2 p)))) ≤ X
  rw [sum_add_distrib, mul_add]
  rw [one_mul] at he₁m
  rw [show (1/2:ℝ)*X = X/2 by ring] at he₂m
  have hF:0 ≤ F := sq_nonneg _
  have hb₁ := (mulLeft_le hs₁ hF).trans he₁m
  have hb₂ := (mulLeft_le hs₂ hF).trans he₂m
  linarith only [hb₁, hb₂]

lemma eventually_observed_shift_error_uniform {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν L:ℕ}
    (hW:0 < W) (hL:0 < L) (hbv:HasBombieriVinogradov)
    (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) :
    ∀ᶠ X:ℝ in atTop, ∀ (h:ι → ℕ),
      (∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p)) →
      ∀ t:ℕ, (t:ℝ) ≤ X → (ν+t).Coprime W →
      |shiftMomentAt W ν X c h t -
        (X/2/(W.totient:ℝ)) *
        modelMomentPrime W (sieveRad X) (boxArrayWt (sieveRad X) c) (fun p => shiftMask h t p)| ≤ X := by
  classical
  have he₁ := eventually_endpt_wted_error_uniform hW hbv c (η := 1) (by norm_num) le_rfl
  have he₂ := eventually_endpt_wted_error_uniform hW hbv c (η := 1/2) le_rfl (by norm_num)
  filter_upwards [eventually_sieveRadius_geometry, eventually_ge_atTop (0:ℝ), he₁, he₂]
    with X hgeom hX he₁ he₂
  intro h hsep t htX hcop_t
  have he₁t := he₁ t htX
  have he₂t := he₂ t htX
  dsimp only at he₁t he₂t
  let R := sieveRad X
  let T := sifted W R
  let coeff := expandedWt (fun p:T => (p:ℕ)) (boxArrayWt R c)
  let S:Finset (T → Finset ι) := univF.filter (fun d => coeff d ≠ 0)
  let F := (coeffBound c*eulerProd W R^Fintype.card ι)^2
  have hR1:1 ≤ R := one_le_two.trans hgeom.1
  have hp:∀ p ∈ T, Nat.Prime p := fun p hp => sifted_prime hp
  have hs:∀ d ∈ S, (subProd (selPrimes d):ℝ) ≤ R := fun d hd =>
    (expandedSieveWt_support (fun p hp' => (hp p hp').pos)
      (boxArrayWt R c) R (fun _ hr => boxArrayWt_support (fun p hp' => (hp p hp').pos)
        hL hR1 c hc hr) (mem_filter.mp hd).2).2
  have hs₁ := sel_pair_sum_by_mod (fun p hp' => (hp p hp').pos) S W hs
    (worstErr (X+t)) (worstAPError_nonneg _)
  have hs₂ := sel_pair_sum_by_mod (fun p hp' => (hp p hp').pos) S W hs
    (worstErr (X/2+t)) (worstAPError_nonneg _)
  have herror := apply_observed_shift_error hW h hcop_t hX hR1 hgeom.2 hsep c
  dsimp only at herror
  refine herror.trans ?_
  change F*(∑ de ∈ S ×ˢ S,
    (worstErr (X+t) (selMod W (fun p => de.1 p ∪ de.2 p)) +
    worstErr (X/2+t) (selMod W (fun p => de.1 p ∪ de.2 p)))) ≤ X
  rw [sum_add_distrib, mul_add]
  rw [one_mul] at he₁t
  rw [show (1/2:ℝ)*X = X/2 by ring] at he₂t
  have hF:0 ≤ F := sq_nonneg _
  have hb₁ := (mulLeft_le hs₁ hF).trans he₁t
  have hb₂ := (mulLeft_le hs₂ hF).trans he₂t
  linarith only [hb₁, hb₂]

-- ### Block 3: Elementary averaging bound on collision Euler products

lemma one_add_two_div_pow_le {k p:ℕ} (hp:2*k < p) :
    (1+2/(p:ℝ))^k ≤ 1+(6*(k:ℝ))/(p:ℝ) := by
  have hp0:(0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hstep:(1+2/(p:ℝ))^k ≤ Real.exp (2*(k:ℝ)/(p:ℝ)) := by
    calc
      (1+2/(p:ℝ))^k ≤ (Real.exp (2/(p:ℝ)))^k :=
        pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (2/(p:ℝ))) k
      _ = Real.exp ((k:ℝ)*(2/(p:ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (2*(k:ℝ)/(p:ℝ)) := by ring_nf
  let x:ℝ := 2*(k:ℝ)/(p:ℝ)
  have hx0:0 ≤ x := by dsimp [x]; positivity
  have hx1:x ≤ 1 := by
    dsimp [x]
    rw [div_le_one hp0]
    exact_mod_cast (show 2*k ≤ p by omega)
  have hexp:Real.exp x ≤ 1+3*x := by
    have hb := Real.exp_bound (show |x| ≤ 1 by rw [abs_of_nonneg hx0]; exact hx1)
      (show 0 < 2 by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hb
    rw [abs_of_nonneg hx0] at hb
    have hxsq:x^2 ≤ x := by nlinarith
    have hupper := (abs_le.mp hb).2
    norm_num at hupper
    linarith
  calc
    (1+2/(p:ℝ))^k ≤ Real.exp x := hstep
    _ ≤ 1+3*x := hexp
    _ = 1+(6*(k:ℝ))/(p:ℝ) := by dsimp [x]; ring

lemma prod_tail_gt_le {K A m:ℕ} (hK:1 ≤ K) (hm0:0 < m) (hmA:m ≤ A^2)
    (hA:((1+(K:ℝ))^(max 256 (K^2)))^4 ≤ (A:ℝ))
    (S:Finset ℕ) (hS:∀ p ∈ S, p.Prime ∧ p ∣ m) :
    (∑ s ∈ S.powerset.filter (fun s => A < ∏ p ∈ s, p),
      (K:ℝ)^s.card/(∏ p ∈ s, (p:ℝ))) ≤ 1 := by
  classical
  have hApos:(0:ℝ) < (A:ℝ) := lt_of_lt_of_le (by positivity) hA
  have hA1:1 ≤ A := by
    have : (1:ℝ) ≤ ((1+(K:ℝ))^(max 256 (K^2)))^4 := by
      have h1:(1:ℝ) ≤ 1+(K:ℝ) := by linarith [cast_nonneg (α := ℝ) K]
      exact one_le_pow₀ (one_le_pow₀ h1)
    exact_mod_cast this.trans hA
  have hstep1:(∑ s ∈ S.powerset.filter (fun s => A < ∏ p ∈ s, p),
      (K:ℝ)^s.card/(∏ p ∈ s, (p:ℝ))) ≤
      (1/sqrtR (A:ℝ))*∏ p ∈ S, (1+(K:ℝ)/sqrtR (p:ℝ)) := by
    calc
      _ ≤ ∑ s ∈ S.powerset.filter (fun s => A < ∏ p ∈ s, p),
            (1/sqrtR (A:ℝ))*∏ p ∈ s, ((K:ℝ)/sqrtR (p:ℝ)) := by
        refine sum_le_sum (fun s hs => ?_)
        have hsub := mem_powerset.mp (mem_filter.mp hs).1
        have hgt:A < ∏ p ∈ s, p := (mem_filter.mp hs).2
        have hprod_pos:(0:ℝ) < ∏ p ∈ s, (p:ℝ) :=
          prod_pos (fun p hp => cast_posN.mpr (hS p (hsub hp)).1.pos)
        have hsqrt_le:sqrtR (A:ℝ) ≤ sqrtR (∏ p ∈ s, (p:ℝ)) := by
          apply sqrt_le_sqrt
          have : (A:ℝ) ≤ ((∏ p ∈ s, p : ℕ):ℝ) := by exact_mod_cast hgt.le
          simpa [cast_prod] using this
        have hsqrt_prod:∀ s':Finset ℕ, ∏ p ∈ s', sqrtR (p:ℝ) = sqrtR (∏ p ∈ s', (p:ℝ)) := by
          intro s'
          induction s' using Finset.induction with
          | empty => simp
          | insert p t hp ih =>
            rw [prod_insert hp, prod_insert hp, Real.sqrt_mul (cast_nonneg p), ih]
        have hprod_eq:∏ p ∈ s, ((K:ℝ)/sqrtR (p:ℝ)) =
            (K:ℝ)^s.card/sqrtR (∏ p ∈ s, (p:ℝ)) := by
          rw [Finset.prod_div_distrib, prod_const, hsqrt_prod s]
        rw [hprod_eq, one_div, inv_mul_eq_div, div_div, mul_comm (sqrtR (∏ p ∈ s, (p:ℝ)))]
        have hsq:sqrtR (A:ℝ)*sqrtR (∏ p ∈ s, (p:ℝ)) ≤ ∏ p ∈ s, (p:ℝ) := by
          calc
            sqrtR (A:ℝ)*sqrtR (∏ p ∈ s, (p:ℝ))
                ≤ sqrtR (∏ p ∈ s, (p:ℝ))*sqrtR (∏ p ∈ s, (p:ℝ)) :=
              mulRight_le hsqrt_le (sqrt_nonneg _)
            _ = ∏ p ∈ s, (p:ℝ) := Real.mul_self_sqrt hprod_pos.le
        exact divLeft_le (pow_nonneg (cast_nonneg K) _)
          (mul_pos (Real.sqrt_pos.mpr hApos) (Real.sqrt_pos.mpr hprod_pos)) hsq
      _ ≤ ∑ s ∈ S.powerset, (1/sqrtR (A:ℝ))*∏ p ∈ s, ((K:ℝ)/sqrtR (p:ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun s _ _ => mul_nonneg (by positivity) (prod_nonneg (fun _ _ => by positivity)))
      _ = (1/sqrtR (A:ℝ))*∏ p ∈ S, (1+(K:ℝ)/sqrtR (p:ℝ)) := by
        rw [← mul_sum, ← prod_one_add]
  let P₀:ℕ := max 256 (K^2)
  let S_lo := S.filter (fun p => p < P₀)
  let S_hi := S.filter (fun p => ¬ p < P₀)
  have hsplit:∏ p ∈ S, (1+(K:ℝ)/sqrtR (p:ℝ)) =
      (∏ p ∈ S_lo, (1+(K:ℝ)/sqrtR (p:ℝ))) * (∏ p ∈ S_hi, (1+(K:ℝ)/sqrtR (p:ℝ))) :=
    (Finset.prod_filter_mul_prod_filter_not S (fun p => p < P₀) _).symm
  have hlo:∏ p ∈ S_lo, (1+(K:ℝ)/sqrtR (p:ℝ)) ≤ (1+(K:ℝ))^P₀ := by
    have hcard:S_lo.card ≤ P₀ := by
      have hsub:S_lo ⊆ rangeF P₀ := fun p hp => mem_rangeF.mpr (mem_filter.mp hp).2
      exact (card_le_cardF hsub).trans (by rw [card_range])
    calc
      ∏ p ∈ S_lo, (1+(K:ℝ)/sqrtR (p:ℝ)) ≤ ∏ _p ∈ S_lo, (1+(K:ℝ)) := by
        refine prod_le_prod (fun _ _ => by positivity) (fun p hp => ?_)
        have hp1:(1:ℝ) ≤ sqrtR (p:ℝ) := by
          rw [Real.le_sqrt (by norm_num) (cast_nonneg p)]
          have : 1 ≤ p := (hS p (mem_filter.mp hp).1).1.one_le
          norm_num; exact_mod_cast this
        have hdiv:(K:ℝ)/sqrtR (p:ℝ) ≤ (K:ℝ) :=
          (div_le_self (cast_nonneg K) hp1)
        linarith
      _ = (1+(K:ℝ))^S_lo.card := by rw [prod_const]
      _ ≤ (1+(K:ℝ))^P₀ := pow_le_pow_right₀ (by linarith [cast_nonneg (α := ℝ) K]) hcard
  have hhi:∏ p ∈ S_hi, (1+(K:ℝ)/sqrtR (p:ℝ)) ≤ ((m:ℝ))^(1/8:ℝ) := by
    have hpt:∀ p ∈ S_hi, 1+(K:ℝ)/sqrtR (p:ℝ) ≤ (p:ℝ)^(1/8:ℝ) := by
      intro p hp
      have hge:P₀ ≤ p := Nat.le_of_not_lt (mem_filter.mp hp).2
      have hpK:K^2 ≤ p := le_trans (le_max_right _ _) hge
      have hp256:256 ≤ p := le_trans (le_max_left _ _) hge
      have hK_le:((K:ℝ)) ≤ sqrtR (p:ℝ) := by
        rw [Real.le_sqrt (cast_nonneg K) (cast_nonneg p)]
        exact_mod_cast hpK
      have hdiv:(K:ℝ)/sqrtR (p:ℝ) ≤ 1 :=
        (div_le_one (Real.sqrt_pos.mpr (cast_posN.mpr (by omega)))).mpr hK_le
      have h2le:(2:ℝ) ≤ (p:ℝ)^(1/8:ℝ) := by
        have h256:(2:ℝ)^((8:ℕ):ℝ) ≤ (p:ℝ) := by
          calc
            (2:ℝ)^((8:ℕ):ℝ) = (256:ℝ) := by rw [rpow_natCast]; norm_num
            _ ≤ (p:ℝ) := by exact_mod_cast hp256
        have hr := rpow_le_rpow (by positivity) h256 (show (0:ℝ) ≤ 1/8 by norm_num)
        rw [← rpow_mul (by norm_num)] at hr
        norm_num at hr
        exact hr
      linarith
    have hdvd:(∏ p ∈ S_hi, p) ∣ m :=
      Finset.prod_primes_dvd m (fun p hp => (hS p (mem_filter.mp hp).1).1.prime)
        (fun p hp => (hS p (mem_filter.mp hp).1).2)
    have hle_m:(∏ p ∈ S_hi, p) ≤ m := le_of_dvdN hm0 hdvd
    have hrpow_prod:∀ t:Finset ℕ, ∏ p ∈ t, (p:ℝ)^(1/8:ℝ) = (∏ p ∈ t, (p:ℝ))^(1/8:ℝ) := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | insert p t' hp ih =>
        rw [prod_insert hp, prod_insert hp, ih,
          ← mul_rpow (cast_nonneg p) (prod_nonneg (fun q _ => cast_nonneg q))]
    calc
      ∏ p ∈ S_hi, (1+(K:ℝ)/sqrtR (p:ℝ)) ≤ ∏ p ∈ S_hi, (p:ℝ)^(1/8:ℝ) :=
        prod_le_prod (fun _ _ => by positivity) hpt
      _ = (∏ p ∈ S_hi, (p:ℝ))^(1/8:ℝ) := hrpow_prod S_hi
      _ ≤ (m:ℝ)^(1/8:ℝ) := by
        apply rpow_le_rpow (prod_nonneg (fun p _ => cast_nonneg p)) _ (by norm_num)
        rw [← cast_prod]
        exact_mod_cast hle_m
  have hm_pow:(m:ℝ)^(1/8:ℝ) ≤ (A:ℝ)^(1/4:ℝ) := by
    have hmA':(m:ℝ) ≤ (A:ℝ)^((2:ℕ):ℝ) := by
      rw [rpow_natCast]
      exact_mod_cast hmA
    calc
      (m:ℝ)^(1/8:ℝ) ≤ ((A:ℝ)^((2:ℕ):ℝ))^(1/8:ℝ) :=
        rpow_le_rpow (cast_nonneg m) hmA' (by norm_num)
      _ = (A:ℝ)^(1/4:ℝ) := by rw [← rpow_mul hApos.le]; norm_num
  have hC_le:(1+(K:ℝ))^P₀ ≤ (A:ℝ)^(1/4:ℝ) := by
    have h4:((1+(K:ℝ))^P₀)^((4:ℕ):ℝ) ≤ (A:ℝ) := by
      rw [rpow_natCast]; exact hA
    have hr := rpow_le_rpow (by positivity) h4 (show (0:ℝ) ≤ 1/4 by norm_num)
    rw [← rpow_mul (by positivity)] at hr
    norm_num at hr
    exact hr
  calc
    _ ≤ (1/sqrtR (A:ℝ))*∏ p ∈ S, (1+(K:ℝ)/sqrtR (p:ℝ)) := hstep1
    _ ≤ (1/sqrtR (A:ℝ))*((1+(K:ℝ))^P₀*(m:ℝ)^(1/8:ℝ)) := by
      rw [hsplit]
      exact mulLeft_le (mul_le_mul hlo hhi (prod_nonneg (fun _ _ => by positivity)) (by positivity))
        (by positivity)
    _ ≤ (1/sqrtR (A:ℝ))*((A:ℝ)^(1/4:ℝ)*(A:ℝ)^(1/4:ℝ)) :=
      mulLeft_le (mul_le_mul hC_le hm_pow (rpow_nonneg (cast_nonneg m) _) (by positivity))
        (by positivity)
    _ = 1 := by
      rw [← rpow_add hApos, sqrt_eq_rpow]
      norm_num
      field_simp [(rpow_pos_of_pos hApos (1/2:ℝ)).ne']

lemma card_range_dvd_affine_le {W d A:ℕ} (_hd:0 < d) (hcop:d.Coprime W) (c r:ℕ) :
    (((rangeF A).filter (fun q:ℕ =>
      d ∣ ((W:ℤ)*((q:ℤ)-(c:ℤ))+(r:ℤ)).natAbs)).card : ℝ) ≤ (A:ℝ)/(d:ℝ)+1 := by
  classical
  let F := (rangeF A).filter (fun q:ℕ => d ∣ ((W:ℤ)*((q:ℤ)-(c:ℤ))+(r:ℤ)).natAbs)
  by_cases hne:F.Nonempty
  · obtain ⟨q₀, hq₀⟩ := hne
    have hmod:∀ q ∈ F, q % d = q₀ % d := by
      intro q hq
      have hd1:(d:ℤ) ∣ (W:ℤ)*((q:ℤ)-(c:ℤ))+(r:ℤ) :=
        Int.natCast_dvd.mpr (mem_filter.mp hq).2
      have hd0:(d:ℤ) ∣ (W:ℤ)*((q₀:ℤ)-(c:ℤ))+(r:ℤ) :=
        Int.natCast_dvd.mpr (mem_filter.mp hq₀).2
      have hsub:(d:ℤ) ∣ (W:ℤ)*((q₀:ℤ)-(q:ℤ)) := by
        have heq:(W:ℤ)*((q₀:ℤ)-(q:ℤ)) =
            ((W:ℤ)*((q₀:ℤ)-(c:ℤ))+(r:ℤ))-((W:ℤ)*((q:ℤ)-(c:ℤ))+(r:ℤ)) := by ring
        rw [heq]
        exact dvd_sub hd0 hd1
      have hcopZ:IsCoprime (d:ℤ) (W:ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have hdq:(d:ℤ) ∣ ((q₀:ℤ)-(q:ℤ)) := hcopZ.dvd_of_dvd_mul_left hsub
      have hzm:(q:ℤ) % (d:ℤ) = (q₀:ℤ) % (d:ℤ) := Int.modEq_iff_dvd.mpr hdq
      have hzmN:((q % d : ℕ) : ℤ) = ((q₀ % d : ℕ) : ℤ) := by
        simpa only [Int.natCast_emod] using hzm
      exact_mod_cast hzmN
    have hinj:Set.InjOn (fun q:ℕ => q / d) (F:Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq
      dsimp only at heq
      have h1 := Nat.div_add_mod q₁ d
      have h2 := Nat.div_add_mod q₂ d
      have hm := (hmod q₁ hq₁).trans (hmod q₂ hq₂).symm
      rw [heq] at h1
      omega
    have hmaps:∀ q ∈ F, q / d ∈ rangeF (A / d + 1) := by
      intro q hq
      have hqA:q < A := mem_rangeF.mp (mem_filter.mp hq).1
      exact mem_rangeF.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hqA.le))
    have hcard:F.card ≤ A / d + 1 := by
      calc
        F.card = (F.image (fun q => q / d)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (rangeF (A / d + 1)).card := card_le_cardF (Finset.image_subset_iff.mpr hmaps)
        _ = A / d + 1 := card_range _
    have hdiv:((A / d : ℕ):ℝ) ≤ (A:ℝ)/(d:ℝ) := Nat.cast_div_le
    have hcast:(F.card:ℝ) ≤ ((A / d : ℕ):ℝ)+1 := by exact_mod_cast hcard
    linarith
  · change (F.card : ℝ) ≤ (A:ℝ)/(d:ℝ)+1
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, cast_zero]
    positivity

lemma sum_sqfree_inv_sq_le (K A:ℕ) :
    (∑ d ∈ (IccF 1 A).filter Squarefree, (K:ℝ)^d.primeFactors.card/((d:ℝ)^2)) ≤
      Real.exp (K:ℝ) := by
  classical
  let P := (IccF 2 A).filter Nat.Prime
  let F := (IccF 1 A).filter Squarefree
  have hinj:Set.InjOn Nat.primeFactors (F:Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have h1 := (mem_filter.mp hd₁).2
    have h2 := (mem_filter.mp hd₂).2
    rw [← Nat.prod_primeFactors_of_squarefree h1, ← Nat.prod_primeFactors_of_squarefree h2, heq]
  have hmaps:∀ d ∈ F, d.primeFactors ∈ P.powerset := by
    intro d hd
    rw [mem_powerset]
    intro p hp
    have hdI := memIccF.mp (mem_filter.mp hd).1
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨memIccF.mpr ⟨hpp.two_le, (le_of_dvdN hdI.1 hpd).trans hdI.2⟩, hpp⟩
  have hterm:∀ d ∈ F, (K:ℝ)^d.primeFactors.card/((d:ℝ)^2) =
      ∏ p ∈ d.primeFactors, ((K:ℝ)/((p:ℝ)^2)) := by
    intro d hd
    have hsq := (mem_filter.mp hd).2
    rw [Finset.prod_div_distrib, prod_const, prod_pow, ← cast_prod,
      Nat.prod_primeFactors_of_squarefree hsq]
  calc
    (∑ d ∈ F, (K:ℝ)^d.primeFactors.card/((d:ℝ)^2))
        = ∑ d ∈ F, ∏ p ∈ d.primeFactors, ((K:ℝ)/((p:ℝ)^2)) := sum_congr rfl hterm
    _ = ∑ s ∈ F.image Nat.primeFactors, ∏ p ∈ s, ((K:ℝ)/((p:ℝ)^2)) := by
        rw [sum_image hinj]
    _ ≤ ∑ s ∈ P.powerset, ∏ p ∈ s, ((K:ℝ)/((p:ℝ)^2)) :=
        sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun s _ _ => prod_nonneg (fun _ _ => by positivity))
    _ = ∏ p ∈ P, (1+(K:ℝ)/((p:ℝ)^2)) := (prod_one_add _).symm
    _ ≤ ∏ p ∈ P, Real.exp ((K:ℝ)/((p:ℝ)^2)) :=
        prod_le_prod (fun _ _ => by positivity)
          (fun p _ => by simpa [add_comm] using Real.add_one_le_exp ((K:ℝ)/((p:ℝ)^2)))
    _ = Real.exp (∑ p ∈ P, (K:ℝ)/((p:ℝ)^2)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (K:ℝ) := by
      apply exp_le_exp.mpr
      have hsub:P ⊆ IocF 1 A := fun p hp => by
        have h1 := memIccF.mp (mem_filter.mp hp).1
        exact memIocF.mpr ⟨by omega, h1.2⟩
      calc
        ∑ p ∈ P, (K:ℝ)/((p:ℝ)^2)
            = (K:ℝ)*∑ p ∈ P, ((p:ℝ)⁻¹)^2 := by
              rw [mul_sum]
              refine sum_congr rfl (fun p _ => ?_)
              rw [inv_pow, div_eq_mul_inv]
        _ ≤ (K:ℝ)*∑ j ∈ IocF 1 A, ((j:ℝ)⁻¹)^2 :=
            mulLeft_le (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
              (cast_nonneg K)
        _ ≤ (K:ℝ)*((1:ℕ):ℝ)⁻¹ :=
            mulLeft_le (sum_inv_square_Ioc_le 1 A Nat.one_pos) (cast_nonneg K)
        _ = (K:ℝ) := by simp

lemma sum_affine_prod_le {k W A:ℕ} (hk:1 ≤ k) (_hW:0 < W)
    (hW_small:∀ p ≤ 2*k, p.Prime → p ∣ W) (hW_le_A:W ≤ A)
    (hA_big:((1+6*(k:ℝ))^(max 256 ((6*k)^2)))^4 ≤ (A:ℝ))
    (c r:ℕ) (hc:c ≤ A) (hr:r < W) :
    (∑ q ∈ (rangeF A).filter (fun q => W*q+r ≠ W*c),
      ∏ p ∈ (Nat.dist (W*q+r) (W*c)).primeFactors.filter (fun p => ¬ p ∣ W),
        (1+2/(p:ℝ))^k) ≤ (2*Real.exp (6*(k:ℝ))+1)*(A:ℝ) := by
  classical
  let K:ℕ := 6*k
  have hK1:1 ≤ K := by omega
  let Qset := (rangeF A).filter (fun q => W*q+r ≠ W*c)
  let m:ℕ → ℕ := fun q => Nat.dist (W*q+r) (W*c)
  let S:ℕ → Finset ℕ := fun q => (m q).primeFactors.filter (fun p => ¬ p ∣ W)
  have hm_eq:∀ q, m q = ((W:ℤ)*((q:ℤ)-(c:ℤ))+(r:ℤ)).natAbs := by
    intro q
    unfold m Nat.dist
    have hdiff:((W*q+r:ℕ):ℤ)-((W*c:ℕ):ℤ) = (W:ℤ)*((q:ℤ)-(c:ℤ))+(r:ℤ) := by
      push_cast; ring
    rw [← hdiff]
    omega
  have hm_pos:∀ q ∈ Qset, 0 < m q := fun q hq =>
    Nat.dist_pos_of_ne (mem_filter.mp hq).2
  have hm_le:∀ q ∈ Qset, m q ≤ A^2 := by
    intro q hq
    have hqA:q < A := mem_rangeF.mp (mem_filter.mp hq).1
    have h1:W*q+r ≤ W*A := by
      have : W*q+W ≤ W*A := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left W hqA
      omega
    have h2:W*c ≤ W*A := Nat.mul_le_mul_left W hc
    have h3:m q ≤ W*A := by
      unfold m Nat.dist
      omega
    exact h3.trans (by rw [sq]; exact Nat.mul_le_mul_right A hW_le_A)
  have hstep1:∀ q ∈ Qset,
      (∏ p ∈ S q, (1+2/(p:ℝ))^k) ≤
      (∑ s ∈ (S q).powerset.filter (fun s => ∏ p ∈ s, p ≤ A),
        (K:ℝ)^s.card/(∏ p ∈ s, (p:ℝ))) + 1 := by
    intro q hq
    have hpt:∀ p ∈ S q, (1+2/(p:ℝ))^k ≤ 1+(K:ℝ)/(p:ℝ) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      have hnd := (mem_filter.mp hp).2
      have hgt:2*k < p := lt_of_not_ge (fun hle => hnd (hW_small p hle hpp))
      simpa [K, Nat.cast_mul, Nat.cast_ofNat] using one_add_two_div_pow_le hgt
    have hexpand:∏ p ∈ S q, (1+(K:ℝ)/(p:ℝ)) =
        ∑ s ∈ (S q).powerset, (K:ℝ)^s.card/(∏ p ∈ s, (p:ℝ)) := by
      rw [prod_one_add]
      refine sum_congr rfl (fun s _ => ?_)
      rw [Finset.prod_div_distrib, prod_const]
    have hsplit:(∑ s ∈ (S q).powerset, (K:ℝ)^s.card/(∏ p ∈ s, (p:ℝ))) =
        (∑ s ∈ (S q).powerset.filter (fun s => ∏ p ∈ s, p ≤ A),
          (K:ℝ)^s.card/(∏ p ∈ s, (p:ℝ))) +
        (∑ s ∈ (S q).powerset.filter (fun s => A < ∏ p ∈ s, p),
          (K:ℝ)^s.card/(∏ p ∈ s, (p:ℝ))) := by
      have := (Finset.sum_filter_add_sum_filter_not (S q).powerset (fun s => ∏ p ∈ s, p ≤ A)
        (fun s => (K:ℝ)^s.card/(∏ p ∈ s, (p:ℝ)))).symm
      simpa [not_le] using this
    have htail := prod_tail_gt_le hK1 (hm_pos q hq) (hm_le q hq)
      (by simpa [K, Nat.cast_mul, Nat.cast_ofNat] using hA_big) (S q)
      (fun p hp => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,
        Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1⟩)
    calc
      ∏ p ∈ S q, (1+2/(p:ℝ))^k ≤ ∏ p ∈ S q, (1+(K:ℝ)/(p:ℝ)) :=
        prod_le_prod (fun _ _ => by positivity) hpt
      _ = _ := hexpand
      _ = _ := hsplit
      _ ≤ _ := add_le_add le_rfl htail
  have hQcard:(Qset.card:ℝ) ≤ (A:ℝ) := by
    have : Qset.card ≤ A := (card_le_cardF (filter_subset _ _)).trans (by rw [card_range])
    exact_mod_cast this
  let Dset := ((IccF 1 A).filter Squarefree).filter (fun d => d.Coprime W)
  have hlow:(∑ q ∈ Qset, ∑ s ∈ (S q).powerset.filter (fun s => ∏ p ∈ s, p ≤ A),
      (K:ℝ)^s.card/(∏ p ∈ s, (p:ℝ))) ≤
      ∑ d ∈ Dset, ((K:ℝ)^d.primeFactors.card/(d:ℝ)) *
        (((rangeF A).filter (fun q => d ∣ m q)).card : ℝ) := by
    have hinner:∀ q ∈ Qset,
        (∑ s ∈ (S q).powerset.filter (fun s => ∏ p ∈ s, p ≤ A),
          (K:ℝ)^s.card/(∏ p ∈ s, (p:ℝ))) ≤
        ∑ d ∈ Dset, if d ∣ m q then (K:ℝ)^d.primeFactors.card/(d:ℝ) else 0 := by
      intro q hq
      let Fq := (S q).powerset.filter (fun s => ∏ p ∈ s, p ≤ A)
      have hinj:Set.InjOn (fun s:Finset ℕ => ∏ p ∈ s, p) (Fq:Set (Finset ℕ)) := by
        intro s₁ hs₁ s₂ hs₂ heq
        dsimp only at heq
        have hp1:∀ p ∈ s₁, p.Prime := fun p hp =>
          Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_powerset.mp (mem_filter.mp hs₁).1 hp)).1
        have hp2:∀ p ∈ s₂, p.Prime := fun p hp =>
          Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_powerset.mp (mem_filter.mp hs₂).1 hp)).1
        have hpf1:(∏ p ∈ s₁, p).primeFactors = s₁ := primeFactors_prod hp1
        have hpf2:(∏ p ∈ s₂, p).primeFactors = s₂ := primeFactors_prod hp2
        rw [← hpf1, ← hpf2, heq]
      have hmaps:∀ s ∈ Fq, (∏ p ∈ s, p) ∈ Dset.filter (fun d => d ∣ m q) := by
        intro s hs
        have hsub := mem_powerset.mp (mem_filter.mp hs).1
        have hleA := (mem_filter.mp hs).2
        have hpp:∀ p ∈ s, p.Prime := fun p hp =>
          Nat.prime_of_mem_primeFactors (mem_filter.mp (hsub hp)).1
        have hpos:1 ≤ ∏ p ∈ s, p := prod_pos (fun p hp => (hpp p hp).pos)
        have hsq:Squarefree (∏ p ∈ s, p) := by
          rw [Nat.squarefree_iff_prime_squarefree]
          intro p hp' hsqdvd
          have hp_mem:p ∈ s := by
            have := Nat.mem_primeFactors.mpr ⟨hp', dvd_trans (dvd_mul_left p p) hsqdvd,
              Nat.ne_of_gt hpos⟩
            rwa [primeFactors_prod hpp] at this
          have hprod_eq:∏ r ∈ s, r = p * ∏ r ∈ s.erase p, r := (Finset.mul_prod_erase s id hp_mem).symm
          rw [hprod_eq] at hsqdvd
          have hdvd_er:p ∣ ∏ r ∈ s.erase p, r := (mul_dvd_mul_iff_left hp'.ne_zero).mp hsqdvd
          have hcop_er:p.Coprime (∏ r ∈ s.erase p, r) :=
            Nat.Coprime.prod_right (fun r hr =>
              (Nat.coprime_primes hp' (hpp r (Finset.mem_of_mem_erase hr))).mpr
                (Ne.symm (Finset.ne_of_mem_erase hr)))
          exact hp'.not_dvd_one (Nat.dvd_gcd dvd_rfl hdvd_er |>.trans (by rw [hcop_er.gcd_eq_one]))
        have hcop_d:(∏ p ∈ s, p).Coprime W :=
          Nat.Coprime.prod_left (fun p hp =>
            (hpp p hp).coprime_iff_not_dvd.mpr (mem_filter.mp (hsub hp)).2)
        have hdvd_m:(∏ p ∈ s, p) ∣ m q :=
          Finset.prod_primes_dvd (m q) (fun p hp => (hpp p hp).prime)
            (fun p hp => Nat.dvd_of_mem_primeFactors (mem_filter.mp (hsub hp)).1)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨memIccF.mpr ⟨hpos, hleA⟩, hsq⟩,
          hcop_d⟩, hdvd_m⟩
      rw [← sum_filter]
      calc
        (∑ s ∈ Fq, (K:ℝ)^s.card/(∏ p ∈ s, (p:ℝ)))
            = ∑ s ∈ Fq, (K:ℝ)^(∏ p ∈ s, p).primeFactors.card/(((∏ p ∈ s, p : ℕ):ℝ)) := by
              refine sum_congr rfl (fun s hs => ?_)
              have hpp:∀ p ∈ s, p.Prime := fun p hp =>
                Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_powerset.mp (mem_filter.mp hs).1 hp)).1
              rw [primeFactors_prod hpp, cast_prod]
        _ = ∑ d ∈ Fq.image (fun s => ∏ p ∈ s, p), (K:ℝ)^d.primeFactors.card/(d:ℝ) := by
            rw [sum_image hinj]
        _ ≤ ∑ d ∈ Dset.filter (fun d => d ∣ m q), (K:ℝ)^d.primeFactors.card/(d:ℝ) :=
            sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
              (fun _ _ _ => by positivity)
    calc
      _ ≤ ∑ q ∈ Qset, ∑ d ∈ Dset, if d ∣ m q then (K:ℝ)^d.primeFactors.card/(d:ℝ) else 0 :=
        sum_le_sum hinner
      _ = ∑ d ∈ Dset, ∑ q ∈ Qset, if d ∣ m q then (K:ℝ)^d.primeFactors.card/(d:ℝ) else 0 :=
        sum_comm
      _ ≤ ∑ d ∈ Dset, ((K:ℝ)^d.primeFactors.card/(d:ℝ)) *
            (((rangeF A).filter (fun q => d ∣ m q)).card : ℝ) := by
        refine sum_le_sum (fun d _ => ?_)
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        apply mulLeft_le _ (by positivity)
        have hsub:Qset.filter (fun q => d ∣ m q) ⊆ (rangeF A).filter (fun q => d ∣ m q) :=
          fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
        exact_mod_cast card_le_cardF hsub
  have hmain_sum:(∑ d ∈ Dset, ((K:ℝ)^d.primeFactors.card/(d:ℝ)) *
      (((rangeF A).filter (fun q => d ∣ m q)).card : ℝ)) ≤ 2*Real.exp (K:ℝ)*(A:ℝ) := by
    calc
      _ ≤ ∑ d ∈ Dset, ((K:ℝ)^d.primeFactors.card/(d:ℝ))*(2*(A:ℝ)/(d:ℝ)) := by
        refine sum_le_sum (fun d hd => ?_)
        have hdI := memIccF.mp (mem_filter.mp (mem_filter.mp hd).1).1
        have hcop_d := (mem_filter.mp hd).2
        have hcard := card_range_dvd_affine_le (A := A) hdI.1 hcop_d c r
        have hfeq:(rangeF A).filter (fun q => d ∣ m q) =
            (rangeF A).filter (fun q:ℕ => d ∣ ((W:ℤ)*((q:ℤ)-(c:ℤ))+(r:ℤ)).natAbs) := by
          ext q; simp only [mem_filter, hm_eq]
        have hcard':(((rangeF A).filter (fun q => d ∣ m q)).card : ℝ) ≤ (A:ℝ)/(d:ℝ)+1 := by
          rw [hfeq]; exact hcard
        have hd_le:(1:ℝ) ≤ (A:ℝ)/(d:ℝ) :=
          (one_le_div (cast_posN.mpr hdI.1)).mpr (by exact_mod_cast hdI.2)
        have h2:(((rangeF A).filter (fun q => d ∣ m q)).card : ℝ) ≤ 2*(A:ℝ)/(d:ℝ) := by
          linarith [show 2*(A:ℝ)/(d:ℝ) = (A:ℝ)/(d:ℝ)+(A:ℝ)/(d:ℝ) by ring]
        exact mulLeft_le h2 (by positivity)
      _ = 2*(A:ℝ)*∑ d ∈ Dset, (K:ℝ)^d.primeFactors.card/((d:ℝ)^2) := by
        rw [mul_sum]
        refine sum_congr rfl (fun d _ => ?_)
        ring
      _ ≤ 2*(A:ℝ)*∑ d ∈ (IccF 1 A).filter Squarefree, (K:ℝ)^d.primeFactors.card/((d:ℝ)^2) :=
        mulLeft_le (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
          (by positivity)
      _ ≤ 2*(A:ℝ)*Real.exp (K:ℝ) := mulLeft_le (sum_sqfree_inv_sq_le K A) (by positivity)
      _ = _ := by ring
  calc
    (∑ q ∈ Qset, ∏ p ∈ S q, (1+2/(p:ℝ))^k)
        ≤ ∑ q ∈ Qset, ((∑ s ∈ (S q).powerset.filter (fun s => ∏ p ∈ s, p ≤ A),
            (K:ℝ)^s.card/(∏ p ∈ s, (p:ℝ))) + 1) := sum_le_sum hstep1
    _ = (∑ q ∈ Qset, ∑ s ∈ (S q).powerset.filter (fun s => ∏ p ∈ s, p ≤ A),
            (K:ℝ)^s.card/(∏ p ∈ s, (p:ℝ))) + (Qset.card:ℝ) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ 2*Real.exp (K:ℝ)*(A:ℝ)+(A:ℝ) := add_le_add (hlow.trans hmain_sum) hQcard
    _ = (2*Real.exp (6*(k:ℝ))+1)*(A:ℝ) := by
      simp only [K, Nat.cast_mul, Nat.cast_ofNat]; ring

lemma prod_le_am_gm_fin {k:ℕ} (hk:1 ≤ k) (f:Fin k → ℝ) (hf:∀ i, 0 ≤ f i) :
    (∏ i:Fin k, f i) ≤ (1/(k:ℝ))*∑ i:Fin k, (f i)^k := by
  have hkpos:(0:ℝ) < (k:ℝ) := cast_posN.mpr hk
  have hsumw:(∑ _i:Fin k, (1/(k:ℝ))) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hkpos.ne']
  have hgm := Real.geom_mean_le_arith_mean_weighted (univF:Finset (Fin k))
    (fun _ => 1/(k:ℝ)) (fun i => (f i)^k)
    (fun _ _ => by positivity) hsumw (fun i _ => pow_nonneg (hf i) k)
  have hlhs:(∏ i:Fin k, ((f i)^k)^(1/(k:ℝ))) = ∏ i:Fin k, f i := by
    refine prod_congr rfl (fun i _ => ?_)
    rw [← rpow_natCast, ← rpow_mul (hf i), mul_one_div_cancel hkpos.ne', rpow_one]
  rw [hlhs, ← mul_sum] at hgm
  exact hgm

lemma card_coprime_shift_range {W:ℕ} (hW:0 < W) :
    ((rangeF W).filter (fun r => (1+r).Coprime W)).card = W.totient := by
  classical
  have hbij:((rangeF W).filter (fun r => (1+r).Coprime W)).card =
      ((rangeF W).filter (fun s => W.Coprime s)).card := by
    refine Finset.card_bij (fun r _ => (1+r) % W) ?_ ?_ ?_
    · intro r hr
      have hc := (mem_filter.mp hr).2
      refine mem_filter.mpr ⟨mem_rangeF.mpr (mod_ltN _ hW), ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec]
      exact hc.symm.gcd_eq_one
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1:r₁ < W := mem_rangeF.mp (mem_filter.mp hr₁).1
      have h2:r₂ < W := mem_rangeF.mp (mem_filter.mp hr₂).1
      have hm:1+r₁ ≡ 1+r₂ [MOD W] := heq
      have hm':r₁ ≡ r₂ [MOD W] := ModEq.add_left_cancel' 1 hm
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm'
      exact hm'
    · intro s hs
      have hsW:s < W := mem_rangeF.mp (mem_filter.mp hs).1
      have hsc:W.Coprime s := (mem_filter.mp hs).2
      refine ⟨(s+W-1) % W, mem_filter.mpr ⟨mem_rangeF.mpr (mod_ltN _ hW), ?_⟩, ?_⟩
      · have heq:(1+(s+W-1) % W) % W = s := by
          have h1:1+(s+W-1) = s+W := by omega
          calc
            (1+(s+W-1) % W) % W = (1+(s+W-1)) % W := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            _ = (s+W) % W := by rw [h1]
            _ = s % W := Nat.add_mod_right s W
            _ = s := Nat.mod_eq_of_lt hsW
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, heq, Nat.gcd_comm]
        exact hsc.gcd_eq_one
      · have h1:1+(s+W-1) = s+W := by omega
        calc
          (1+(s+W-1) % W) % W = (1+(s+W-1)) % W := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (s+W) % W := by rw [h1]
          _ = s % W := Nat.add_mod_right s W
          _ = s := Nat.mod_eq_of_lt hsW
  rw [hbij, Nat.totient_eq_card_coprime]

lemma sum_collision_prod_le {k W A:ℕ} (hk:1 ≤ k) (hW:0 < W)
    (hW_small:∀ p ≤ 2*k, p.Prime → p ∣ W) (hW_le_A:W ≤ A)
    (hA_big:((1+6*(k:ℝ))^(max 256 ((6*k)^2)))^4 ≤ (A:ℝ))
    (h:Fin k → ℕ) (hh_mul:∀ i, ∃ c, c ≤ A ∧ h i = W*c) :
    (∑ t ∈ (rangeF (W*A)).filter (fun t => (1+t).Coprime W ∧ ∀ i, t ≠ h i),
      ∏ p ∈ ((univF:Finset (Fin k)).biUnion (fun i => (Nat.dist t (h i)).primeFactors)).filter
        (fun p => ¬ p ∣ W), (1+localWt p)) ≤
      (2*Real.exp (6*(k:ℝ))+1)*((W.totient:ℝ)/(W:ℝ))*((W*A:ℕ):ℝ) := by
  classical
  let Tcop := (rangeF (W*A)).filter (fun t => (1+t).Coprime W ∧ ∀ i, t ≠ h i)
  let Rcop := (rangeF W).filter (fun r => (1+r).Coprime W)
  have hpoint:∀ t ∈ Tcop,
      (∏ p ∈ ((univF:Finset (Fin k)).biUnion (fun i => (Nat.dist t (h i)).primeFactors)).filter
          (fun p => ¬ p ∣ W), (1+localWt p)) ≤
      (1/(k:ℝ))*∑ i:Fin k,
        ∏ p ∈ (Nat.dist t (h i)).primeFactors.filter (fun p => ¬ p ∣ W), (1+2/(p:ℝ))^k := by
    intro t _
    let U := ((univF:Finset (Fin k)).biUnion (fun i => (Nat.dist t (h i)).primeFactors)).filter
      (fun p => ¬ p ∣ W)
    let Si:Fin k → Finset ℕ := fun i => (Nat.dist t (h i)).primeFactors.filter (fun p => ¬ p ∣ W)
    have hU_eq:U = (univF:Finset (Fin k)).biUnion Si := by
      ext p
      simp only [U, Si, mem_filter, Finset.mem_biUnion, mem_univF, true_and]
      tauto
    have h1:∏ p ∈ U, (1+localWt p) ≤ ∏ i:Fin k, ∏ p ∈ Si i, (1+2/(p:ℝ)) := by
      have hbi:∏ p ∈ (univF:Finset (Fin k)).biUnion Si, (1+localWt p) ≤
          ∏ i:Fin k, ∏ p ∈ Si i, (1+localWt p) := by
        have hge1:∀ p ∈ (univF:Finset (Fin k)).biUnion Si, 1 ≤ 1+localWt p := by
          intro p hp
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
          have hpp := Nat.prime_of_mem_primeFactors (mem_filter.mp hi).1
          linarith [localWt_nonneg hpp]
        have haux:∀ (s:Finset (Fin k)),
            (∏ p ∈ s.biUnion Si, (1+localWt p)) ≤ ∏ i ∈ s, ∏ p ∈ Si i, (1+localWt p) := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.biUnion_insert, prod_insert ha]
            have hunion:(∏ p ∈ Si a ∪ s.biUnion Si, (1+localWt p)) *
                (∏ p ∈ Si a ∩ s.biUnion Si, (1+localWt p)) =
                (∏ p ∈ Si a, (1+localWt p)) * (∏ p ∈ s.biUnion Si, (1+localWt p)) :=
              Finset.prod_union_inter
            have hinter:1 ≤ ∏ p ∈ Si a ∩ s.biUnion Si, (1+localWt p) :=
              Finset.one_le_prod (fun p hp =>
                hge1 p (Finset.mem_biUnion.mpr ⟨a, mem_univF a, (Finset.mem_inter.mp hp).1⟩))
            have hle1:∏ p ∈ Si a ∪ s.biUnion Si, (1+localWt p) ≤
                (∏ p ∈ Si a, (1+localWt p)) * (∏ p ∈ s.biUnion Si, (1+localWt p)) := by
              nlinarith [hunion, hinter,
                prod_nonneg (s := Si a ∪ s.biUnion Si) (f := fun p => 1+localWt p)
                  (fun p hp => zero_le_one.trans (hge1 p (by
                    rcases mem_unionF.mp hp with h1 | h2
                    · exact Finset.mem_biUnion.mpr ⟨a, mem_univF a, h1⟩
                    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2
                      exact Finset.mem_biUnion.mpr ⟨j, mem_univF j, hj⟩)))]
            exact hle1.trans (mulLeft_le ih (prod_nonneg (fun p hp =>
              zero_le_one.trans (hge1 p (Finset.mem_biUnion.mpr ⟨a, mem_univF a, hp⟩)))))
        exact haux univF
      rw [hU_eq]
      refine hbi.trans (prod_le_prod (fun i _ => prod_nonneg (fun p hp =>
        by linarith [localWt_nonneg (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)]))
        (fun i _ => prod_le_prod (fun p hp =>
          by linarith [localWt_nonneg (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)])
          (fun p hp => ?_)))
      have hpp := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      have hp2:(2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hp0:(0:ℝ) < p := by linarith
      have hle:localWt p ≤ 2/(p:ℝ) := by
        unfold localWt
        rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hp0]
        linarith
      linarith
    have h2 := prod_le_am_gm_fin hk (fun i => ∏ p ∈ Si i, (1+2/(p:ℝ)))
      (fun i => prod_nonneg (fun _ _ => by positivity))
    have h3:∀ i:Fin k, (∏ p ∈ Si i, (1+2/(p:ℝ)))^k = ∏ p ∈ Si i, (1+2/(p:ℝ))^k :=
      fun i => (prod_pow _ _ _).symm
    simp_rw [h3] at h2
    exact h1.trans h2
  have hsingle:∀ i:Fin k,
      (∑ t ∈ Tcop, ∏ p ∈ (Nat.dist t (h i)).primeFactors.filter (fun p => ¬ p ∣ W), (1+2/(p:ℝ))^k) ≤
      (2*Real.exp (6*(k:ℝ))+1)*(W.totient:ℝ)*(A:ℝ) := by
    intro i
    obtain ⟨c, hcA, hhi⟩ := hh_mul i
    have hmap_sum:(∑ t ∈ Tcop,
        ∏ p ∈ (Nat.dist t (h i)).primeFactors.filter (fun p => ¬ p ∣ W), (1+2/(p:ℝ))^k) ≤
      ∑ r ∈ Rcop, ∑ q ∈ (rangeF A).filter (fun q => W*q+r ≠ W*c),
        ∏ p ∈ (Nat.dist (W*q+r) (W*c)).primeFactors.filter (fun p => ¬ p ∣ W), (1+2/(p:ℝ))^k := by
      let f:ℕ → ℝ := fun t =>
        ∏ p ∈ (Nat.dist t (W*c)).primeFactors.filter (fun p => ¬ p ∣ W), (1+2/(p:ℝ))^k
      have hrew:∀ t, ∏ p ∈ (Nat.dist t (h i)).primeFactors.filter (fun p => ¬ p ∣ W), (1+2/(p:ℝ))^k = f t := by
        intro t; rw [hhi]
      simp_rw [hrew]
      let Pset := (Rcop ×ˢ rangeF A).filter (fun rq => W*rq.2+rq.1 ≠ W*c)
      have hprod_eq:(∑ r ∈ Rcop, ∑ q ∈ (rangeF A).filter (fun q => W*q+r ≠ W*c), f (W*q+r)) =
          ∑ rq ∈ Pset, f (W*rq.2+rq.1) := by
        dsimp only [Pset]
        simp only [sum_filter]
        rw [Finset.sum_product]
      rw [hprod_eq]
      have hinj:Set.InjOn (fun t => (t % W, t / W)) (Tcop:Set ℕ) := by
        intro t₁ _ t₂ _ heq
        dsimp only at heq
        have h1 := Prod.mk.inj heq
        have hd1 := Nat.div_add_mod t₁ W
        have hd2 := Nat.div_add_mod t₂ W
        rw [h1.1, h1.2] at hd1
        omega
      have hmaps:∀ t ∈ Tcop, (t % W, t / W) ∈ Pset := by
        intro t ht
        obtain ⟨htr, hcop, hne⟩ := mem_filter.mp ht
        have htWA:t < W*A := mem_rangeF.mp htr
        have hmod_lt:t % W < W := mod_ltN t hW
        have hdiv_lt:t / W < A := (Nat.div_lt_iff_lt_mul hW).mpr (by rwa [Nat.mul_comm])
        have hcop_r:(1+t % W).Coprime W := by
          have hm:(1+t % W) % W = (1+t) % W := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hm,
            ← Nat.gcd_rec, Nat.gcd_comm]
          exact hcop.gcd_eq_one
        have heq_t:W*(t/W)+t%W = t := Nat.div_add_mod t W
        refine mem_filter.mpr ⟨mem_productF.mpr ⟨mem_filter.mpr ⟨mem_rangeF.mpr hmod_lt, hcop_r⟩,
          mem_rangeF.mpr hdiv_lt⟩, ?_⟩
        rw [heq_t, ← hhi]
        exact hne i
      calc
        ∑ t ∈ Tcop, f t
            = ∑ t ∈ Tcop, f (W*(t/W)+t%W) :=
              sum_congr rfl (fun t _ => by rw [Nat.div_add_mod])
        _ = ∑ rq ∈ Tcop.image (fun t => (t % W, t / W)), f (W*rq.2+rq.1) := by
            rw [sum_image hinj]
        _ ≤ ∑ rq ∈ Pset, f (W*rq.2+rq.1) :=
            sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
              (fun _ _ _ => prod_nonneg (fun _ _ => by positivity))
    calc
      _ ≤ ∑ r ∈ Rcop, (2*Real.exp (6*(k:ℝ))+1)*(A:ℝ) :=
        hmap_sum.trans (sum_le_sum (fun r hr =>
          sum_affine_prod_le hk hW hW_small hW_le_A hA_big c r hcA
            (mem_rangeF.mp (mem_filter.mp hr).1)))
      _ = (Rcop.card:ℝ)*((2*Real.exp (6*(k:ℝ))+1)*(A:ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ = (2*Real.exp (6*(k:ℝ))+1)*(W.totient:ℝ)*(A:ℝ) := by
        rw [show Rcop.card = W.totient from card_coprime_shift_range hW]; ring
  have hkpos:(0:ℝ) < (k:ℝ) := cast_posN.mpr hk
  have hWpos:(0:ℝ) < (W:ℝ) := cast_posN.mpr hW
  calc
    _ ≤ ∑ t ∈ Tcop, (1/(k:ℝ))*∑ i:Fin k,
          ∏ p ∈ (Nat.dist t (h i)).primeFactors.filter (fun p => ¬ p ∣ W), (1+2/(p:ℝ))^k :=
      sum_le_sum hpoint
    _ = (1/(k:ℝ))*∑ i:Fin k, ∑ t ∈ Tcop,
          ∏ p ∈ (Nat.dist t (h i)).primeFactors.filter (fun p => ¬ p ∣ W), (1+2/(p:ℝ))^k := by
      rw [← mul_sum, sum_comm]
    _ ≤ (1/(k:ℝ))*∑ _i:Fin k, (2*Real.exp (6*(k:ℝ))+1)*(W.totient:ℝ)*(A:ℝ) :=
      mulLeft_le (sum_le_sum (fun i _ => hsingle i)) (by positivity)
    _ = (2*Real.exp (6*(k:ℝ))+1)*(W.totient:ℝ)*(A:ℝ) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hkpos.ne']
    _ = (2*Real.exp (6*(k:ℝ))+1)*((W.totient:ℝ)/(W:ℝ))*((W*A:ℕ):ℝ) := by
      rw [cast_mul]
      field_simp [hWpos.ne']

-- ### Block 4: Pigeonhole extraction & Pintz rational-shift consecutive-prime theorem

lemma exists_consecutive_primes_of_pigeonhole {k n:ℕ} (hk2:2 ≤ k) {h:Fin k → ℕ}
    (hh:StrictMono h)
    (hcount:((Finset.Ioo (h ⟨0, by omega⟩) (h ⟨k-1, by omega⟩)).filter
      (fun t => (∀ i:Fin k, t ≠ h i) ∧ (n+t).Prime)).card + 1 <
      ((univF:Finset (Fin k)).filter (fun i => (n+h i).Prime)).card) :
    ∃ i j:Fin k, i < j ∧ ∃ r:ℕ,
      Nat.nth Nat.Prime r = n+h i ∧ Nat.nth Nat.Prime (r+1) = n+h j := by
  classical
  let PH := (univF:Finset (Fin k)).filter (fun i => (n+h i).Prime)
  let Pout := (Finset.Ioo (h ⟨0, by omega⟩) (h ⟨k-1, by omega⟩)).filter
    (fun t => (∀ i:Fin k, t ≠ h i) ∧ (n+t).Prime)
  let m := PH.card
  have hcount':Pout.card + 1 < m := hcount
  have hm2:2 ≤ m := by omega
  let e:Fin m ≃o PH := PH.orderIsoOfFin rfl
  let idx:Fin m → Fin k := fun u => (e u).val
  have hidx_mono:StrictMono idx := fun u v huv => by
    change (e u : Fin k) < (e v : Fin k)
    exact e.strictMono huv
  have hidx_prime:∀ u:Fin m, (n+h (idx u)).Prime := fun u =>
    (mem_filter.mp (e u).2).2
  have hno_between:∀ (u:Fin (m-1)) (l:Fin k),
      idx ⟨u.val, by omega⟩ < l → l < idx ⟨u.val+1, by omega⟩ → ¬ (n+h l).Prime := by
    intro u l hlo hhi hpl
    have hlPH:l ∈ PH := mem_filter.mpr ⟨mem_univF _, hpl⟩
    let v:Fin m := e.symm ⟨l, hlPH⟩
    have hv:idx v = l := by
      change (e (e.symm ⟨l, hlPH⟩)).val = l
      simp
    have hv1:⟨u.val, by omega⟩ < v := hidx_mono.lt_iff_lt.mp (hv.symm ▸ hlo)
    have hv2:v < ⟨u.val+1, by omega⟩ := hidx_mono.lt_iff_lt.mp (hv.symm ▸ hhi)
    have hval1:u.val < v.val := hv1
    have hval2:v.val < u.val+1 := hv2
    omega
  by_contra hnone
  push Not at hnone
  have hnth_mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hmid:∀ u:Fin (m-1), ∃ t ∈ Pout,
      h (idx ⟨u.val, by omega⟩) < t ∧ t < h (idx ⟨u.val+1, by omega⟩) := by
    intro u
    let i := idx ⟨u.val, by omega⟩
    let j := idx ⟨u.val+1, by omega⟩
    have hij:i < j := hidx_mono (Fin.mk_lt_mk.mpr (by omega))
    obtain ⟨r, hr⟩ : ∃ r:ℕ, Nat.nth Nat.Prime r = n+h i :=
      Nat.subset_range_nth (hidx_prime ⟨u.val, by omega⟩)
    obtain ⟨s, hs⟩ : ∃ s:ℕ, Nat.nth Nat.Prime s = n+h j :=
      Nat.subset_range_nth (hidx_prime ⟨u.val+1, by omega⟩)
    have hrs:r < s := hnth_mono.lt_iff_lt.mp (by rw [hr, hs]; have := hh hij; omega)
    have hnext_gt:n+h i < Nat.nth Nat.Prime (r+1) := by
      rw [← hr]; exact hnth_mono (Nat.lt_succ_self r)
    have hnext_le:Nat.nth Nat.Prime (r+1) ≤ n+h j := by
      rw [← hs]; exact hnth_mono.monotone (by omega)
    have hnext_ne:Nat.nth Nat.Prime (r+1) ≠ n+h j := hnone i j hij r hr
    have hnext_lt:Nat.nth Nat.Prime (r+1) < n+h j := lt_of_le_of_ne hnext_le hnext_ne
    let t:ℕ := Nat.nth Nat.Prime (r+1) - n
    have hnt:n+t = Nat.nth Nat.Prime (r+1) := by omega
    have hti:h i < t := by omega
    have htj:t < h j := by omega
    have ht_prime:(n+t).Prime := hnt ▸ Nat.prime_nth_prime (r+1)
    have ht_notH:∀ l:Fin k, t ≠ h l := by
      intro l htl
      have hil:i < l := hh.lt_iff_lt.mp (htl ▸ hti)
      have hlj:l < j := hh.lt_iff_lt.mp (htl ▸ htj)
      exact hno_between u l hil hlj (htl ▸ ht_prime)
    have hi0:h ⟨0, by omega⟩ ≤ h i := hh.monotone (show (⟨0, by omega⟩ : Fin k) ≤ i by
      change 0 ≤ i.val; omega)
    have hjk:h j ≤ h ⟨k-1, by omega⟩ := hh.monotone (show j ≤ ⟨k-1, by omega⟩ by
      change j.val ≤ k-1; omega)
    refine ⟨t, mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ht_notH, ht_prime⟩,
      hti, htj⟩
  choose f hf_mem hf_lo hf_hi using hmid
  have hf_inj:Injective f := by
    intro u v heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with huv | hvu
    · have hle:h (idx ⟨u.val+1, by omega⟩) ≤ h (idx ⟨v.val, by omega⟩) :=
        hh.monotone (hidx_mono.monotone (show (⟨u.val+1, by omega⟩ : Fin m) ≤ ⟨v.val, by omega⟩ by
          change u.val+1 ≤ v.val; exact huv))
      have hlt:f u < f v := lt_of_lt_of_le (hf_hi u) (le_trans hle (hf_lo v).le)
      omega
    · have hle:h (idx ⟨v.val+1, by omega⟩) ≤ h (idx ⟨u.val, by omega⟩) :=
        hh.monotone (hidx_mono.monotone (show (⟨v.val+1, by omega⟩ : Fin m) ≤ ⟨u.val, by omega⟩ by
          change v.val+1 ≤ u.val; exact hvu))
      have hlt:f v < f u := lt_of_lt_of_le (hf_hi v) (le_trans hle (hf_lo u).le)
      omega
  have hcard_le:m-1 ≤ Pout.card := by
    calc
      m-1 = (univF:Finset (Fin (m-1))).card := by simp
      _ = ((univF:Finset (Fin (m-1))).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ Pout.card := card_le_cardF (Finset.image_subset_iff.mpr (fun u _ => hf_mem u))
  omega

set_option maxHeartbeats 800000 in
lemma pintz_rational_core (hbv:HasBombieriVinogradov) :
    ∃ (k:ℕ) (c₀:ℝ), 2 ≤ k ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧
      ∀ (Q:ℕ) (a:Fin k → ℕ), 0 < Q → StrictMono a →
        (∀ i, (a i:ℝ) < c₀*(Q:ℝ)) →
        ∀ ε > (0:ℝ), ∀ X:ℕ,
          ∃ (n:ℕ) (h:Fin k → ℕ), X ≤ n ∧ StrictMono h ∧
            (∀ i, |(h i:ℝ)/Real.log (n:ℝ)-(a i:ℝ)/(Q:ℝ)| < ε) ∧
            ∃ i j:Fin k, i < j ∧ ∃ r:ℕ,
              Nat.nth Nat.Prime r = n+h i ∧ Nat.nth Nat.Prime (r+1) = n+h j := by
  classical
  obtain ⟨k, L, hk2, hL1, c, _, hc, hI, hvar⟩ := exists_maynard_wts_ge2 (128*3)
  have hk1:1 ≤ k := by omega
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let I := ∑ a:Fin k → Fin L, (c a)^2
  let Jm:Fin k → ℝ := fun m => ∑ a ∈
    (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩),
    (∑ j:Fin L, c (update a m j))^2
  let J := ∑ m:Fin k, Jm m
  have hI':0 < I := hI
  have hL':(0:ℝ) < L := cast_posN.mpr hL1
  have hIJ:384*I < J/(L:ℝ) := by
    change 128*3*I < (1/(L:ℝ))*J at hvar
    rw [one_div_mul_eq_div] at hvar
    linarith
  have hI_J:I ≤ J := by
    have h1 := (lt_div_iff₀ hL').mp hIJ
    have hL_ge1:(1:ℝ) ≤ L := by exact_mod_cast hL1
    nlinarith
  obtain ⟨ε, hε, hεI, hεJ⟩ := small_error_budget (k := k) hI'
  obtain ⟨D₀, hD₀, hmodel⟩ := exists_sieve_model_approximation hL1 c hε
  let K_card := Fintype.card (Finset (Fin k) × Finset (Fin k))
  let D := max D₀ (max (8*K_card) (2*k+1))
  have hD2:2 ≤ D := le_trans hD₀ (le_max_left _ _)
  let C_mod:ℝ := (coeffBound c)^2*3*(9*(L:ℝ))^k
  let C_coll:ℝ := 2*Real.exp (6*(k:ℝ))+1
  have hCmod:0 < C_mod := by
    have := coeffBound_pos c
    dsimp [C_mod]; positivity
  have hCcoll:0 < C_coll := by dsimp [C_coll]; positivity
  let c₀:ℝ := min 1 (I/(4*C_mod*C_coll+1))
  have hc₀_pos:0 < c₀ := lt_min zero_lt_one (div_pos hI' (by positivity))
  have hc₀_le1:c₀ ≤ 1 := min_le_left _ _
  have hc₀_bud:2*C_mod*C_coll*c₀ ≤ I/2 := by
    have h1:c₀ ≤ I/(4*C_mod*C_coll+1) := min_le_right _ _
    have hden:0 < 4*C_mod*C_coll+1 := by positivity
    calc
      2*C_mod*C_coll*c₀ ≤ 2*C_mod*C_coll*(I/(4*C_mod*C_coll+1)) :=
        mulLeft_le h1 (by positivity)
      _ ≤ I/2 := by
        rw [← mul_div_assoc, div_le_iff₀ hden]
        nlinarith
  refine ⟨k, c₀, hk2, hc₀_pos, hc₀_le1, ?_⟩
  intro Q a hQ ha_mono ha_lt ε_acc hε_acc X_min
  let k_last:Fin k := ⟨k-1, by omega⟩
  have ha_last_pos:0 < a k_last := by
    have hlt:(⟨0, by omega⟩ : Fin k) < k_last := Fin.mk_lt_mk.mpr (by omega)
    have := ha_mono hlt
    omega
  let M_max := max D (a k_last)
  let W := M_max.factorial
  have hW:0 < W := Nat.factorial_pos M_max
  have hW_D:∀ p ≤ D, p.Prime → p ∣ W := fun p hp hpp =>
    Nat.dvd_factorial hpp.pos (hp.trans (le_max_left _ _))
  have hW_D₀:∀ p ≤ D₀, p.Prime → p ∣ W := fun p hp hpp =>
    hW_D p (hp.trans (le_max_left _ _)) hpp
  have hW_small:∀ p ≤ 2*k, p.Prime → p ∣ W := fun p hp hpp =>
    hW_D p (le_trans (by omega) ((le_max_right _ _).trans (le_max_right _ _))) hpp
  have hW_a:∀ p ≤ a k_last, p.Prime → p ∣ W := fun p hp hpp =>
    Nat.dvd_factorial hpp.pos (hp.trans (le_max_right _ _))
  have h2W:2 ∣ W := hW_D 2 hD2 Nat.prime_two
  let A_fn:ℕ → ℕ := fun e => 2^e * a k_last
  let h_fn:ℕ → Fin k → ℕ := fun e i => W*(2^e * a i)
  let X_fn:ℕ → ℝ := fun e => Real.exp ((Q:ℝ)*(W:ℝ)*(2:ℝ)^e)
  have hX_tendsto:Tendsto X_fn atTop atTop := by
    have h2:Tendsto (fun e:ℕ => (2:ℝ)^e) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hmul:Tendsto (fun e:ℕ => ((Q:ℝ)*(W:ℝ))*(2:ℝ)^e) atTop atTop :=
      h2.const_mul_atTop (by positivity)
    exact Real.tendsto_exp_atTop.comp (by simpa [mul_assoc] using hmul)
  have hA_tendsto:Tendsto (fun e:ℕ => (A_fn e:ℝ)) atTop atTop := by
    have h2:Tendsto (fun e:ℕ => (2:ℝ)^e) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hmul:Tendsto (fun e:ℕ => (a k_last:ℝ)*(2:ℝ)^e) atTop atTop :=
      h2.const_mul_atTop (cast_posN.mpr ha_last_pos)
    refine hmul.congr (fun e => ?_)
    dsimp [A_fn]; push_cast; ring
  have hscale_div:Tendsto (fun X:ℝ => sieveMomentScale W L X (none:Option (Fin k))/X) atTop atTop := by
    have hU := (tendsto_boxScale_atTop hW hL1).comp tendsto_sieveRadius
    have hUk:Tendsto (fun X:ℝ => boxScale W L (sieveRad X)^k) atTop atTop :=
      (tendsto_pow_atTop (by omega : k ≠ 0)).comp hU
    have hcpos:(0:ℝ) < 1/(2*(W:ℝ)) := by positivity
    refine (hUk.const_mul_atTop hcpos).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    unfold sieveMomentScale sieveDegree
    simp only [Option.elim_none, Nat.add_zero, Fintype.card_fin]
    field_simp [hX.ne', (cast_posN.mpr hW).ne']
  have hev_X:∀ᶠ X:ℝ in atTop,
      (∀ m:Option (Fin k),
        |modelMoment W (sieveRad X) (boxArrayWt (sieveRad X) c) m /
            boxScale W L (sieveRad X)^sieveDegree m -
          boxPoly c m (fun _ => 1)| ≤ ε) ∧
      eulerProd W (sieveRad X) ≤ (9*(L:ℝ))*boxScale W L (sieveRad X) ∧
      (∀ (h:Fin k → ℕ), (∀ i, (1+h i).Coprime W) →
        (∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p)) →
        |momentAt W 1 X c h none -
          (X/2/(W:ℝ))*modelMoment W (sieveRad X) (boxArrayWt (sieveRad X) c) none| ≤ X) ∧
      (∀ (h:Fin k → ℕ), (∀ i, (1+h i).Coprime W) →
        (∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p)) →
        (∀ i, (h i:ℝ) ≤ X) → ∀ m:Fin k,
        |momentAt W 1 X c h (some m) -
          (X/2/(W.totient:ℝ))*modelMoment W (sieveRad X) (boxArrayWt (sieveRad X) c) (some m)| ≤ X) ∧
      (∀ (h:Fin k → ℕ),
        (∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p)) →
        ∀ t:ℕ, (t:ℝ) ≤ X → (1+t).Coprime W →
        |shiftMomentAt W 1 X c h t -
          (X/2/(W.totient:ℝ))*modelMomentPrime W (sieveRad X) (boxArrayWt (sieveRad X) c)
            (fun p => shiftMask h t p)| ≤ X) ∧
      (2 ≤ sieveRad X ∧ sieveRad X ≤ X/2) ∧
      1 ≤ boxScale W L (sieveRad X) ∧
      2*(W:ℝ)/ε ≤ boxScale W L (sieveRad X) ∧
      max 16 (max (2*(X_min:ℝ)+4) (max (4*(W:ℝ)+4) (Real.exp (max 2 (2/ε_acc+2))))) ≤ X ∧
      4/I ≤ sieveMomentScale W L X (none:Option (Fin k))/X := by
    have hU := (tendsto_boxScale_atTop hW hL1).comp tendsto_sieveRadius
    filter_upwards [
      tendsto_sieveRadius.eventually (hmodel W hW hW_D₀),
      tendsto_sieveRadius.eventually (eventual_sieveEulerProduct_le_scale hW hL1),
      eventually_observed_none_error_uniform (ν := 1) hW hL1 c hc,
      eventually_observed_some_error_uniform (ν := 1) hW hL1 hbv c hc,
      eventually_observed_shift_error_uniform (ν := 1) hW hL1 hbv c hc,
      eventually_sieveRadius_geometry,
      hU.eventually_ge_atTop (1:ℝ),
      hU.eventually_ge_atTop (2*(W:ℝ)/ε),
      eventually_ge_atTop (max 16 (max (2*(X_min:ℝ)+4) (max (4*(W:ℝ)+4) (Real.exp (max 2 (2/ε_acc+2)))))),
      hscale_div.eventually_ge_atTop (4/I)]
      with X h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  let A_thresh:ℝ := max (W:ℝ) (((1+6*(k:ℝ))^(max 256 ((6*k)^2)))^4)
  obtain ⟨e, heX, heA⟩ := ((hX_tendsto.eventually hev_X).and
    (hA_tendsto.eventually_ge_atTop A_thresh)).exists
  obtain ⟨hmod, heuler, hobs_none, hobs_some, hobs_shift, hgeom, hU1, hU2, hXbig, hscale_big⟩ := heX
  let X := X_fn e
  let h := h_fn e
  let A := A_fn e
  let R := sieveRad X
  have hX16:16 ≤ X := (le_max_left _ _).trans hXbig
  have hXpos:0 < X := by linarith
  have hXmin:2*(X_min:ℝ)+4 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hXbig)
  have hXW:4*(W:ℝ)+4 ≤ X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hXbig))
  have hXexp:Real.exp (max 2 (2/ε_acc+2)) ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hXbig))
  have hlogX_eq:realLog X = (Q:ℝ)*(W:ℝ)*(2:ℝ)^e := Real.log_exp _
  have hlogX_ge:max 2 (2/ε_acc+2) ≤ realLog X := (Real.le_log_iff_exp_le hXpos).mpr hXexp
  have hlogX2:2 ≤ realLog X := (le_max_left _ _).trans hlogX_ge
  have hlogX_pos:0 < realLog X := by linarith
  have hlog_half:realLog X / 2 ≤ realLog (X/2) := by
    rw [Real.log_div hXpos.ne' (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have hlog_half_eps:2/ε_acc ≤ realLog (X/2) := by
    rw [Real.log_div hXpos.ne' (by norm_num)]
    have : 2/ε_acc+2 ≤ realLog X := (le_max_right _ _).trans hlogX_ge
    linarith [Real.log_two_lt_d9]
  have hh_mono:StrictMono h := fun i j hij =>
    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (ha_mono hij) (by positivity)) hW
  have hcop:∀ i:Fin k, (1+h i).Coprime W := by
    intro i
    change (1+W*(2^e*a i)).Coprime W
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 := Nat.gcd_dvd_left (1+W*(2^e*a i)) W
    have h2 := Nat.gcd_dvd_right (1+W*(2^e*a i)) W
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_left h2 _)).mp h1)
  have hsep:∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p) := by
    intro p hpp hnd
    have hle_eq:∀ i j:Fin k, i ≤ j → h i % p = h j % p → i = j := by
      intro i j hij heq
      by_contra hne
      have hlt:i < j := lt_of_le_of_ne hij hne
      have hdiff:p ∣ h j - h i := by
        have h1:h i ≡ h j [MOD p] := heq
        exact (Nat.modEq_iff_dvd' (hh_mono.monotone hij)).mp h1
      have hfac:h j - h i = W*(2^e*(a j - a i)) := by
        dsimp [h, h_fn]
        rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib]
      rw [hfac] at hdiff
      rcases hpp.dvd_mul.mp hdiff with hW' | hrest
      · exact hnd hW'
      · rcases hpp.dvd_mul.mp hrest with hpow | hadiff
        · have hp2:p ∣ 2 := hpp.dvd_of_dvd_pow hpow
          exact hnd (dvd_trans hp2 h2W)
        · have hpos:0 < a j - a i := Nat.sub_pos_of_lt (ha_mono hlt)
          have hle_last:a j - a i ≤ a k_last := by
            have : a j ≤ a k_last := ha_mono.monotone (show j ≤ k_last by change j.val ≤ k-1; omega)
            omega
          exact hnd (hW_a p ((le_of_dvdN hpos hadiff).trans hle_last) hpp)
    intro i j heq
    rcases le_total i j with hij | hji
    · exact hle_eq i j hij heq
    · exact (hle_eq j i hji heq.symm).symm
  have hh_ratio:∀ i:Fin k, (h i:ℝ)/realLog X = (a i:ℝ)/(Q:ℝ) := by
    intro i
    dsimp [h, h_fn]
    rw [hlogX_eq]
    push_cast
    have hQne:(Q:ℝ) ≠ 0 := (cast_posN.mpr hQ).ne'
    have hWne:(W:ℝ) ≠ 0 := (cast_posN.mpr hW).ne'
    have h2ne:(2:ℝ)^e ≠ 0 := by positivity
    field_simp [hQne, hWne, h2ne]
  have hWA_eq:W*A = h k_last := rfl
  have hWA_div:((W*A:ℕ):ℝ)/realLog X < c₀ := by
    rw [hWA_eq, hh_ratio k_last]
    exact (div_lt_iff₀ (cast_posN.mpr hQ)).mpr (ha_lt k_last)
  have hWA_le_X:((W*A:ℕ):ℝ) ≤ X := by
    have h1:((W*A:ℕ):ℝ) < c₀*realLog X := (div_lt_iff₀ hlogX_pos).mp hWA_div
    have h2:c₀*realLog X ≤ realLog X := by nlinarith
    have h3:realLog X ≤ X := by linarith [Real.log_le_sub_one_of_pos hXpos]
    linarith
  have hh_le_X:∀ i:Fin k, (h i:ℝ) ≤ X := fun i =>
    (cast_le.mpr (hh_mono.monotone (show i ≤ k_last by change i.val ≤ k-1; omega))).trans hWA_le_X
  let s := sieveMomentScale W L X (none:Option (Fin k))
  have hs_pos:0 < s := by
    unfold s sieveMomentScale
    simp only [Option.elim_none]
    exact mul_pos (div_pos (div_pos hXpos (by norm_num)) (cast_posN.mpr hW))
      (pow_pos (by linarith : 0 < boxScale W L R) _)
  have h2X_le:2*X ≤ (I/2)*s := by
    have h1:(4/I)*X ≤ s := (le_div_iff₀ hXpos).mp hscale_big
    have h2 := mulLeft_le h1 hI'.le
    have heq:I*((4/I)*X) = 4*X := by field_simp [hI'.ne']
    rw [heq] at h2
    linarith only [h2]
  have hmom_between:∀ m:Option (Fin k),
      (boxPoly c m (fun _ => 1)-2*ε)*sieveMomentScale W L X m ≤ momentAt W 1 X c h m ∧
      momentAt W 1 X c h m ≤ (boxPoly c m (fun _ => 1)+2*ε)*sieveMomentScale W L X m := by
    intro m
    let P := m.elim (W:ℝ) (fun _ => (W.totient:ℝ))
    have hP:0 < P := by
      cases m
      · exact cast_posN.mpr hW
      · exact cast_posN.mpr (totient_pos.mpr hW)
    have hPW:P ≤ (W:ℝ) := by
      cases m
      · exact le_rfl
      · exact cast_le.mpr (Nat.totient_le W)
    have hdeg:1 ≤ sieveDegree m := by unfold sieveDegree; simp; omega
    have hUpos:0 < boxScale W L R := lt_of_lt_of_le zero_lt_one hU1
    have hpow:boxScale W L R ≤ boxScale W L R ^ sieveDegree m :=
      (pow_one _).symm.trans_le (pow_le_pow_right₀ hU1 hdeg)
    have hεpow:2*P ≤ ε*boxScale W L R ^ sieveDegree m := by
      have h1:2*(W:ℝ) ≤ boxScale W L R * ε := (div_le_iff₀ hε).mp hU2
      have h2 := mulRight_le hpow hε.le
      have h3 := mulLeft_le hPW (by norm_num:(0:ℝ) ≤ 2)
      linarith only [h1, h2, h3]
    have hα:0 ≤ X/2/P := div_nonneg (div_nonneg hXpos.le (by norm_num)) hP.le
    have hXs:X ≤ ε*(X/2/P*boxScale W L R ^ sieveDegree m) := by
      have hh := mulLeft_le hεpow hα
      have he:X/2/P*(2*P) = X := by field_simp [hP.ne']
      rw [he] at hh
      exact hh.trans_eq (by ring)
    have hobs_m:|momentAt W 1 X c h m -
        (X/2/P)*modelMoment W R (boxArrayWt R c) m| ≤ X := by
      cases m with
      | none => exact hobs_none h hcop hsep
      | some j => exact hobs_some h hcop hsep hh_le_X j
    exact combine_model_and_observed hα hUpos hXs hobs_m (hmod m)
  let S := sieveInterval W 1 X
  let u := sieveWtAt W R c h
  have hS1:∑ n ∈ S, u n^2 ≤ 2*I*s := by
    have hnone:momentAt W 1 X c h none = ∑ n ∈ S, u n^2 := by
      simp only [momentAt, observable, Option.elim_none, mul_one, S, u, R]
    rw [← hnone]
    have hh := (hmom_between none).2
    rw [boxMomentPoly_one_none] at hh
    exact hh.trans (mulRight_le (by linarith only [hεI]) hs_pos.le)
  have hS2_log:(J/2)*(s*(realLog X/(8*(L:ℝ)))) ≤
      ∑ n ∈ S, u n^2 * ∑ i:Fin k, primeLog (n+h i) := by
    let v := s*(realLog X/(8*(L:ℝ)))
    have hv:0 ≤ v := mul_nonneg hs_pos.le (by positivity)
    have hpt (m:Fin k):(Jm m-2*ε)*v ≤ momentAt W 1 X c h (some m) := by
      have hh := (hmom_between (some m)).1
      rw [boxMomentPoly_one_some c m ⟨0, hL1⟩, sieveMomentScale_ratio hW hL1 hXpos] at hh
      exact hh
    have hsum_m:(J/2)*v ≤ ∑ m:Fin k, momentAt W 1 X c h (some m) := by
      have hh := sum_le_sum (fun m (_:m ∈ (univF:Finset (Fin k))) => hpt m)
      rw [← sum_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
      exact (mulRight_le (show J/2 ≤ J-(k:ℝ)*(2*ε) by linarith only [hI_J, hεJ]) hv).trans hh
    have hrew:(∑ m:Fin k, momentAt W 1 X c h (some m)) =
        ∑ n ∈ S, u n^2 * ∑ i:Fin k, primeLog (n+h i) := by
      simp only [momentAt, observable, Option.elim_some, S, u, R]
      rw [sum_comm]
      exact sum_congr rfl (fun n _ => (mul_sum ..).symm)
    rw [← hrew]
    exact hsum_m
  have hS2_cnt:12*I*s <
      ∑ n ∈ S, u n^2 * (((univF:Finset (Fin k)).filter (fun i => (n+h i).Prime)).card : ℝ) := by
    have hupper:∑ n ∈ S, u n^2 * ∑ i:Fin k, primeLog (n+h i) ≤
        (2*realLog X) *
        ∑ n ∈ S, u n^2 * (((univF:Finset (Fin k)).filter (fun i => (n+h i).Prime)).card : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum (fun n hn => ?_)
      have hlog_n:∀ i:Fin k, (n+h i).Prime → realLog ((n+h i:ℕ):ℝ) ≤ 2*realLog X := by
        intro i hp
        have hnX:(n:ℝ) ≤ X := (cast_le.mpr (memIocF.mp (mem_filter.mp hn).1).2).trans
          (floor_le hXpos.le)
        have hsum:((n+h i:ℕ):ℝ) ≤ X^(2:ℕ) := by
          rw [Nat.cast_add]; nlinarith only [hnX, hh_le_X i, hX16]
        have hl := log_le_log (cast_posN.mpr hp.pos) hsum
        rwa [log_powR] at hl
      have hpl := primeLog_sum_le_card (fun i => n+h i) hlog_n
      calc
        u n^2 * ∑ i:Fin k, primeLog (n+h i)
            ≤ u n^2 * ((((univF:Finset (Fin k)).filter (fun i => (n+h i).Prime)).card : ℝ) *
                (2*realLog X)) := mulLeft_le hpl (sq_nonneg _)
        _ = _ := by ring
    have hdiv_lt:12*I*s*(2*realLog X) < (J/2)*(s*(realLog X/(8*(L:ℝ)))) := by
      have hJ32:12*I < J/(32*(L:ℝ)) := by
        have h1:12*I = (384*I)/32 := by ring
        have h2:J/(32*(L:ℝ)) = (J/(L:ℝ))/32 := by ring
        linarith only [hIJ, h1, h2]
      have hfac:0 < s*(2*realLog X) := mul_pos hs_pos (by positivity)
      have heq:(J/(32*(L:ℝ)))*(s*(2*realLog X)) = (J/2)*(s*(realLog X/(8*(L:ℝ)))) := by ring
      calc
        12*I*s*(2*realLog X) = (12*I)*(s*(2*realLog X)) := by ring
        _ < (J/(32*(L:ℝ)))*(s*(2*realLog X)) := mul_lt_mul_of_pos_right hJ32 hfac
        _ = (J/2)*(s*(realLog X/(8*(L:ℝ)))) := heq
    have hlt:12*I*s*(2*realLog X) < (2*realLog X) *
        ∑ n ∈ S, u n^2 * (((univF:Finset (Fin k)).filter (fun i => (n+h i).Prime)).card : ℝ) :=
      lt_of_lt_of_le hdiv_lt (hS2_log.trans hupper)
    nlinarith only [hlt, hlogX_pos]
  let Tout := (Finset.Ioo (h ⟨0, by omega⟩) (h k_last)).filter (fun t => ∀ i:Fin k, t ≠ h i)
  let Tcop := (rangeF (W*A)).filter (fun t => (1+t).Coprime W ∧ ∀ i:Fin k, t ≠ h i)
  have hS3_cnt:∑ n ∈ S, u n^2 * ((Tout.filter (fun t => (n+t).Prime)).card : ℝ) ≤ I*s := by
    have hstep_n:∀ n ∈ S,
        ((Tout.filter (fun t => (n+t).Prime)).card : ℝ) ≤
        (2/realLog X) * ∑ t ∈ Tcop, primeLog (n+t) := by
      intro n hn
      have hn_gt:X/2 < (n:ℝ) := (Nat.floor_lt (by positivity)).mp (memIocF.mp (mem_filter.mp hn).1).1
      have hn_mod:n ≡ 1 [MOD W] := (mem_filter.mp hn).2
      have hsub:Tout.filter (fun t => (n+t).Prime) ⊆ Tcop := by
        intro t ht
        obtain ⟨htout, htp⟩ := mem_filter.mp ht
        obtain ⟨htioo, htne⟩ := mem_filter.mp htout
        have htWA:t < W*A := by
          rw [hWA_eq]; exact (Finset.mem_Ioo.mp htioo).2
        have hcop_t:(1+t).Coprime W := by
          by_contra hnc
          obtain ⟨p, hpp, hpd1, hpdW⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
          have hnp:n ≡ 1 [MOD p] := hn_mod.of_dvd hpdW
          have hntp:n+t ≡ 1+t [MOD p] := hnp.add_right t
          have hpdnt:p ∣ n+t := modEq_zero_iff_dvd.mp (hntp.trans (modEq_zero_iff_dvd.mpr hpd1))
          have hpW:p ≤ W := le_of_dvdN hW hpdW
          have hplt:p < n+t := by
            have : (p:ℝ) < (n:ℝ) := by
              have hpW' : (p:ℝ) ≤ (W:ℝ) := by exact_mod_cast hpW
              linarith only [hpW', hXW, hn_gt]
            have : p < n := by exact_mod_cast this
            omega
          rcases (Nat.dvd_prime htp).mp hpdnt with h1 | he
          · exact hpp.ne_one h1
          · omega
        exact mem_filter.mpr ⟨mem_rangeF.mpr htWA, hcop_t, htne⟩
      calc
        ((Tout.filter (fun t => (n+t).Prime)).card : ℝ)
            = ∑ _t ∈ Tout.filter (fun t => (n+t).Prime), (1:ℝ) := by simp
        _ ≤ ∑ t ∈ Tout.filter (fun t => (n+t).Prime), (2/realLog X)*primeLog (n+t) := by
          refine sum_le_sum (fun t ht => ?_)
          have htp := (mem_filter.mp ht).2
          rw [primeLog, if_pos htp]
          have hnt_ge:X/2 ≤ ((n+t:ℕ):ℝ) := by
            push_cast; linarith [cast_nonneg (α := ℝ) t]
          have hlog_ge:realLog X / 2 ≤ realLog ((n+t:ℕ):ℝ) :=
            hlog_half.trans (log_le_log (by positivity) hnt_ge)
          have hmul := mulLeft_le hlog_ge (show 0 ≤ 2/realLog X by positivity)
          have heq:(2/realLog X)*(realLog X / 2) = 1 := by field_simp [hlogX_pos.ne']
          linarith only [hmul, heq]
        _ ≤ ∑ t ∈ Tcop, (2/realLog X)*primeLog (n+t) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => mul_nonneg (by positivity) (by
            unfold primeLog; split_ifs with hp
            · exact log_natCast_nonneg _
            · exact le_rfl))
        _ = (2/realLog X)*∑ t ∈ Tcop, primeLog (n+t) := (mul_sum ..).symm
    have hswap:∑ n ∈ S, u n^2 * ((Tout.filter (fun t => (n+t).Prime)).card : ℝ) ≤
        (2/realLog X) * ∑ t ∈ Tcop, shiftMomentAt W 1 X c h t := by
      calc
        _ ≤ ∑ n ∈ S, u n^2 * ((2/realLog X)*∑ t ∈ Tcop, primeLog (n+t)) :=
          sum_le_sum (fun n hn => mulLeft_le (hstep_n n hn) (sq_nonneg _))
        _ = (2/realLog X) * ∑ n ∈ S, ∑ t ∈ Tcop, u n^2 * primeLog (n+t) := by
          rw [mul_sum]
          refine sum_congr rfl (fun n _ => ?_)
          rw [← mul_assoc, mul_comm (u n^2), mul_assoc, mul_sum]
        _ = (2/realLog X) * ∑ t ∈ Tcop, shiftMomentAt W 1 X c h t := by
          rw [sum_comm]; rfl
    have hshift_le:∀ t ∈ Tcop,
        shiftMomentAt W 1 X c h t ≤
        ((W:ℝ)/(W.totient:ℝ))*s*C_mod *
          (∏ p ∈ ((univF:Finset (Fin k)).biUnion (fun i => (Nat.dist t (h i)).primeFactors)).filter
            (fun p => ¬ p ∣ W), (1+localWt p)) + X := by
      intro t ht
      obtain ⟨htr, hcop_t, htne⟩ := mem_filter.mp ht
      have ht_le_X:(t:ℝ) ≤ X :=
        (cast_le.mpr (mem_rangeF.mp htr).le).trans hWA_le_X
      have hobs := hobs_shift h hsep t ht_le_X hcop_t
      have hR1:1 ≤ R := one_le_two.trans hgeom.1
      have hC_nn:0 ≤ coeffBound c := (coeffBound_pos c).le
      have hmod_t := modelMomentPrime_abs_le hD2 hW_D R (boxArrayWt R c) hC_nn
        (fun r => abs_tupleBoxWt_le hR1 c hC_nn (abs_coeff_le_bound c) _)
        (fun p => shiftMask h t p)
      have hexp3:Real.exp (8*(K_card:ℝ)/(D:ℝ)) ≤ 3 := by
        have hle1:8*(K_card:ℝ)/(D:ℝ) ≤ 1 := by
          rw [div_le_one (cast_posN.mpr (by omega))]
          have : 8*K_card ≤ D := (le_max_left _ _).trans (le_max_right _ _)
          exact_mod_cast this
        calc
          Real.exp (8*(K_card:ℝ)/(D:ℝ)) ≤ Real.exp 1 := exp_le_exp.mpr hle1
          _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hprod_sub:∏ p ∈ (univF:Finset ↥(sifted W R)).filter (fun p:↥(sifted W R) => (shiftMask h t (p:ℕ)).isSome),
          (1+localWt (p:ℕ)) ≤
          ∏ p ∈ ((univF:Finset (Fin k)).biUnion (fun i => (Nat.dist t (h i)).primeFactors)).filter
            (fun p => ¬ p ∣ W), (1+localWt p) := by
        let eT:↥(sifted W R) ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
        let S1:Finset ↥(sifted W R) := (univF:Finset ↥(sifted W R)).filter (fun p:↥(sifted W R) => (shiftMask h t (p:ℕ)).isSome)
        have heq1:(∏ p ∈ S1, (1+localWt (p:ℕ))) = ∏ p ∈ S1.map eT, (1+localWt p) := by
          rw [prod_map]; rfl
        rw [heq1]
        have hsub:S1.map eT ⊆
            ((univF:Finset (Fin k)).biUnion (fun i => (Nat.dist t (h i)).primeFactors)).filter
              (fun p => ¬ p ∣ W) := by
          intro p hp
          obtain ⟨⟨p, hpT⟩, hp1, rfl⟩ := mem_map.mp hp
          have hsome:(shiftMask h t p).isSome := (mem_filter.mp hp1).2
          obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
          have hmod_th := shiftMask_eq_some hi
          have hdvd:p ∣ Nat.dist t (h i) := by
            rcases le_total t (h i) with hle | hle
            · rw [Nat.dist_eq_sub_of_le hle]
              exact (Nat.modEq_iff_dvd' hle).mp hmod_th
            · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle]
              exact (Nat.modEq_iff_dvd' hle).mp hmod_th.symm
          have hne0:Nat.dist t (h i) ≠ 0 := (Nat.dist_pos_of_ne (htne i)).ne'
          refine mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, mem_univF i,
            Nat.mem_primeFactors.mpr ⟨sifted_prime hpT, hdvd, hne0⟩⟩, sifted_not_dvd hpT⟩
        let Pbig := ((univF:Finset (Fin k)).biUnion (fun i => (Nat.dist t (h i)).primeFactors)).filter
            (fun p => ¬ p ∣ W)
        have h1_big:∀ p ∈ Pbig, 1 ≤ 1+localWt p := fun p hp => by
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (mem_filter.mp hp).1
          linarith [localWt_nonneg (Nat.prime_of_mem_primeFactors hi)]
        change ∏ p ∈ S1.map eT, (1+localWt p) ≤ ∏ p ∈ Pbig, (1+localWt p)
        rw [← Finset.prod_sdiff hsub]
        exact le_mul_of_one_le_left
          (prod_nonneg (fun p hp => zero_le_one.trans (h1_big p (hsub hp))))
          (Finset.one_le_prod (fun p hp => h1_big p (Finset.mem_sdiff.mp hp).1))
      have heul_pow:eulerProd W R ^ k ≤ (9*(L:ℝ))^k * boxScale W L R ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (zero_le_one.trans (sieveEulerProduct_ge_one W R)) heuler k
      have hmod_bound:modelMomentPrime W R (boxArrayWt R c) (fun p => shiftMask h t p) ≤
          C_mod *
          (∏ p ∈ ((univF:Finset (Fin k)).biUnion (fun i => (Nat.dist t (h i)).primeFactors)).filter
            (fun p => ¬ p ∣ W), (1+localWt p)) *
          boxScale W L R ^ k := by
        have h1 := (le_abs_self _).trans hmod_t
        have hprod_nn:0 ≤ ∏ p ∈ (univF:Finset ↥(sifted W R)).filter (fun p:↥(sifted W R) => (shiftMask h t (p:ℕ)).isSome),
            (1+localWt (p:ℕ)) := prod_nonneg (fun p _ => by linarith [localWt_nonneg (sifted_prime p.2)])
        have hprod_big_nn:0 ≤ ∏ p ∈ ((univF:Finset (Fin k)).biUnion
            (fun i => (Nat.dist t (h i)).primeFactors)).filter (fun p => ¬ p ∣ W), (1+localWt p) :=
          prod_nonneg (fun p hp => by
            obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (mem_filter.mp hp).1
            linarith [localWt_nonneg (Nat.prime_of_mem_primeFactors hi)])
        have heul_nn:0 ≤ eulerProd W R ^ k :=
          pow_nonneg (zero_le_one.trans (sieveEulerProduct_ge_one W R)) k
        have h2:
            (coeffBound c)^2 * Real.exp (8*(K_card:ℝ)/(D:ℝ)) *
              (∏ p ∈ (univF:Finset ↥(sifted W R)).filter (fun p:↥(sifted W R) => (shiftMask h t (p:ℕ)).isSome),
                (1+localWt (p:ℕ))) * eulerProd W R ^ k ≤
            (coeffBound c)^2 * 3 *
              (∏ p ∈ ((univF:Finset (Fin k)).biUnion (fun i => (Nat.dist t (h i)).primeFactors)).filter
                (fun p => ¬ p ∣ W), (1+localWt p)) * ((9*(L:ℝ))^k * boxScale W L R ^ k) := by
          apply mul_le_mul _ heul_pow heul_nn (mul_nonneg (by positivity) hprod_big_nn)
          apply mul_le_mul _ hprod_sub hprod_nn (by positivity)
          exact mulLeft_le hexp3 (sq_nonneg _)
        have h1':modelMomentPrime W R (boxArrayWt R c) (fun p => shiftMask h t p) ≤
            (coeffBound c)^2 * Real.exp (8*(K_card:ℝ)/(D:ℝ)) *
              (∏ p ∈ (univF:Finset ↥(sifted W R)).filter (fun p:↥(sifted W R) => (shiftMask h t (p:ℕ)).isSome),
                (1+localWt (p:ℕ))) * eulerProd W R ^ k := by
          simpa only [Fintype.card_fin, K_card] using h1
        exact (h1'.trans h2).trans_eq (by dsimp only [C_mod]; ring)
      have hscale_eq:(X/2/(W.totient:ℝ)) * boxScale W L R ^ k = ((W:ℝ)/(W.totient:ℝ))*s := by
        unfold s sieveMomentScale sieveDegree
        simp only [Option.elim_none, Nat.add_zero, Fintype.card_fin]
        field_simp [(cast_posN.mpr hW).ne', (cast_posN.mpr (totient_pos.mpr hW)).ne']
        ring
      have hobs_hi := (abs_le.mp hobs).2
      have hmain_t:(X/2/(W.totient:ℝ)) *
          modelMomentPrime W R (boxArrayWt R c) (fun p => shiftMask h t p) ≤
          ((W:ℝ)/(W.totient:ℝ))*s*C_mod *
          (∏ p ∈ ((univF:Finset (Fin k)).biUnion (fun i => (Nat.dist t (h i)).primeFactors)).filter
            (fun p => ¬ p ∣ W), (1+localWt p)) := by
        have hm := mulLeft_le hmod_bound (show 0 ≤ X/2/(W.totient:ℝ) by positivity)
        calc
          _ ≤ (X/2/(W.totient:ℝ)) * (C_mod *
              (∏ p ∈ ((univF:Finset (Fin k)).biUnion (fun i => (Nat.dist t (h i)).primeFactors)).filter
                (fun p => ¬ p ∣ W), (1+localWt p)) * boxScale W L R ^ k) := hm
          _ = ((X/2/(W.totient:ℝ)) * boxScale W L R ^ k) * C_mod *
              (∏ p ∈ ((univF:Finset (Fin k)).biUnion (fun i => (Nat.dist t (h i)).primeFactors)).filter
                (fun p => ¬ p ∣ W), (1+localWt p)) := by ring
          _ = _ := by rw [hscale_eq]
      linarith only [hobs_hi, hmain_t]
    have hW_le_A:W ≤ A := by exact_mod_cast (le_max_left _ _).trans heA
    have hA_big:((1+6*(k:ℝ))^(max 256 ((6*k)^2)))^4 ≤ (A:ℝ) := (le_max_right _ _).trans heA
    have hcoll := sum_collision_prod_le hk1 hW hW_small hW_le_A hA_big h (fun i =>
      ⟨2^e * a i, Nat.mul_le_mul_left (2^e)
        (ha_mono.monotone (show i ≤ k_last by change i.val ≤ k-1; omega)), rfl⟩)
    have hTcop_card:(Tcop.card:ℝ) ≤ ((W*A:ℕ):ℝ) := by
      have : Tcop.card ≤ W*A := (card_le_cardF (filter_subset _ _)).trans (by rw [card_range])
      exact_mod_cast this
    have hsum_shift:∑ t ∈ Tcop, shiftMomentAt W 1 X c h t ≤
        s*C_mod*C_coll*((W*A:ℕ):ℝ) + ((W*A:ℕ):ℝ)*X := by
      calc
        _ ≤ ∑ t ∈ Tcop, (((W:ℝ)/(W.totient:ℝ))*s*C_mod *
              (∏ p ∈ ((univF:Finset (Fin k)).biUnion (fun i => (Nat.dist t (h i)).primeFactors)).filter
                (fun p => ¬ p ∣ W), (1+localWt p)) + X) := sum_le_sum hshift_le
        _ = ((W:ℝ)/(W.totient:ℝ))*s*C_mod *
              (∑ t ∈ Tcop, ∏ p ∈ ((univF:Finset (Fin k)).biUnion
                (fun i => (Nat.dist t (h i)).primeFactors)).filter
                (fun p => ¬ p ∣ W), (1+localWt p)) + (Tcop.card:ℝ)*X := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        _ ≤ ((W:ℝ)/(W.totient:ℝ))*s*C_mod * (C_coll*((W.totient:ℝ)/(W:ℝ))*((W*A:ℕ):ℝ)) +
            ((W*A:ℕ):ℝ)*X := by
          exact add_le_add (mulLeft_le hcoll (by positivity)) (mulRight_le hTcop_card hXpos.le)
        _ = s*C_mod*C_coll*((W*A:ℕ):ℝ) + ((W*A:ℕ):ℝ)*X := by
          field_simp [(cast_posN.mpr hW).ne', (cast_posN.mpr (totient_pos.mpr hW)).ne']
    calc
      _ ≤ (2/realLog X)*(s*C_mod*C_coll*((W*A:ℕ):ℝ) + ((W*A:ℕ):ℝ)*X) :=
        hswap.trans (mulLeft_le hsum_shift (by positivity))
      _ = 2*C_mod*C_coll*(((W*A:ℕ):ℝ)/realLog X)*s + (((W*A:ℕ):ℝ)/realLog X)*(2*X) := by ring
      _ ≤ 2*C_mod*C_coll*c₀*s + 1*(2*X) := by
        apply add_le_add
        · exact mulRight_le (mulLeft_le hWA_div.le (by positivity)) hs_pos.le
        · exact mulRight_le (hWA_div.le.trans hc₀_le1) (by positivity)
      _ ≤ (I/2)*s + (I/2)*s := add_le_add (mulRight_le hc₀_bud hs_pos.le) (by linarith only [h2X_le])
      _ = I*s := by ring
  have hpos_sum:0 < ∑ n ∈ S, u n^2 *
      ((((univF:Finset (Fin k)).filter (fun i => (n+h i).Prime)).card : ℝ) -
        1 - ((Tout.filter (fun t => (n+t).Prime)).card : ℝ)) := by
    have hrew:∑ n ∈ S, u n^2 *
        ((((univF:Finset (Fin k)).filter (fun i => (n+h i).Prime)).card : ℝ) -
          1 - ((Tout.filter (fun t => (n+t).Prime)).card : ℝ)) =
        (∑ n ∈ S, u n^2 * (((univF:Finset (Fin k)).filter (fun i => (n+h i).Prime)).card : ℝ)) -
        (∑ n ∈ S, u n^2) -
        (∑ n ∈ S, u n^2 * ((Tout.filter (fun t => (n+t).Prime)).card : ℝ)) := by
      simp only [mul_sub, mul_one, sum_sub_distrib]
    rw [hrew]
    nlinarith only [hS1, hS2_cnt, hS3_cnt, hI', hs_pos]
  have hex_n:∃ n ∈ S,
      (Tout.filter (fun t => (n+t).Prime)).card + 1 <
      ((univF:Finset (Fin k)).filter (fun i => (n+h i).Prime)).card := by
    by_contra! hall
    have hle0:∑ n ∈ S, u n^2 *
        ((((univF:Finset (Fin k)).filter (fun i => (n+h i).Prime)).card : ℝ) -
          1 - ((Tout.filter (fun t => (n+t).Prime)).card : ℝ)) ≤ 0 := by
      refine Finset.sum_nonpos (fun n hn => ?_)
      have hle_n:(((univF:Finset (Fin k)).filter (fun i => (n+h i).Prime)).card : ℝ) ≤
          ((Tout.filter (fun t => (n+t).Prime)).card : ℝ) + 1 := by exact_mod_cast hall n hn
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith only [hle_n])
    linarith only [hpos_sum, hle0]
  obtain ⟨n, hnS, hcount⟩ := hex_n
  have hcount_ioo:((Finset.Ioo (h ⟨0, by omega⟩) (h ⟨k-1, by omega⟩)).filter
      (fun t => (∀ i:Fin k, t ≠ h i) ∧ (n+t).Prime)).card + 1 <
      ((univF:Finset (Fin k)).filter (fun i => (n+h i).Prime)).card := by
    simpa only [Tout, Finset.filter_filter] using hcount
  obtain ⟨i, j, hij, r, hr, hr1⟩ := exists_consecutive_primes_of_pigeonhole hk2 hh_mono hcount_ioo
  have hn_gt:X/2 < (n:ℝ) := (Nat.floor_lt (by positivity)).mp (memIocF.mp (mem_filter.mp hnS).1).1
  have hn_le:(n:ℝ) ≤ X := (cast_le.mpr (memIocF.mp (mem_filter.mp hnS).1).2).trans (floor_le hXpos.le)
  have hn_ge_Xmin:X_min ≤ n := by
    have : (X_min:ℝ) < (n:ℝ) := by linarith only [hXmin, hn_gt]
    exact_mod_cast this.le
  have happrox:∀ t:Fin k, |(h t:ℝ)/Real.log (n:ℝ)-(a t:ℝ)/(Q:ℝ)| < ε_acc := by
    intro t
    have hlogn_ge:realLog (X/2) ≤ realLog (n:ℝ) := log_le_log (by positivity) hn_gt.le
    have hlogn_le:realLog (n:ℝ) ≤ realLog X := log_le_log (by linarith only [hXpos, hn_gt]) hn_le
    have hlogn_pos:0 < realLog (n:ℝ) := lt_of_lt_of_le (by positivity) (hlog_half_eps.trans hlogn_ge)
    have hnonneg:0 ≤ (h t:ℝ)/realLog (n:ℝ) - (h t:ℝ)/realLog X := by
      have hge:(h t:ℝ)/realLog X ≤ (h t:ℝ)/realLog (n:ℝ) :=
        divLeft_le (cast_nonneg _) hlogn_pos hlogn_le
      linarith only [hge]
    rw [← hh_ratio t, abs_of_nonneg hnonneg]
    have heq:(h t:ℝ)/realLog (n:ℝ) - (h t:ℝ)/realLog X =
        ((h t:ℝ)/realLog X) * ((realLog X - realLog (n:ℝ))/realLog (n:ℝ)) := by
      field_simp [hlogn_pos.ne', hlogX_pos.ne']
    rw [heq]
    have hrat_le:(h t:ℝ)/realLog X ≤ 1 := by
      rw [hh_ratio t]
      have hlt_c := (div_lt_iff₀ (cast_posN.mpr hQ)).mpr (ha_lt t)
      linarith only [hlt_c, hc₀_le1]
    have hdiff_le:realLog X - realLog (n:ℝ) ≤ 1 := by
      have h1:realLog X - realLog (X/2) = realLog 2 := by
        rw [Real.log_div hXpos.ne' (by norm_num)]; ring
      linarith only [h1, hlogn_ge, Real.log_two_lt_d9]
    have hlog_half_pos:0 < realLog (X/2) := lt_of_lt_of_le (by positivity) hlog_half_eps
    have hfrac:(realLog X - realLog (n:ℝ))/realLog (n:ℝ) ≤ 1/realLog (X/2) := by
      calc
        _ ≤ 1/realLog (n:ℝ) := divRight_le hdiff_le hlogn_pos.le
        _ ≤ 1/realLog (X/2) := one_div_le_one_div_of_le hlog_half_pos hlogn_ge
    have hinv_lt:1/realLog (X/2) < ε_acc := by
      rw [div_lt_iff₀ hlog_half_pos]
      have h2 := (div_le_iff₀ hε_acc).mp hlog_half_eps
      linarith only [h2]
    calc
      ((h t:ℝ)/realLog X) * ((realLog X - realLog (n:ℝ))/realLog (n:ℝ))
          ≤ 1 * (1/realLog (X/2)) :=
        mul_le_mul hrat_le hfrac (div_nonneg (by linarith only [hlogn_le]) hlogn_pos.le) zero_le_one
      _ < ε_acc := by linarith only [hinv_lt]
  exact ⟨n, h, hn_ge_Xmin, hh_mono, happrox, i, j, hij, r, hr, hr1⟩

end MaynardH2

end

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_pintz_R1_H1_R3.H2 :=
  MaynardH2.pintz_rational_core
