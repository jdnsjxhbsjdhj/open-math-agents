import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
import Mathlib

/-! A common all-modulus dyadic prime count from centered small-modulus von Mangoldt. No global BV invoked; q is split independently at each finite endpoint. -/
noncomputable section
open Finset Filter Real
open ArithmeticFunction (vonMangoldt)
open scoped Classical BigOperators Topology
namespace CenteredUnweighting174
abbrev Weighted : Prop := ∃ t>(0:ℝ),∀ A>(0:ℝ),∃ C>(0:ℝ),∀ (q:ℕ) [NeZero q] (r:(ZMod q)ˣ) {y:ℕ},2≤y→(q:ℝ)≤(log y)^A→let L(n:ℕ):ℂ:=vonMangoldt n; ‖(q.totient:ℂ)*(∑ n∈Icc 1 y,if (r:ZMod q)=(n:ZMod q) then L n else 0)-(∑ n∈Icc 1 y,L n*(if n.Coprime q then 1 else 0))‖≤(q.totient:ℝ)*(C*((y:ℝ)*exp (-(t*sqrt (log y)))))
abbrev Interval : Prop := ∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A

private theorem totient_square_bounds (n : ℕ) :
    (n % 2 = 1 → n ≤ n.totient ^ 2) ∧ n ≤ 2 * n.totient ^ 2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp]
      have hp1 : 1 ≤ p ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
      have hpk : p ^ k ≤ (p ^ k) ^ 2 := by nlinarith
      by_cases hp2 : p = 2
      · subst p
        constructor
        · intro hodd
          simp [pow_succ, Nat.mul_mod] at hodd
        · simp only [Nat.reduceSub, mul_one, pow_succ]
          nlinarith
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hsub : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
        have hbase : p ≤ (p - 1) ^ 2 := by nlinarith
        have hprod := Nat.mul_le_mul hpk hbase
        have hbound : p ^ (k + 1) ≤ (p ^ k * (p - 1)) ^ 2 := by
          rw [pow_succ]
          nlinarith [hprod]
        exact ⟨fun _ => hbound, by omega⟩
  | coprime m n hm hn hmn ihm ihn =>
    rw [Nat.totient_mul hmn]
    have hoddm (ho : (m * n) % 2 = 1) : m % 2 = 1 := by
      have hlt := Nat.mod_lt m (by omega : 0 < 2)
      by_contra h
      have hz : m % 2 = 0 := by omega
      simp [Nat.mul_mod, hz] at ho
    have hoddn (ho : (m * n) % 2 = 1) : n % 2 = 1 := by
      have hlt := Nat.mod_lt n (by omega : 0 < 2)
      by_contra h
      have hz : n % 2 = 0 := by omega
      simp [Nat.mul_mod, hz] at ho
    constructor
    · intro ho
      have hprod := Nat.mul_le_mul (ihm.1 (hoddm ho)) (ihn.1 (hoddn ho))
      simpa [mul_pow] using hprod
    · by_cases hm0 : m % 2 = 0
      · have hn1 : n % 2 = 1 := by
          have hlt := Nat.mod_lt n (by omega : 0 < 2)
          by_contra h
          have hn0 : n % 2 = 0 := by omega
          exact Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < 2)
            (Nat.dvd_of_mod_eq_zero hm0) (Nat.dvd_of_mod_eq_zero hn0) hmn
        have hprod := Nat.mul_le_mul ihm.2 (ihn.1 hn1)
        nlinarith [hprod]
      · have hm1 : m % 2 = 1 := by
          have := Nat.mod_lt m (by omega : 0 < 2)
          omega
        have hprod := Nat.mul_le_mul (ihm.1 hm1) ihn.2
        nlinarith [hprod]

/-- The only exceptional local factor is the prime 2. -/
theorem le_two_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 :=
  (totient_square_bounds n).2

/-- A deliberately coarse bound sufficient for the large-modulus SW tail. -/
theorem reciprocal_totient_le_two_div_sqrt {q : ℕ} (hq : 0 < q) :
    (1 : ℝ) / q.totient ≤ 2 / Real.sqrt q := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hqR
  have hbound : (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by
    exact_mod_cast le_two_totient_sq q
  have hsquare := Real.sq_sqrt hqR.le
  have hroot : Real.sqrt q ≤ 2 * (q.totient : ℝ) := by nlinarith
  exact (div_le_div_iff₀ hφ hs).2 (by simpa using hroot)
noncomputable def classDefect (q r p : ℕ) : ℝ :=
  (if p % q = r % q then 1 else 0) -
    (if p.Coprime q then 1 else 0) / (q.totient : ℝ)

theorem abs_classDefect_le_one {q : ℕ} (hq : 0 < q) (r p : ℕ) :
    |classDefect q r p| ≤ 1 := by
  have hnat : 1 ≤ q.totient := Nat.totient_pos.mpr hq
  have hφ : (1:ℝ) ≤ (q.totient:ℝ) := by exact_mod_cast hnat
  have hpos : (0:ℝ) < (q.totient:ℝ) := by linarith
  have hlo : 0 ≤ (1:ℝ) / (q.totient:ℝ) := by positivity
  have hhi : (1:ℝ) / (q.totient:ℝ) ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  unfold classDefect
  split_ifs <;> rw [abs_le] <;> constructor <;> (try simp only [zero_div]) <;> linarith
theorem log_rpow_le_rpow_eventually (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ A ≤ x ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop A hδ).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with x hb hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) A),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) δ), one_mul] using hb
theorem complex_box_abel {R Q : ℕ} (hRQ : R ≤ Q) (F W : ℕ → ℂ) :
    (∑ n ∈ Ioc R Q, F n*W n) =
      (∑ n ∈ Ioc R Q, F n)*W Q +
        ∑ k ∈ Ico R Q, (∑ n ∈ Ioc R k, F n)*(W k-W (k+1)) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    rw [sum_Ioc_succ_top hRQ, sum_Ico_succ_top hRQ, sum_Ioc_succ_top hRQ, ih]
    ring

/-- Any uniform estimate for prefixes transfers with the finite
variation of the actual weight, including the upper boundary. -/
theorem complex_box_abel_norm_le {R Q : ℕ} (hRQ : R ≤ Q) (F W : ℕ → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ k ∈ Icc R Q, ‖∑ n ∈ Ioc R k, F n‖ ≤ B) :
    ‖∑ n ∈ Ioc R Q, F n*W n‖ ≤
      B*(‖W Q‖ + ∑ k ∈ Ico R Q, ‖W k-W (k+1)‖) := by
  rw [complex_box_abel hRQ]
  calc
    _ ≤ ‖(∑ n ∈ Ioc R Q, F n)*W Q‖ +
        ‖∑ k ∈ Ico R Q, (∑ n ∈ Ioc R k, F n)*(W k-W (k+1))‖ := norm_add_le _ _
    _ ≤ B*‖W Q‖ + ∑ k ∈ Ico R Q, B*‖W k-W (k+1)‖ := by
      simp only [norm_mul]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (h Q (mem_Icc.mpr ⟨hRQ, le_rfl⟩)) (norm_nonneg _)
      · refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        rw [norm_mul]
        obtain ⟨hkR,hkQ⟩ := mem_Ico.mp hk
        exact mul_le_mul_of_nonneg_right (h k (mem_Icc.mpr ⟨hkR,hkQ.le⟩)) (norm_nonneg _)
    _ = _ := by rw [mul_add, mul_sum]
private theorem hardHBPrime_inverseLogAbel {R N : ℕ} (hR : 2 ≤ R) (hRN : R ≤ N)
    (F : ℕ → ℂ) {D : ℝ} (hD : 0 ≤ D)
    (hPrefix : ∀ u ∈ Icc R N, ‖∑ n ∈ Ioc R u, F n‖ ≤ D) :
    ‖∑ n ∈ Ioc R N, F n * ((Real.log (n : ℝ))⁻¹ : ℂ)‖ ≤
      D/(Real.log (R : ℝ)) := by
  have hPos (u : ℕ) (hu : R ≤ u) : 0 < Real.log (u : ℝ) := by
    exact Real.log_pos (by exact_mod_cast (show 1 < u by omega))
  have hVar :
      (∑ u ∈ Ico R N,
        ‖((Real.log (u : ℝ))⁻¹ : ℂ)-((Real.log ((u+1 : ℕ) : ℝ))⁻¹ : ℂ)‖) =
      (Real.log (R : ℝ))⁻¹-(Real.log (N : ℝ))⁻¹ := by
    calc
      _ = ∑ u ∈ Ico R N,
          ((Real.log (u : ℝ))⁻¹-(Real.log ((u+1 : ℕ) : ℝ))⁻¹) := by
        apply sum_congr rfl
        intro u hu
        have huR := (mem_Ico.mp hu).1
        have hu₁ : (1 : ℝ) < (u : ℝ) := by exact_mod_cast (show 1 < u by omega)
        have hmono : Real.log (u : ℝ) ≤ Real.log ((u+1 : ℕ) : ℝ) :=
          Real.log_le_log (zero_lt_one.trans hu₁)
            (by exact_mod_cast Nat.le_succ u)
        have hinv : (Real.log ((u+1 : ℕ) : ℝ))⁻¹ ≤ (Real.log (u : ℝ))⁻¹ := by
          simpa only [one_div] using one_div_le_one_div_of_le (hPos u huR) hmono
        rw [← Complex.ofReal_inv (Real.log (u : ℝ)),
          ← Complex.ofReal_inv (Real.log ((u+1 : ℕ) : ℝ)),
          ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hinv)]
      _ = _ := by
        induction N, hRN using Nat.le_induction with
        | base => simp
        | succ N hRN ih =>
          have hSub : Icc R N ⊆ Icc R (N+1) := fun _ hu =>
            mem_Icc.mpr ⟨(mem_Icc.mp hu).1,(mem_Icc.mp hu).2.trans (Nat.le_succ N)⟩
          rw [sum_Ico_succ_top hRN,ih (fun u hu => hPrefix u (hSub hu))]
          ring
  have hAbel := complex_box_abel_norm_le hRN F
    (fun n => ((Real.log (n : ℝ))⁻¹ : ℂ)) D hD hPrefix
  rw [hVar,← Complex.ofReal_inv (Real.log (N : ℝ)),
    Complex.norm_of_nonneg (inv_nonneg.mpr (hPos N hRN).le)] at hAbel
  refine hAbel.trans_eq ?_
  rw [div_eq_mul_inv]
  ring

def th (n : ℕ) : ℝ := if n.Prime then log (n:ℝ) else 0
def theta (N q r : ℕ) : ℝ := ∑ n ∈ Icc 1 N, th n * classDefect q r n
def psi (N q r : ℕ) : ℝ := ∑ n ∈ Icc 1 N, vonMangoldt n * classDefect q r n

private theorem to_real_small (q r N : ℕ) [NeZero q] (hr : r.Coprime q) {b : ℝ}
    (hw : ‖(q.totient:ℂ)*(∑ n∈Icc 1 N,if ((ZMod.unitOfCoprime r hr : (ZMod q)ˣ):ZMod q)=(n:ZMod q) then (vonMangoldt n : ℂ) else 0) -
      (∑ n∈Icc 1 N,(vonMangoldt n:ℂ)*(if n.Coprime q then 1 else 0))‖ ≤ (q.totient:ℝ)*b) :
    |psi N q r| ≤ b := by
  classical
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hp : (q.totient:ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have he (n:ℕ) : (((ZMod.unitOfCoprime r hr : (ZMod q)ˣ):ZMod q)=(n:ZMod q)) ↔ n%q=r%q := by
    rw [ZMod.coe_unitOfCoprime,ZMod.natCast_eq_natCast_iff]
    change r%q=n%q ↔ n%q=r%q
    exact eq_comm
  have hid : (q.totient:ℂ)*(∑ n∈Icc 1 N,if ((ZMod.unitOfCoprime r hr : (ZMod q)ˣ):ZMod q)=(n:ZMod q) then (vonMangoldt n : ℂ) else 0) -
      (∑ n∈Icc 1 N,(vonMangoldt n:ℂ)*(if n.Coprime q then 1 else 0)) =
      (((q.totient:ℝ)*psi N q r:ℝ):ℂ) := by
    unfold psi
    push_cast
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro n hn
    simp only [he n, classDefect, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast]
    by_cases h1 : n % q = r % q <;> by_cases h2 : n.Coprime q <;>
      simp only [h1, h2, if_true, if_false, Complex.ofReal_one, Complex.ofReal_zero,
        Nat.cast_one, Nat.cast_zero] <;>
      (try rw [if_pos h2, if_pos h2]) <;> field_simp [hp] <;> norm_num <;> ring
  rw [hid,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hφ] at hw
  exact le_of_mul_le_mul_left hw hφ

private theorem prime_power (N q r : ℕ) (hN:1≤N) (hq:0<q) :
    |psi N q r - theta N q r| ≤ 2*sqrt (N:ℝ)*log (N:ℝ) := by
  classical
  have hn (n : ℕ) : 0 ≤ vonMangoldt n-th n := by
    by_cases hp : n.Prime
    · simp [th,hp,ArithmeticFunction.vonMangoldt_apply_prime]
    · simpa only [th,if_neg hp,sub_zero] using ArithmeticFunction.vonMangoldt_nonneg (n := n)
  have eψ : (∑ n∈Icc 1 N,vonMangoldt n) = Chebyshev.psi (N:ℝ) := by
    unfold Chebyshev.psi
    simp only [Nat.floor_natCast]
    apply Finset.sum_congr
    · exact Finset.Icc_succ_left_eq_Ioc 0 N
    · intro n hn'; rfl
  have eθ : (∑ n∈Icc 1 N,th n) = Chebyshev.theta (N:ℝ) := by
    unfold Chebyshev.theta
    simp only [Nat.floor_natCast,Finset.sum_filter]
    apply Finset.sum_congr
    · exact Finset.Icc_succ_left_eq_Ioc 0 N
    · intro n hn'; rfl
  have e : psi N q r-theta N q r=∑ n∈Icc 1 N,(vonMangoldt n-th n)*classDefect q r n := by
    simp only [psi,theta,sub_mul,sum_sub_distrib]
  rw [e,← Real.norm_eq_abs]
  calc
    _ ≤ ∑ n∈Icc 1 N,‖(vonMangoldt n-th n)*classDefect q r n‖ := norm_sum_le _ _
    _ ≤ ∑ n∈Icc 1 N,(vonMangoldt n-th n) := by
      apply sum_le_sum
      intro n _
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn n)]
      exact mul_le_of_le_one_right (hn n) (abs_classDefect_le_one hq r n)
    _ = Chebyshev.psi (N:ℝ)-Chebyshev.theta (N:ℝ) := by rw [sum_sub_distrib,eψ,eθ]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hN)

private theorem card_progression (N q r : ℕ) (hq : 0<q) :
    (((Icc 1 N).filter (fun n : ℕ => n%q=r%q)).card : ℝ) ≤ (N:ℝ)/q+1 := by
  classical
  let S := (Icc 1 N).filter (fun n : ℕ => n%q=r%q)
  have hinj : Set.InjOn (fun n : ℕ => n / q) S := by
    intro m hm n hn he
    have hmod : m%q=n%q := (mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm
    change m / q = n / q at he
    calc
      m = m%q + q*(m/q) := (Nat.mod_add_div m q).symm
      _ = n%q + q*(n/q) := by rw [hmod,he]
      _ = n := Nat.mod_add_div n q
  have himage : S.image (fun n => n/q) ⊆ range (N/q+1) := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
  have hc : S.card ≤ N/q+1 := calc
    _ = (S.image (fun n => n/q)).card := (card_image_of_injOn hinj).symm
    _ ≤ _ := (card_le_card himage).trans_eq (card_range _)
  have hh := Nat.mul_le_mul_left q hc
  have hd := Nat.mul_div_le N q
  have hb : q*S.card ≤ N+q := by nlinarith
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hb' : (q:ℝ)*(S.card:ℝ) ≤ (N:ℝ)+q := by exact_mod_cast hb
  change (S.card:ℝ) ≤ _
  calc
    _ ≤ ((N:ℝ)+q)/q := (le_div_iff₀ hq').2 (by simpa [mul_comm] using hb')
    _ = _ := by field_simp

private theorem theta_trivial {N q r : ℕ} (hN:1≤N) (hq:0<q) :
    |theta N q r| ≤ ((N:ℝ)/q+1+2*N/sqrt q)*log N := by
  classical
  let s := Icc 1 N
  let a := s.filter (fun n:ℕ => n%q=r%q)
  let b := s.filter (fun n:ℕ => n.Coprime q)
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hl := Real.log_nonneg hn
  have ht0 (n:ℕ) : 0≤th n := by
    by_cases hp:n.Prime
    · simp only [th,if_pos hp]
      exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    · simp [th,hp]
  have hsum (S:Finset ℕ) (hS:S⊆s) : ∑ n∈S,th n ≤ (S.card:ℝ)*log N := by
    calc
      _ ≤ ∑ _n∈S,log (N:ℝ) := by
        apply sum_le_sum
        intro n hnS
        obtain ⟨hn1,hnN⟩ := mem_Icc.mp (hS hnS)
        by_cases hp:n.Prime
        · simp only [th,if_pos hp]
          exact Real.log_le_log (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast hnN)
        · simpa [th,hp] using hl
      _ = _ := by simp [nsmul_eq_mul]
  have ha : (a.card:ℝ) ≤ (N:ℝ)/q+1 := card_progression N q r hq
  have hb : (b.card:ℝ) ≤ N := by
    have h : b.card ≤ N := (card_filter_le _ _).trans_eq (by simp [s])
    exact_mod_cast h
  have he : theta N q r = (∑ n∈a,th n) - (∑ n∈b,th n)/(q.totient:ℝ) := by
    dsimp only [theta,a,b,s]
    rw [sum_filter, sum_filter, sum_div, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n hn'
    unfold classDefect
    by_cases h1:n%q=r%q <;> by_cases h2:n.Coprime q <;>
      simp only [h1, h2, if_true, if_false] <;> (try rw [if_pos h2, if_pos h2]) <;> ring
  have h1 := (hsum a (filter_subset _ _)).trans (mul_le_mul_of_nonneg_right ha hl)
  have h2 := (hsum b (filter_subset _ _)).trans (mul_le_mul_of_nonneg_right hb hl)
  have h2' : (∑ n∈b,th n)/(q.totient:ℝ) ≤ (2*(N:ℝ)/sqrt q)*log N := by
    calc
      _ ≤ ((N:ℝ)*log N)/(q.totient:ℝ) := div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ = ((N:ℝ)*log N)*(1/(q.totient:ℝ)) := by ring
      _ ≤ ((N:ℝ)*log N)*(2/sqrt q) := mul_le_mul_of_nonneg_left (reciprocal_totient_le_two_div_sqrt hq) (mul_nonneg (Nat.cast_nonneg _) hl)
      _ = _ := by ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sum_nonneg fun n _ => ht0 n),
      abs_of_nonneg (div_nonneg (sum_nonneg fun n _ => ht0 n) (Nat.cast_nonneg _))]
  linarith [add_le_add h1 h2']

private theorem exp_beats_log {t A:ℝ} (ht:0<t) (hA:0<A) :
    ∀ᶠ y:ℝ in atTop, exp (-(t*sqrt (log y)))*(log y)^A ≤ 1 := by
  have hh := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ)<1/2)).bound (div_pos ht hA)
  filter_upwards [Real.tendsto_log_atTop.eventually hh,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with y hy hly
  have hpos : 0<log y := by linarith
  have hlog := Real.log_nonneg hly
  have h : log (log y) ≤ (t/A)*sqrt (log y) := by
    simpa only [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg hlog,
      abs_of_nonneg (Real.rpow_nonneg hpos.le _),Real.sqrt_eq_rpow,one_div] using hy
  have hm := mul_le_mul_of_nonneg_right h hA.le
  have hs : ((t/A)*sqrt (log y))*A = t*sqrt (log y) := by field_simp
  rw [hs] at hm
  rw [Real.rpow_def_of_pos hpos,← Real.exp_add,Real.exp_le_one_iff]
  linarith

private theorem theta_all (input : Weighted) :
    ∀ A≥(1:ℝ),∃ K>0,∀ᶠ N:ℕ in atTop,∀ q r:ℕ,0<q → r.Coprime q→
      |theta N q r| ≤ K*(N:ℝ)/(log N)^A := by
  classical
  obtain ⟨t,ht,sw⟩ := input
  intro A hA
  have hA' : 0<A := by linarith
  obtain ⟨C,hC,hw⟩ := sw ((A+1)*2) (by linarith)
  refine ⟨C+4,by linarith,?_⟩
  have ef : ∀ᶠ y:ℝ in atTop, (log y)^(A+1) ≤ sqrt y := by
    simpa only [Real.sqrt_eq_rpow,one_div] using (log_rpow_le_rpow_eventually (A+1) (by norm_num : (0:ℝ)<1/2))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (exp_beats_log ht hA'),
    tendsto_natCast_atTop_atTop.eventually ef,
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))),
    eventually_ge_atTop (2:ℕ)] with N hexp hu hl hN
  intro q r hq hr
  let l := log (N:ℝ)
  let U := l^(A+1)
  change 1≤l at hl
  change U ≤ Real.sqrt N at hu
  change exp (-(t*sqrt l))*l^A≤1 at hexp
  have hlp : 0<l := by linarith
  have hla := Real.rpow_pos_of_pos hlp A
  have hU1 : 1≤U := Real.one_le_rpow hl (by linarith)
  have hU : l*l^A=U := by
    dsimp only [U]
    rw [Real.rpow_add hlp,Real.rpow_one,mul_comm]
  have hNN : (0:ℝ)≤N := Nat.cast_nonneg _
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hns := Real.sq_sqrt hNN
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  apply (le_div_iff₀ hla).2
  by_cases hs : (q:ℝ) ≤ l^((A+1)*2)
  · letI : NeZero q := ⟨hq.ne'⟩
    have hw' := hw q (ZMod.unitOfCoprime r hr) hN hs
    have hψ := to_real_small q r N hr hw'
    change |psi N q r| ≤ C*((N:ℝ)*exp (-(t*sqrt l))) at hψ
    have hpow := prime_power N q r (by omega) hq
    have hθ : |theta N q r| ≤ |psi N q r|+|psi N q r-theta N q r| := by
      calc
        _ = |psi N q r-(psi N q r-theta N q r)| := by congr 1 <;> ring
        _ ≤ _ := abs_sub _ _
    have herr : (2*sqrt (N:ℝ)*l)*l^A ≤ 2*(N:ℝ) := calc
      _ = 2*sqrt N*U := by rw [← hU]; ring
      _ ≤ 2*sqrt N*sqrt N := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by nlinarith
    have hswb : (C*((N:ℝ)*exp (-(t*sqrt l))))*l^A ≤ C*(N:ℝ) := calc
      _ = (C*(N:ℝ))*(exp (-(t*sqrt l))*l^A) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hC.le hNN) hexp
    have hsum := mul_le_mul_of_nonneg_right (hθ.trans (add_le_add hψ hpow)) hla.le
    change |theta N q r| * l^A ≤ (C*((N:ℝ)*exp (-(t*sqrt l)))+2*sqrt N*l)*l^A at hsum
    rw [add_mul] at hsum
    linarith
  · have hg : l^((A+1)*2) ≤ (q:ℝ) := (lt_of_not_ge hs).le
    have hU2 : U^2 ≤ (q:ℝ) := by
      simpa only [Real.rpow_mul hlp.le,Real.rpow_two,U] using hg
    have huq : U ≤ Real.sqrt q := by
      simpa only [Real.sqrt_sq (by linarith : 0≤U)] using Real.sqrt_le_sqrt hU2
    have hqU : U≤(q:ℝ) := by nlinarith
    have huN : U≤(N:ℝ) := by
      have hsN : 1 ≤ Real.sqrt (N : ℝ) := by simpa using Real.sqrt_le_sqrt hN1
      nlinarith [sq_nonneg (sqrt (N:ℝ)-1)]
    have hspos := Real.sqrt_pos.2 hqR
    have hdivq : ((N:ℝ)/q)*U ≤ N := by
      calc
        _ ≤ ((N:ℝ)/q)*q := mul_le_mul_of_nonneg_left hqU (div_nonneg hNN hqR.le)
        _ = _ := div_mul_cancel₀ _ hqR.ne'
    have hdivs : (2*N/sqrt (q:ℝ))*U ≤ 2*(N:ℝ) := by
      calc
        _ ≤ (2*N/sqrt (q:ℝ))*sqrt q := mul_le_mul_of_nonneg_left huq (by positivity)
        _ = _ := div_mul_cancel₀ _ hspos.ne'
    have hsum := mul_le_mul_of_nonneg_right (theta_trivial (N:=N) (q:=q) (r:=r) (by omega) hq) hla.le
    calc
      _ ≤ (((N:ℝ)/q+1+2*N/sqrt q)*l)*l^A := hsum
      _ = ((N:ℝ)/q)*U+U+(2*N/sqrt q)*U := by rw [← hU]; ring
      _ ≤ (C+4)*(N:ℝ) := by nlinarith [mul_nonneg hC.le hNN]

private theorem theta_range {R m q r:ℕ} (hRm : R ≤ m) :
    ∑ n∈Ioc R m,th n*classDefect q r n = theta m q r-theta R q r := by
  have hsub : Icc 1 R ⊆ Icc 1 m := fun n hn => mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans hRm⟩
  have he : Icc 1 m \ Icc 1 R = Ioc R m := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  unfold theta
  rw [← he,sum_sdiff_eq_sub hsub]

private theorem actual_interval (input:Weighted) : Interval := by
  classical
  intro A hA
  obtain ⟨K,hK,he⟩ := theta_all input A hA
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 he
  have hlog2 : 0<log (2:ℝ) := Real.log_pos (by norm_num)
  have htwo : (0:ℝ)<(2:ℝ)^A := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨(4*K*(2:ℝ)^A)/log 2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N₀:ℝ),eventually_ge_atTop (2:ℝ)] with x hx hx2
  intro u v hxu huv hv q r hq hr
  let R := ⌊u⌋₊
  let N := ⌊v⌋₊
  have hRN : R≤N := Nat.floor_mono huv
  have hR : 2≤R := Nat.le_floor (by simpa using hx2.trans hxu)
  have h0R : N₀≤R := Nat.le_floor (hx.trans hxu)
  have hx0 : 0<x := by linarith
  have hxlog : 0<log x := Real.log_pos (by linarith)
  have hxpow := Real.rpow_pos_of_pos hxlog A
  let B := (2*K*(2:ℝ)^A)*x/(log x)^A
  have hB : 0≤B := by dsimp only [B]; positivity
  have hM (m:ℕ) (hRm : R ≤ m) (hmN:m≤N) : |theta m q r|≤B := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hR.trans hRm
    have hmp : (0 : ℝ) < (m : ℝ) := by linarith
    have hml := Real.log_pos (by linarith : 1<(m:ℝ))
    have hmpow := Real.rpow_pos_of_pos hml A
    have hmax : (m:ℝ)≤2*x :=
      (by exact_mod_cast hmN : (m:ℝ)≤(N:ℝ)).trans ((Nat.floor_le (by linarith : 0≤v)).trans hv)
    have hmin : x≤2*(m:ℝ) := by
      have hfloor : u<(R:ℝ)+1 := Nat.lt_floor_add_one _
      have hmR : (R : ℝ) ≤ (m : ℝ) := by exact_mod_cast hRm
      linarith
    have hlog : log x≤2*log (m:ℝ) := calc
      _ ≤ log (2*(m:ℝ)) := Real.log_le_log hx0 hmin
      _ = log 2+log (m:ℝ) := Real.log_mul (by norm_num) hmp.ne'
      _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hm2]
    have hp : (log x)^A ≤ (2:ℝ)^A*(log (m:ℝ))^A := by
      simpa only [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hml.le] using
        Real.rpow_le_rpow hxlog.le hlog (by linarith : 0≤A)
    have hbase := (le_div_iff₀ hmpow).1 (hN₀ m (h0R.trans hRm) q r hq hr)
    apply (le_div_iff₀ hxpow).2
    calc
      _ ≤ |theta m q r| * ((2:ℝ)^A*(log (m:ℝ))^A) := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      _ = (|theta m q r| * (log (m:ℝ))^A)*(2:ℝ)^A := by ring
      _ ≤ (K*(m:ℝ))*(2:ℝ)^A := mul_le_mul_of_nonneg_right hbase htwo.le
      _ ≤ (K*(2*x))*(2:ℝ)^A := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hK.le) htwo.le
      _ = _ := by ring
  let F (n:ℕ) : ℂ := ((th n * classDefect q r n : ℝ):ℂ)
  have hprefix (m:ℕ) (hm:m∈Icc R N) : ‖∑ n∈Ioc R m,F n‖ ≤ 2*B := by
    obtain ⟨hRm,hmN⟩ := mem_Icc.mp hm
    dsimp only [F]
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,theta_range hRm]
    exact (abs_sub _ _).trans (by linarith [hM m hRm hmN,hM R le_rfl hRN])
  have ab := hardHBPrime_inverseLogAbel hR hRN F (by positivity : 0≤2*B) hprefix
  have hid : ∑ n∈Ioc R N,F n*((log (n:ℝ))⁻¹:ℂ) =
      ((∑ n∈(Ioc R N).filter Nat.Prime,classDefect q r n:ℝ):ℂ) := by
    rw [sum_filter,Complex.ofReal_sum]
    apply sum_congr rfl
    intro n hn
    have hn' : 1<n := by have := (mem_Ioc.mp hn).1; omega
    have hnp : log (n:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn')).ne'
    by_cases hp:n.Prime
    · simp only [F,th,if_pos hp,Complex.ofReal_mul]
      have hnp' : ((log (n:ℝ):ℝ):ℂ) ≠ 0 := by exact_mod_cast hnp
      field_simp
    · simp [F,th,hp]
  rw [hid,Complex.norm_real,Real.norm_eq_abs] at ab
  change |∑ n∈(Ioc R N).filter Nat.Prime,classDefect q r n| ≤ _
  have hlogR : log (2:ℝ)≤log (R:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hR)
  calc
    _ ≤ 2*B/log (R:ℝ) := ab
    _ ≤ 2*B/log 2 := div_le_div_of_nonneg_left (by positivity) hlog2 hlogR
    _ = _ := by dsimp only [B]; ring

end CenteredUnweighting174

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.H2 := by
  exact CenteredUnweighting174.actual_interval
end
/-
# Licensing scope

The single repository-level licence for Bombieri-Vinogradov in Lean is the
[Apache License 2.0](LICENSE), as recorded by `project.license` in
`formalization.yaml`. Except where a file says otherwise, Apache-2.0 applies
to the copyrightable interests that project contributors are authorized to
license in original repository material, including Lean source, scripts,
configuration, project documentation, and project-authored data arrangements.

## Research paper

The original expression in `paper/research-paper.tex` and the PDF built from
it is available, at the recipient's choice, under either:

- Apache License 2.0; or
- [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)
  (`CC-BY-4.0`).

The paper carries this notice in both its source and rendered PDF. This
additional option does not replace or make ambiguous the repository's
Apache-2.0 default.

## Mathematics, sources, and dependencies

Licensing and scholarly provenance are separate:

- This repository does not claim ownership of mathematical statements, facts,
  methods, or results. Attribution and the relationship between cited sources
  and Lean declarations are recorded in `formalization.yaml` and the research
  paper.
- Cited papers and supplied literature retain their own copyrights and terms
  of access. The repository licence does not relicense them.
- Git dependencies named in `lake-manifest.json` and the Lean toolchain retain
  their own licences and copyright notices.
- A file incorporating third-party copyrightable material remains subject to
  the third party's notice and licence as well as any licence applying to
  project-authored modifications.

## Generated distributions

The Linux Lean-build release archive contains compiled project build outputs
and a copy of this licensing information. It does not include checked-out
dependency source trees under `.lake/packages`.

The API-documentation archive is an aggregate: doc-gen4 emits pages for
Bombieri-Vinogradov in Lean and transitive imports so declaration links work
offline. CI therefore adds a `licensing/` directory containing this project
notice, the root Apache-2.0 text, Lean toolchain notices, and top-level licence
or notice files from every pinned package represented in the documentation.
Nothing in that archive changes the terms applying to third-party material.

## Contributions

Unless explicitly agreed and marked otherwise, contributions are accepted
under Apache-2.0. Contributors must preserve applicable third-party notices
and submit only material they are authorized to license.
-/
/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
