import OMAReductions.R_oeis_a360589_R1
-- Credit: @ordinarybob. The identity for smooth nondivisors follows @minimumnz in the parent reduction.
/-! Initial prime supports. The two-prime case and an effective cofactor cutoff are proved here. -/
namespace SolverB.Record
open OMA.S_oeis_a360589
private def bad (P : Finset ℕ) (S : ℕ) : Finset ℕ :=
  (Finset.Icc 1 S).filter (fun d => d.primeFactors ⊆ P ∧ ¬d ∣ S)

theorem radpos (n : ℕ) : 0 < rad n := by
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem rad_factors (n : ℕ) : (rad n).primeFactors=n.primeFactors :=
  Nat.primeFactors_prod_primeFactors n

theorem rad_iff {a b : ℕ} : rad a=rad b ↔ a.primeFactors=b.primeFactors := by
  refine ⟨fun h => ?_, fun h => by simp [rad,h]⟩
  simpa only [rad_factors] using congrArg Nat.primeFactors h

theorem rad_factor (n : ℕ) : rad n*(n/rad n)=n := by
  exact Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd n)

theorem smooth_nondivisors {n S : ℕ} (hn : 0 < n) (hs : rad n*S=n) :
    f n=(bad n.primeFactors S).card := by
  classical
  let R := rad n
  have hr : 0 < R := radpos n
  have him : ((bad n.primeFactors S).image (fun x => R*x)) =
      (Finset.Ico 1 n).filter (fun k => rad k = rad n ∧ ¬k ∣ n) := by
    ext k
    constructor
    · intro hk
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hdI,hdP,hnd⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1,hdS⟩ := Finset.mem_Icc.mp hdI
      have hdlt : d < S := lt_of_le_of_ne hdS (fun e => hnd (e ▸ dvd_rfl))
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.mul_pos hr hd1,?_⟩,rad_iff.mpr ?_,?_⟩
      · rw [←hs]; exact Nat.mul_lt_mul_of_pos_left hdlt hr
      · rw [Nat.primeFactors_mul hr.ne' (by omega),show R.primeFactors=n.primeFactors from rad_factors n]
        exact Finset.union_eq_left.mpr hdP
      · rw [←hs]; change ¬ R*d ∣ R*S; simpa only [Nat.mul_dvd_mul_iff_left hr] using hnd
    · intro hk
      obtain ⟨hkI,he,hnd⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1,hkn⟩ := Finset.mem_Ico.mp hkI
      have eqP := rad_iff.mp he
      have hR : R ∣ k := (Nat.prod_primeFactors_dvd_iff (by omega)).mpr eqP.symm.subset
      obtain ⟨d,rfl⟩ := hR
      have hd1 : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hk1)
      have hrd : R*d < R*S := by change R*d < rad n*S; rwa [hs]
      have hds : d < S := (Nat.mul_lt_mul_left hr).mp hrd
      refine Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1,hds.le⟩,?_,?_⟩,rfl⟩
      · exact (Nat.primeFactors_mono (dvd_mul_left d R) (by positivity)).trans eqP.subset
      · intro hh; exact hnd (hs ▸ Nat.mul_dvd_mul_left R hh)
  rw [f,←him,Finset.card_image_of_injective]
  exact fun _ _ h => Nat.eq_of_mul_eq_mul_left hr h


private def smooth (P : Finset ℕ) (X : ℕ) := (Finset.Icc 1 X).filter fun x => x.primeFactors ⊆ P
private def base (P : Finset ℕ) := ∏ r ∈ P, r

lemma supports_base {P : Finset ℕ} (hp : ∀ r ∈ P, Nat.Prime r) : (base P).primeFactors=P := by
  induction P using Finset.induction_on with
  | empty => simp [base]
  | @insert r P hr ih =>
    have h := hp r (by simp)
    have ppos : 0 < base P := Finset.prod_pos fun s hs => (hp s (by simp [hs])).pos
    have hb : base (insert r P)=r*base P := Finset.prod_insert hr
    rw [hb,Nat.primeFactors_mul h.ne_zero ppos.ne',h.primeFactors,ih (fun s hs => hp s (by simp [hs]))]
    ext s; simp

lemma supports_product {P : Finset ℕ} {X : ℕ} (hp : ∀ r ∈ P, Nat.Prime r) (hX : 0<X)
    (hs : X.primeFactors ⊆ P) : (base P*X).primeFactors=P := by
  have hb : 0<base P := Finset.prod_pos fun r hr => (hp r hr).pos
  rw [Nat.primeFactors_mul hb.ne' hX.ne',supports_base hp,Finset.union_eq_left.mpr hs]

lemma bad_add_tau {P : Finset ℕ} {X : ℕ} (hX : 0<X) (hs : X.primeFactors ⊆ P) :
    (bad P X).card+X.divisors.card=(smooth P X).card := by
  have hd : X.divisors ⊆ smooth P X := by
    intro t ht
    obtain ⟨htd,_⟩ := Nat.mem_divisors.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos htd hX,Nat.le_of_dvd hX htd⟩,
      (Nat.primeFactors_mono htd hX.ne').trans hs⟩
  have he : bad P X = smooth P X \ X.divisors := by
    ext t
    simp [bad,smooth,Nat.mem_divisors,hX.ne',and_assoc]
  rw [he,Finset.card_sdiff_of_subset hd]
  have h := Finset.card_le_card hd
  omega

lemma score {P : Finset ℕ} {X : ℕ} (hp : ∀ r ∈ P, Nat.Prime r) (hX : 0<X)
    (hs : X.primeFactors ⊆ P) :
    f (base P*X)+X.divisors.card=(smooth P X).card := by
  have hb : 0<base P := Finset.prod_pos fun r hr => (hp r hr).pos
  have hP := supports_product hp hX hs
  have hr : rad (base P*X)=base P := by unfold rad; rw [hP]; rfl
  rw [smooth_nondivisors (Nat.mul_pos hb hX) (S:=X) (by rw [hr]),hP]
  exact bad_add_tau hX hs

end SolverB.Record
namespace SolverB.Record
open OMA.S_oeis_a360589
lemma common_support {A : Finset ℕ} {q x : ℕ} (hq : q.Prime) (hx : 0 < x)
    (hs : x.primeFactors ⊆ insert q A) : (ordCompl[q] x).primeFactors ⊆ A := by
  intro r hr
  have h := hs (Nat.primeFactors_mono (Nat.ordCompl_dvd x q) hx.ne' hr)
  rcases Finset.mem_insert.mp h with he|h
  · subst r
    exact False.elim (Nat.not_dvd_ordCompl hq hx.ne' (Nat.mem_primeFactors.mp hr).2.1)
  · exact h
lemma base_pos {A : Finset ℕ} (hA : ∀ r ∈ A, Nat.Prime r) : 0 < base A :=
  Finset.prod_pos fun r hr => (hA r hr).pos

lemma insert_primes {p : ℕ} {A : Finset ℕ} (hp : p.Prime) (hA : ∀ r ∈ A, Nat.Prime r) :
    ∀ r ∈ insert p A, Nat.Prime r := by
  intro r hr;rcases Finset.mem_insert.mp hr with rfl|h;exact hp;exact hA _ h

lemma mem_bad {A : Finset ℕ} {S x : ℕ} : x ∈ bad A S ↔
    0 < x ∧ x ≤ S ∧ x.primeFactors ⊆ A ∧ ¬ x ∣ S := by
  simp [bad,and_assoc,show 1 ≤ x ↔ 0 < x by omega]

lemma mem_smooth {A : Finset ℕ} {S x : ℕ} : x ∈ smooth A S ↔
    0 < x ∧ x ≤ S ∧ x.primeFactors ⊆ A := by simp [smooth,and_assoc,show 1 ≤ x ↔ 0 < x by omega]
lemma tau_pow2 (a : ℕ) : (2^a).divisors.card=a+1 := by
  rw [Nat.divisors_prime_pow Nat.prime_two]
  simp
end SolverB.Record

namespace SolverB.InitialRecord
open SolverB.Record OMA.S_oeis_a360589
lemma one_prime {p y : ℕ} (hp : p.Prime) (hy : 0 < y) (hs : y.primeFactors ⊆ {p}) :
    y=p^(y.factorization p) := by
  have h := common_support (A:=∅) hp hy (by simpa using hs)
  have he : ordCompl[p] y=1 := (Nat.primeFactors_eq_empty.mp (Finset.subset_empty.mp h)).resolve_left (Nat.ordCompl_pos p hy.ne').ne'
  simpa only [he,mul_one] using (Nat.ordProj_mul_ordCompl_eq_self y p).symm

lemma decomp_two {r q x : ℕ} (hr : r.Prime) (hq : q.Prime) (hx : 0 < x)
    (h : x.primeFactors ⊆ insert q {r}) :
    ∃ i : ℕ, x=q^(x.factorization q)*r^i := by
  let U := ordCompl[q] x
  have hU : U=r^(U.factorization r) := one_prime hr (Nat.ordCompl_pos q hx.ne') (common_support hq hx h)
  exact ⟨U.factorization r,(Nat.ordProj_mul_ordCompl_eq_self x q).symm.trans (congrArg (q^(x.factorization q)*·) hU)⟩

theorem interval_count {r q S T : ℕ} (hr : r.Prime) (hq : q.Prime) (hS : S ≤ r*T) :
    (smooth (insert q {r}) S).card ≤ (smooth (insert q {r}) T).card + Nat.log q S+1 := by
  let P : Finset ℕ := insert q {r}
  let D := smooth P S \ smooth P T
  have props {x : ℕ} (hx : x ∈ D) : T < x ∧ x≤S ∧ 0 < x ∧ x.primeFactors ⊆ P := by
    obtain ⟨h,hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hx0,hxS,hxP⟩ := mem_smooth.mp h
    exact ⟨lt_of_not_ge (fun hle => hn (mem_smooth.mpr ⟨hx0,hle,hxP⟩)),hxS,hx0,hxP⟩
  let g (x : ℕ) := x.factorization q
  have hcard : D.card ≤ (Finset.range (Nat.log q S+1)).card := by
    apply Finset.card_le_card_of_injOn g
    · intro x hx
      obtain ⟨_,hxs,hx0,_⟩ := props hx
      have hl := Nat.le_log_of_pow_le hq.one_lt ((Nat.ordProj_le q hx0.ne').trans hxs)
      exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hl)
    · intro x hx y hy he
      obtain ⟨hTx,hxS,hx0,hxP⟩ := props hx
      obtain ⟨hTy,hyS,hy0,hyP⟩ := props hy
      obtain ⟨i,ei⟩ := decomp_two hr hq hx0 hxP
      obtain ⟨j,ej⟩ := decomp_two hr hq hy0 hyP
      change x.factorization q=y.factorization q at he
      rw [he] at ei
      have step (a b : ℕ) (h : a < b) : r*(q^(y.factorization q)*r^a) ≤ q^(y.factorization q)*r^b := by
        calc _ = q^(y.factorization q)*r^(a+1) := by ring
             _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr.pos h)
      have ij : i=j := by
        rcases lt_trichotomy i j with h|h|h
        · have hxy : r*x≤y := (congrArg (r*·) ei).le.trans ((step _ _ h).trans ej.symm.le)
          exact False.elim ((Nat.mul_lt_mul_of_pos_left hTx hr.pos).not_ge ((hxy.trans hyS).trans hS))
        · exact h
        · have hyx : r*y≤x := (congrArg (r*·) ej).le.trans ((step _ _ h).trans ei.symm.le)
          exact False.elim ((Nat.mul_lt_mul_of_pos_left hTy hr.pos).not_ge ((hyx.trans hxS).trans hS))
      exact ei.trans (ij ▸ ej.symm)
  have h := Finset.card_le_card_sdiff_add_card (s:=smooth P S) (t:=smooth P T)
  change (smooth P S).card ≤ D.card+(smooth P T).card at h
  rw [Finset.card_range] at hcard
  change (smooth P S).card ≤ (smooth P T).card+Nat.log q S+1
  omega

lemma log_times {p u : ℕ} (hp : 1 < p) (hu : 0 < u) (a : ℕ) :
    Nat.log p (p^a*u)=a+Nat.log p u := by
  induction a with
  | zero => simp
  | succ a h =>
    rw [show p^(a+1)*u=p^a*u*p by ring,Nat.log_mul_base hp (by positivity),h];omega

lemma twotau {a b : ℕ} : (2^a*3^b).divisors.card=(a+1)*(b+1) := by
  have hc : Nat.Coprime (2^a) (3^b) := ((show Nat.Coprime 2 3 by decide).pow_left a).pow_right b
  rw [hc.card_divisors_mul,tau_pow2,Nat.divisors_prime_pow Nat.prime_three];simp

lemma pow_supp {p : ℕ} (hp : p.Prime) (a : ℕ) {P : Finset ℕ} (h : p∈P) : (p^a).primeFactors ⊆ P := by
  intro r hr
  have eq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr) hp).mp
    ((Nat.prime_of_mem_primeFactors hr).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hr))
  exact eq ▸ h

lemma two_comp {S T : ℕ} (ht : 0  <  T) (hst : T < S) (hT : T.primeFactors ⊆ insert 3 {2})
    (hS : S.primeFactors ⊆ insert 3 {2}) (hhalf : S≤2*T)
    (htau : T.divisors.card + Nat.log 3 S+1 ≤ S.divisors.card) :
    ∃ m : ℕ, 0 < m ∧ m < 6*S ∧ (bad (insert 3 {2}) S).card ≤ f m := by
  have hmass := interval_count Nat.prime_two Nat.prime_three hhalf
  have eq1 := bad_add_tau (ht.trans hst) hS
  have hp : ∀ r ∈ insert 3 ({2}:Finset ℕ), Nat.Prime r := by intro r hr;simp at hr;rcases hr with rfl|rfl <;> decide
  have eq2 := score hp ht hT
  have eb : base (insert 3 {2})=6 := by norm_num [base]
  rw [eb] at eq2
  exact ⟨6*T,by positivity,Nat.mul_lt_mul_of_pos_left hst (by decide),by omega⟩
end SolverB.InitialRecord

namespace SolverB.InitialRecord
open SolverB.Record OMA.S_oeis_a360589

lemma cheap_two_logs {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hex : a ≠ 2 ∨ 3 ≤ b) :
    Nat.log 2 (3^b)+Nat.log 3 (2^a)+1 ≤ a*b := by
  have u : Nat.log 2 (3^b) < 2*b := by
    apply Nat.log_lt_of_lt_pow (by positivity)
    calc 3^b < 4^b := Nat.pow_lt_pow_left (by decide) (by omega)
         _ = 2^(2*b) := by rw [pow_mul];rfl
  by_cases a2 : a=2
  · subst a
    have b3 : 3 ≤ b := hex.resolve_left (by simp)
    let d := b-3
    have e : b=d+3 := by dsimp [d];omega
    have lo : Nat.log 2 (3^b) < 2*b-1 := by
      apply Nat.log_lt_of_lt_pow (by positivity)
      calc 3^b = 3^d*27 := by rw [e,pow_add];norm_num
           _ < 4^d*32 := Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (by decide) d) (by decide) (by positivity)
           _ = 2^(2*b-1) := by
             rw [show 2*b-1=2*d+5 by omega,pow_add,pow_mul];norm_num
    have v : Nat.log 3 (2^2)=1 := by decide
    omega
  · have a3 : 3 ≤ a := by omega
    let c:=a-3
    let d:=b-1
    have ea : a=c+3 := by dsimp [c];omega
    have eb : b=d+1 := by dsimp [d];omega
    have v : Nat.log 3 (2^a) < a-1 := by
      apply Nat.log_lt_of_lt_pow (by positivity)
      calc 2^a = 2^c*8 := by rw [ea,pow_add];norm_num
           _ < 3^c*9 := Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (by decide) c) (by decide) (by positivity)
           _ = 3^(a-1) := by rw [show a-1=c+2 by omega,pow_add];norm_num
    have h : 2*b+a ≤ a*b+2 := by rw [ea,eb];nlinarith [Nat.zero_le (c*d)]
    omega

theorem two_prime_initial (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ m < 6*(2^a*3^b) ∧ (bad (insert 3 {2}) (2^a*3^b)).card ≤ f m := by
  let S:=2^a*3^b
  have hS : 0 < S := by dsimp [S];positivity
  have hP : S.primeFactors ⊆ insert 3 ({2}:Finset ℕ) := by
    dsimp [S];rw [Nat.primeFactors_mul (by positivity) (by positivity)]
    exact Finset.union_subset (pow_supp Nat.prime_two a (by simp)) (pow_supp Nat.prime_three b (by simp))
  have tS : S.divisors.card=(a+1)*(b+1) := twotau
  have l2 : Nat.log 2 S=a+Nat.log 2 (3^b) := log_times (by decide) (by positivity) _
  have l3 : Nat.log 3 S=b+Nat.log 3 (2^a) := by dsimp [S];rw [mul_comm];exact log_times (by decide) (by positivity) _
  change ∃ m : ℕ, 0 < m ∧ m < 6*S ∧ (bad (insert 3 {2}) S).card ≤ f m
  by_cases a1 : a=1
  · subst a
    have he : S=2*3^b := by rfl
    apply two_comp (T:=3^b) (by positivity) (by rw [he];have := pow_pos (by decide : 0<3) b;omega)
      (pow_supp Nat.prime_three b (by simp)) hP he.le
    rw [Nat.divisors_prime_pow Nat.prime_three,Finset.card_map,Finset.card_range,tS,l3]
    have h : Nat.log 3 (2^1)=0 := by decide
    omega
  · by_cases a2 : a=2
    · subst a
      have he : S=4*3^b := by rfl
      have het : 3^(b+1)=3*3^b := by rw [pow_succ,mul_comm]
      have hpow := pow_pos (by decide : 0<3) b
      apply two_comp (T:=3^(b+1)) (by positivity) (by rw [he,het];omega)
        (pow_supp Nat.prime_three (b+1) (by simp)) hP (by rw [he,het];omega)
      rw [Nat.divisors_prime_pow Nat.prime_three,Finset.card_map,Finset.card_range,tS,l3]
      have h : Nat.log 3 (2^2)=1 := by decide
      omega
    · let x:=Nat.log 2 S
      have hle : 2^x ≤ S := Nat.pow_log_le_self _ hS.ne'
      have hlt : 2^x < S := by
        apply lt_of_le_of_ne hle
        intro he
        have hd : 3 ∣ S := (dvd_pow_self 3 (by omega : b≠0)).trans (dvd_mul_left _ _)
        rw [←he] at hd
        exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
      have hhalf : S ≤ 2*2^x := by
        have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) S).le
        simpa [pow_succ,mul_comm,x] using h
      apply two_comp (T:=2^x) (by positivity) hlt (pow_supp Nat.prime_two x (by simp)) hP hhalf
      have h := cheap_two_logs (by omega : 2≤a) hb (by omega)
      rw [tau_pow2,tS,l3]
      change (Nat.log 2 S+1)+(b+Nat.log 3 (2^a))+1 ≤ _
      rw [l2]
      nlinarith
end SolverB.InitialRecord

namespace SolverB.InitialRecord
open SolverB.Record OMA.S_oeis_a360589

lemma support_product_upper {P : Finset ℕ} {x : ℕ} (hx : 0 < x) (hs : x.primeFactors ⊆ P) (hpP : ∀ p ∈ P, 0 < p)
    (h : ℕ → ℕ) (hfac : ∀ p ∈ P, x.factorization p ≤ h p) :
    x ≤ P.prod (fun p => p^(h p)) := by
  have ex : x=P.prod (fun p => p^(x.factorization p)) := by
    calc x=x.primeFactors.prod (fun p => p^(x.factorization p)) := (Nat.prod_factorization_pow_eq_self hx.ne').symm
         _ = _ := Finset.prod_subset hs (fun p _ hp => by
           have hn : p ∉ x.factorization.support := hp
           rw [Finsupp.notMem_support_iff.mp hn,pow_zero])
  calc x = _ := ex
       _ ≤ _ := Finset.prod_le_prod' (fun p hp => Nat.pow_le_pow_right (hpP p hp) (hfac p hp))

lemma not_div_prime_power {r z : ℕ} (hr : r.Prime) (hz : 1 < z) (hn : ¬r ∣ z) (t : ℕ) : ¬z ∣ r^t := by
  intro hd
  obtain ⟨a,_,he⟩ := (Nat.dvd_prime_pow hr).mp hd
  by_cases ha : a=0
  · simp [ha] at he;omega
  · exact hn (he ▸ dvd_pow_self r ha)

theorem cutoff {P : Finset ℕ} {r S : ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (hr : r.Prime) (hrP : r ∉ P)
    (hs : S.primeFactors ⊆ P) (idx cut : ℕ → ℕ) (hinj : Set.InjOn idx (P : Set ℕ))
    (hidx : ∀ p ∈ P, 0 < idx p) (hsave : ∀ p ∈ P, r^(idx p+2) ≤ p^(cut p))
    (big : r^2 * P.prod (fun p => p^(cut p)) ≤ S) :
    ∃ m : ℕ, 0 < m ∧ m < base P*S ∧ (bad P S).card ≤ f m := by
  classical
  let C:=P.prod (fun p => p^(cut p))
  have hC : 0 < C := Finset.prod_pos (fun p hp => pow_pos (hP p hp).pos _)
  have hS2 : r^2 ≤ S := by nlinarith [Nat.mul_le_mul_left (r^2) (show 1 ≤ C from hC),show r^2*C≤S from big]
  have hS : r < S := by nlinarith [hr.two_le,Nat.mul_le_mul_right r hr.two_le]
  let b := Nat.clog r S
  let t := b-2
  let T := r^t
  have hb : 2 ≤ b := by
    by_contra! h
    have hh : S ≤ r^b := Nat.le_pow_clog hr.one_lt _
    have he := Nat.pow_le_pow_right hr.pos (show b≤1 by omega)
    simp at he;omega
  have hSm : r*T < S := by
    have hh := Nat.pow_pred_clog_lt_self hr.one_lt (show 1<S by have := hr.two_le;omega)
    have he : b.pred=t+1 := by dsimp [t];omega
    change r^b.pred < S at hh
    rw [he,pow_succ,mul_comm] at hh;exact hh
  have hcap : S ≤ r^2*T := by
    have he : b=2+t := by dsimp [t];omega
    calc S ≤ r^b := Nat.le_pow_clog hr.one_lt _
         _ = r^2*T := by rw [he,pow_add]
  have hCT : C ≤ T := Nat.le_of_mul_le_mul_left (big.trans hcap) (pow_pos hr.pos 2)
  let Q := insert r P
  have hT : 0<T := pow_pos hr.pos _
  have htP : T.primeFactors ⊆ Q := pow_supp hr _ (Finset.mem_insert_self ..)
  let mult (j : ℕ) := if hh : ∃ p ∈ P, idx p=j then hh.choose^(cut hh.choose) else 1
  have mult0 : mult 0=1 := by
    have h : ¬∃p∈P,idx p=0 := by rintro ⟨p,hp,he⟩;have := hidx p hp;omega
    simp [mult,h]
  have multi (p : ℕ) (hp : p∈P) : mult (idx p)=p^(cut p) := by
    let e : ∃ a ∈ P, idx a=idx p := ⟨p,hp,rfl⟩
    have he := hinj e.choose_spec.1 hp e.choose_spec.2
    simp [mult,e,he]
  let decode (y : ℕ) := mult (y.factorization r)*ordCompl[r] y
  have incl : bad P S ⊆ (bad Q T).image decode := by
    intro x hx
    obtain ⟨hx0,hxS,hxP,hxb⟩ := mem_bad.mp hx
    have hnx : ¬r∣x := fun hd => hrP (hxP (hr.mem_primeFactors hd hx0.ne'))
    have hx1 : 1<x := by
      by_contra! h
      have he : x=1 := by omega
      exact hxb (he ▸ one_dvd S)
    by_cases hh : ∃ p ∈ P, cut p < x.factorization p
    · obtain ⟨p,hp,hhigh⟩ := hh
      let w:=p^(cut p)
      let v:=x/w
      let y:=r^(idx p)*v
      have hw : 0<w := pow_pos (hP p hp).pos _
      have hwx : w∣x := ((hP p hp).pow_dvd_iff_le_factorization hx0.ne').mpr hhigh.le
      have wv : w*v=x := Nat.mul_div_cancel' hwx
      have hv : 0<v := Nat.div_pos (Nat.le_of_dvd hx0 hwx) hw
      have hvx : v∣x := wv ▸ dvd_mul_left v w
      have hrV : ¬r∣v := fun hd => hnx (hd.trans hvx)
      have hplus : p^(cut p+1)∣x := ((hP p hp).pow_dvd_iff_le_factorization hx0.ne').mpr hhigh
      have hpv : p∣v := by
        rw [pow_succ,←wv] at hplus
        exact (Nat.mul_dvd_mul_iff_left hw).mp hplus
      have hv1 := (hP p hp).one_lt.trans_le (Nat.le_of_dvd hv hpv)
      have hy : 0<y := Nat.mul_pos (pow_pos hr.pos _) hv
      have hyT : y ≤ T := by
        apply Nat.le_of_mul_le_mul_left ?_ (pow_pos hr.pos 2)
        calc r^2*y = r^(idx p+2)*v := by dsimp [y];rw [pow_add];ring
             _ ≤ w*v := Nat.mul_le_mul_right _ (hsave p hp)
             _ = x := wv
             _ ≤ S := hxS
             _ ≤ _ := hcap
      have hyQ : y.primeFactors ⊆ Q := by
        dsimp [y];rw [Nat.primeFactors_mul (pow_ne_zero _ hr.ne_zero) hv.ne']
        exact Finset.union_subset (pow_supp hr _ (Finset.mem_insert_self ..))
          (((Nat.primeFactors_mono hvx hx0.ne').trans hxP).trans (Finset.subset_insert ..))
      have hyb : ¬y∣T := fun hd => not_div_prime_power hr hv1 hrV t ((dvd_mul_left v _).trans hd)
      have he : y.factorization r=idx p := by
        dsimp [y];rw [Nat.factorization_mul (pow_ne_zero _ hr.ne_zero) hv.ne',hr.factorization_pow]
        simp only [Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hrV,add_zero]
      refine Finset.mem_image.mpr ⟨y,mem_bad.mpr ⟨hy,hyT,hyQ,hyb⟩,?_⟩
      dsimp only [decode];rw [show ordCompl[r] y=v from Nat.ordCompl_pow_mul_of_not_dvd _ hr hrV,he,multi p hp]
      exact wv
    · have hfac : ∀ p ∈ P, x.factorization p ≤ cut p := by intro p hp;by_contra! h;exact hh ⟨p,hp,h⟩
      have hxC := support_product_upper hx0 hxP (fun p hp => (hP p hp).pos) cut hfac
      refine Finset.mem_image.mpr ⟨x,mem_bad.mpr ⟨hx0,hxC.trans hCT,hxP.trans (Finset.subset_insert ..),
        not_div_prime_power hr hx1 hnx t⟩,?_⟩
      dsimp only [decode];rw [Nat.factorization_eq_zero_of_not_dvd hnx,mult0,one_mul]
      simp
  have hbcard := (Finset.card_le_card incl).trans Finset.card_image_le
  have eq1 := score (insert_primes hr hP) hT htP
  have eq2 := bad_add_tau hT htP
  have eb : base Q=r*base P := Finset.prod_insert hrP
  refine ⟨base Q*T,Nat.mul_pos (base_pos (insert_primes hr hP)) hT,?_,?_⟩
  · rw [eb];simpa [mul_left_comm,mul_comm,mul_assoc] using Nat.mul_lt_mul_of_pos_left hSm (base_pos hP)
  · change (bad P S).card ≤ f (base (insert r P)*T)
    change (bad P S).card ≤ (bad (insert r P) T).card at hbcard
    dsimp only [Q] at eq1 eq2
    omega
end SolverB.InitialRecord

namespace OMA.R_oeis_a360589_R1_H1_R1
open SolverB.Record SolverB.InitialRecord OMA.S_oeis_a360589

private noncomputable def missing (P : Finset ℕ) := sInf {p : ℕ | p.Prime ∧ p ∉ P}
private def posIndex (P : Finset ℕ) (p : ℕ) := (P.sort (· ≤ ·)).idxOf p+1
private noncomputable def cutoffValue (P : Finset ℕ) :=
  let r := missing P
  r^2*P.prod (fun p => p^(Nat.clog p (r^(posIndex P p+2))))

private lemma outside (P : Finset ℕ) : (missing P).Prime ∧ missing P ∉ P := by
  have h : ({p : ℕ | p.Prime ∧ p ∉ P} : Set ℕ).Nonempty := by
    obtain ⟨p,hle,hp⟩ := Nat.exists_infinite_primes (P.sup id+1)
    exact ⟨p,hp,fun hm => by have h := Finset.le_sup (f:=id) hm;change p ≤ P.sup id at h;omega⟩
  exact Nat.sInf_mem h

private lemma large_cofactor {P : Finset ℕ} {S : ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hS : S.primeFactors ⊆ P) (hlarge : cutoffValue P ≤ S) :
    ∃ m, 0 < m ∧ m  <  base P*S ∧ (bad P S).card ≤ f m := by
  let r:=missing P
  have hr := outside P
  let F (p : ℕ) := Nat.clog p (r^(posIndex P p+2))
  apply cutoff hp hr.1 hr.2 hS (posIndex P) F ?_ ?_ ?_ hlarge
  · intro x hx y hy he
    have hh : (P.sort (· ≤ ·)).idxOf x = (P.sort (· ≤ ·)).idxOf y := by
      change _+1=_+1 at he
      exact Nat.add_right_cancel he
    have hx' : x ∈ P.sort (· ≤ ·) := by simpa using hx
    exact (List.idxOf_inj hx').mp hh
  · intro p _;exact Nat.zero_lt_succ _
  · intro p hp';exact Nat.le_pow_clog (hp p hp').one_lt _

private lemma single_score {P : Finset ℕ} {p S : ℕ} (hp : p.Prime) (hP : P ⊆ {p})
    (hS : 0  <  S) (hs : S.primeFactors ⊆ P) : bad P S=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hx0,hxS,hxP,hxb⟩ := mem_bad.mp hx
  have ex := one_prime hp hx0 (hxP.trans hP)
  have es := one_prime hp hS (hs.trans hP)
  have e : p^(x.factorization p) ≤ p^(S.factorization p) := ex ▸ es ▸ hxS
  exact hxb (ex.symm ▸ es.symm ▸ pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).mp e))

private lemma two_support {P : Finset ℕ} {S : ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hS : 0  <  S) (hs : S.primeFactors=P)
    (hi : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q  <  p → q ∈ P)
    (hmany : 2 ≤ (bad P S).card) (hc : P.card ≤ 2) :
    ∃ m, 0  <  m ∧ m  <  base P*S ∧ (bad P S).card ≤ f m := by
  have hsub : P ⊆ insert 3 ({2}: Finset ℕ) := by
    intro p h
    by_contra hn
    have hp2 : p≠2 := by rintro rfl;exact hn (by simp)
    have hp3 : p≠3 := by rintro rfl;exact hn (by simp)
    have hl : 3 < p := by have := (hp p h).two_le;omega
    have h2 := hi p h 2 Nat.prime_two (by omega)
    have h3 := hi p h 3 Nat.prime_three hl
    have incl : ({p,3,2} : Finset ℕ) ⊆ P := by intro r hr;simp at hr;rcases hr with rfl|rfl|rfl <;> assumption
    have le := Finset.card_le_card incl
    have ed : ({p,3,2}:Finset ℕ).card=3 := by simp [hp2,hp3]
    omega
  have hboth (p q : ℕ) (hq : q.Prime) (e : insert 3 ({2}:Finset ℕ)={p,q}) : p ∈ P := by
    by_contra hm
    have h1 : P ⊆ {q} := by intro r hr;have h:=e ▸ hsub hr;simp at h;rcases h with rfl|rfl;exact False.elim (hm hr);simp
    rw [single_score hq h1 hS hs.subset] at hmany;simp at hmany
  have eP : P=insert 3 ({2}:Finset ℕ) := Finset.Subset.antisymm hsub (by
    intro r hr;rcases Finset.mem_insert.mp hr with rfl|h
    · exact hboth 3 2 Nat.prime_two rfl
    · obtain rfl := Finset.mem_singleton.mp h;exact hboth 2 3 Nat.prime_three (by decide))
  have he : S.primeFactors=insert 3 ({2}:Finset ℕ) := hs.trans eP
  let a:=S.factorization 2
  let b:=S.factorization 3
  have ha : 0  <  a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (show 2 ∈ S.factorization.support by change 2 ∈ S.primeFactors;rw [he];simp))
  have hb : 0  <  b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (show 3 ∈ S.factorization.support by change 3 ∈ S.primeFactors;rw [he];simp))
  have eS : S=2^a*3^b := by
    calc S = S.primeFactors.prod (fun p => p^(S.factorization p)) := (Nat.prod_factorization_pow_eq_self hS.ne').symm
         _ = _ := by rw [he];simp [a,b,mul_comm]
  have eR : base (insert 3 ({2}:Finset ℕ))=6 := by norm_num [base]
  rw [eP,eR,eS];exact two_prime_initial a b ha hb

/-- Only finitely many prime supports and cofactors occur in this step. -/
def H1 : Prop := ∀ (P : Finset ℕ) (S : ℕ), (∀ p ∈ P, Nat.Prime p) →
  (∀ p ∈ P, ∀ q : ℕ, q.Prime → q  <  p → q ∈ P) → 3 ≤ P.card → P.card ≤ 12 →
  0  <  S → S.primeFactors = P → S  <  cutoffValue P → 2 ≤ (bad P S).card →
  ∃ (Q : Finset ℕ) (T : ℕ), (∀ q ∈ Q, Nat.Prime q) ∧ 0  <  T ∧ T.primeFactors ⊆ Q ∧
    base Q*T  <  base P*S ∧ (smooth P S).card+T.divisors.card ≤ (smooth Q T).card+S.divisors.card

/-- For larger supports each individual support has only a finite cofactor range left. -/
def H2 : Prop := ∀ (P : Finset ℕ) (S : ℕ), (∀ p ∈ P, Nat.Prime p) →
  (∀ p ∈ P, ∀ q : ℕ, q.Prime → q  <  p → q ∈ P) → 13 ≤ P.card →
  0  <  S → S.primeFactors = P → S  <  cutoffValue P → 2 ≤ (bad P S).card →
  ∃ (Q : Finset ℕ) (T : ℕ), (∀ q ∈ Q, Nat.Prime q) ∧ 0  <  T ∧ T.primeFactors ⊆ Q ∧
    base Q*T  <  base P*S ∧ (smooth P S).card+T.divisors.card ≤ (smooth Q T).card+S.divisors.card

theorem main : H1 → H2 → OMA.R_oeis_a360589_R1.H1 := by
  intro finite larger n S hn hRS hdiv hi hmany
  let P := n.primeFactors
  change 2 ≤ (bad P S).card at hmany
  change ∀ p ∈ n.primeFactors, ∀ q : ℕ, q.Prime → q  <  p → q ∣ n at hi
  change ∃ m : ℕ, 0  <  m ∧ m  <  n ∧ (bad P S).card ≤ f m
  have hp : ∀ p ∈ P, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors h
  have hS : 0  <  S := by
    by_contra! hz
    have he : S=0 := by omega
    rw [he,Nat.mul_zero] at hRS;omega
  have eN : base P*S=n := hRS
  have hs : S.primeFactors=P := Finset.Subset.antisymm (Nat.primeFactors_mono (hRS ▸ dvd_mul_left S (rad n)) hn.ne') ((Nat.prod_primeFactors_dvd_iff hS.ne').mp hdiv)
  have hinit : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q  <  p → q ∈ P :=
    fun p h q hq hlt => hq.mem_primeFactors (hi p h q hq hlt) hn.ne'
  rw [←eN]
  by_cases hc : P.card ≤ 2
  · exact two_support hp hS hs hinit hmany hc
  by_cases hbig : cutoffValue P ≤ S
  · exact large_cofactor hp hs.subset hbig
  have h : ∃ (Q : Finset ℕ) (T : ℕ), (∀ q ∈ Q, Nat.Prime q) ∧ 0  <  T ∧ T.primeFactors ⊆ Q ∧
    base Q*T  <  base P*S ∧ (smooth P S).card+T.divisors.card ≤ (smooth Q T).card+S.divisors.card := by
    by_cases hm : P.card ≤ 12
    · exact finite P S hp hinit (by omega) hm hS hs (by omega) hmany
    · exact larger P S hp hinit (by omega) hS hs (by omega) hmany
  obtain ⟨Q,T,hQ,hT,hTS,hlt,hcmp⟩ := h
  have h1 := bad_add_tau hS hs.subset
  have h2 := score hQ hT hTS
  exact ⟨base Q*T,Nat.mul_pos (base_pos hQ) hT,hlt,by omega⟩
end OMA.R_oeis_a360589_R1_H1_R1
