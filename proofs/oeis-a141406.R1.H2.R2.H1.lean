import OMAReductions.R_oeis_a141406_R1_H2_R2

-- Credit: @rongou
/- For each interval of possible square roots, certify one earlier integer B and a lower
   bound V for its strict divisor sum. A search over prime factorizations bounds the
   inclusive sum of each square by V. At each node it uses a divisor-count bound
   and a stronger bound obtained by grouping divisors around one prime factor.
   Only the surviving factorizations need an explicit truncated divisor sum. -/
open OMA.S_oeis_a141406

namespace DivBank

theorem square_upper (k : ℕ) (hk : 0<k) :
    2*S2 (k*k) ≤ k*((k*k).divisors.card+1) := by
  let ds := (k*k).divisors
  let low := ds.filter (· ≤ k)
  let strict := low.erase k
  let mate (d : ℕ) := k*k/d
  have kn : k*k≠0 := by positivity
  have center : k∈low := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨by simp,kn⟩,le_rfl⟩
  have data {d : ℕ} (hd : d∈strict) : d∣k*k ∧ d<k := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hd
    obtain ⟨div,le⟩ := Finset.mem_filter.mp mem
    exact ⟨Nat.dvd_of_mem_divisors div,lt_of_le_of_ne le ne⟩
  have high {d : ℕ} (hd : d ∈ strict) : k < mate d := by
    obtain ⟨div,lt⟩ := data hd
    have eq : mate d*d=k*k := Nat.div_mul_cancel div
    by_contra! le
    exact (Nat.mul_lt_mul_of_pos_left lt hk).not_ge (eq ▸ Nat.mul_le_mul_right d le)
  have inj : Set.InjOn mate ↑strict := by
    intro d hd e he eq
    exact (Nat.div_div_self (data hd).1 kn).symm.trans ((congrArg (fun v => k*k/v) eq).trans (Nat.div_div_self (data he).1 kn))
  have sep : Disjoint low (strict.image mate) := by
    apply Finset.disjoint_left.mpr
    rintro d hlo him
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp him
    exact (high he).not_ge (Finset.mem_filter.mp hlo).2
  have sub : low ∪ strict.image mate ⊆ ds := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (data he).1,kn⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint sep,Finset.card_image_of_injOn inj] at count
  have er : strict.card=low.card-1 := Finset.card_erase_of_mem center
  have card : 2*low.card≤ds.card+1 := by omega
  have total : S2 (k*k)≤low.card*k := by
    simp only [S2,Nat.mul_self_le_mul_self_iff]
    exact Finset.sum_le_card_nsmul low id k (fun _ h => (Finset.mem_filter.mp h).2)
  change 2*S2 (k*k) ≤ k*(ds.card+1)
  nlinarith [Nat.mul_le_mul_left k card]

theorem product_certificate (A B : ℕ) (pos : 0<A*B) (cop : A.Coprime B) (xs ys : List ℕ)
    (hx : xs.Nodup) (hy : ys.Nodup) (dx : ∀ a∈xs,a∣A) (dy : ∀ b∈ys,b∣B) :
    (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<A*B then a*b else 0)).sum)).sum ≤ S1 (A*B) := by
  let s := xs.toFinset ×ˢ ys.toFinset
  let val (z : ℕ×ℕ) := z.1*z.2
  let f (n : ℕ) := if n*n<A*B then n else 0
  have factors {z : ℕ×ℕ} (h : z∈s) : z.1∣A ∧ z.2∣B := by
    obtain ⟨a,b⟩ := Finset.mem_product.mp h
    exact ⟨dx _ (List.mem_toFinset.mp a),dy _ (List.mem_toFinset.mp b)⟩
  have fst {z : ℕ×ℕ} (h : z∈s) : (val z).gcd A=z.1 := by
    have eq := (cop.symm.coprime_dvd_left (factors h).2).gcd_mul_right_cancel z.1
    exact eq.trans (Nat.gcd_eq_left (factors h).1)
  have inj : Set.InjOn val ↑s := by
    intro z hz w hw eq
    have same := (fst hz).symm.trans ((congrArg (fun v => v.gcd A) eq).trans (fst hw))
    apply Prod.ext same
    have nz := Nat.pos_of_dvd_of_pos (factors hw).1 (by by_contra! h; simp [show A=0 by omega] at pos)
    change z.1*z.2=w.1*w.2 at eq
    rw [same] at eq
    exact Nat.mul_left_cancel nz eq
  have sub : s.image val ⊆ (A*B).divisors := by
    rintro n hn
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hn
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (factors hz).1 (factors hz).2,pos.ne'⟩
  have lower := Finset.sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image inj,Finset.sum_product] at lower
  simp only [List.sum_toFinset _ hx,List.sum_toFinset _ hy] at lower
  simpa only [S1,Finset.sum_filter,f,val] using lower

end DivBank

open OMA.S_oeis_a141406

namespace DivBank

theorem centered_sum (k : ℕ) (hk : 0<k) :
    2*S2 (k*k) = (∑ d∈(k*k).divisors, min d (k*k/d))+k := by
  let f (d : ℕ) := if d≤k then d else 0
  let ds := (k*k).divisors
  have center : k∈ds := Nat.mem_divisors.mpr ⟨by simp,by positivity⟩
  have cut : S2 (k*k)=∑ d∈ds, f d := by simp only [S2,Nat.mul_self_le_mul_self_iff,Finset.sum_filter,ds,f]
  have symm : (∑ d∈ds, f (k*k/d))=∑ d∈ds,f d := Nat.sum_div_divisors _ _
  have pt {d e : ℕ} (eq : e*d=k*k) :
      f d+f e=min d e+(if d=k then k else 0) := by
    rcases lt_trichotomy d k with small | rfl | big
    · have high : k<e := by
        by_contra! h
        exact (Nat.mul_lt_mul_of_pos_left small hk).not_ge (eq ▸ Nat.mul_le_mul_right d h)
      simp [f,small.le,high.not_ge,small.ne,(small.trans high).le]
    · have he : e=d := Nat.eq_of_mul_eq_mul_right hk eq
      simp [he,f]
    · have short : e<k := by
        by_contra! h
        exact (Nat.mul_lt_mul_of_pos_left big hk).not_ge (eq ▸ Nat.mul_le_mul_right d h)
      simp [f,big.not_ge,short.le,big.ne',min_eq_right (short.trans big).le]
  calc 2*S2 (k*k) = (∑ d∈ds,f d)+(∑ d∈ds,f (k*k/d)) := by rw [cut,symm]; omega
       _ = ∑ d∈ds, (f d+f (k*k/d)) := Finset.sum_add_distrib.symm
       _ = ∑ d∈ds, (min d (k*k/d)+(if d=k then k else 0)) := by
            apply Finset.sum_congr rfl
            intro d h
            exact pt (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors h))
       _ = _ := by rw [Finset.sum_add_distrib]; simp [ds,Finset.sum_ite_eq',center]

private theorem triple_ordered (p m d e : ℕ) (_hp : 0<p) (hd : 0<d) (dm : d ≤ m)
    (eq : d*e=m*m) : (p+1)*d+min (p^2*d) e ≤ (p+2)*m := by
  by_cases small : p*d ≤ m
  · have h := Nat.mul_le_mul_left p small
    nlinarith [min_le_left (p^2*d) e]
  · have above : m≤(p+1)*d := by nlinarith
    have other : (p+1)*d+e ≤ (p+2)*m := by
      apply Nat.le_of_mul_le_mul_right (c:=d) _ hd
      zify at dm above eq ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr dm) (sub_nonneg.mpr above)]
    exact (Nat.add_le_add_left (min_le_right _ _) _).trans other

private theorem triple_sum (p m d e : ℕ) (hp : 0<p) (hm : 0 < m) (eq : d*e=m*m) :
    min d (p^2*e) + p*min d e + min (p^2*d) e ≤ (p+2)*m := by
  have pos : 0<d*e := eq ▸ Nat.mul_pos hm hm
  have pd : d≤p^2*d := Nat.le_mul_of_pos_left _ (by positivity)
  have pe : e≤p^2*e := Nat.le_mul_of_pos_left _ (by positivity)
  rcases le_total d e with h|h
  · have dm := Nat.mul_self_le_mul_self_iff.mp ((Nat.mul_le_mul_left d h).trans_eq eq)
    rw [min_eq_left h,min_eq_left (h.trans pe)]
    simpa [Nat.add_mul,add_comm,add_left_comm,add_assoc] using triple_ordered p m d e hp (Nat.pos_of_mul_pos_right pos) dm eq
  · have em := Nat.mul_self_le_mul_self_iff.mp ((Nat.mul_le_mul_right e h).trans_eq eq)
    rw [min_eq_right h,min_eq_right (h.trans pd),min_comm d (p^2*e)]
    simpa [Nat.add_mul,add_comm,add_left_comm,add_assoc] using triple_ordered p m e d hp (Nat.pos_of_mul_pos_left pos) em ((Nat.mul_comm e d).trans eq)

theorem prime_upper (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    2*S2 ((p*m)*(p*m)) ≤ p*m+(p+2)*m*(m*m).divisors.card := by
  let k := p*m
  let weight (x : ℕ) := min x (k*k/x)
  have kk : k*k=(m*m)*p^2 := by dsimp [k]; ring
  have all : (∑ x∈(k*k).divisors,weight x) ≤ ∑ d∈(m*m).divisors,∑ j∈(p^2).divisors, weight (d*j) := by
    rw [kk,Nat.divisors_mul,Finset.mul_def,← Finset.sum_product (m*m).divisors (p^2).divisors (fun z => weight (z.1*z.2))]
    apply Finset.sum_image_le_of_nonneg
    intros; exact Nat.zero_le _
  have row {d : ℕ} (hd : d∈(m*m).divisors) :
      (∑ j∈(p^2).divisors,weight (d*j)) ≤ (p+2)*m := by
    let e := m*m/d
    have de : d*e=m*m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have dpos := Nat.pos_of_mem_divisors hd
    have val₁ : k*k/d=p^2*e := Nat.div_eq_of_eq_mul_right dpos (by rw [kk,←de]; ring)
    have val₂ : k*k/(d*p)=p*e := Nat.div_eq_of_eq_mul_right (Nat.mul_pos dpos hp.pos) (by rw [kk,←de]; ring)
    have val₃ : k*k/(d*p^2)=e := Nat.div_eq_of_eq_mul_right (Nat.mul_pos dpos (pow_pos hp.pos 2)) (by rw [kk,←de]; ring)
    have big : p<p^2 := by nlinarith [hp.two_le]
    have e₁ : p^2 ∉ ({p,1} : Finset ℕ) := by simp [big.ne',hp.ne_one]
    have e₂ : p ∉ ({1} : Finset ℕ) := by simp [hp.ne_one]
    rw [hp.divisors_sq,Finset.sum_insert e₁,Finset.sum_insert e₂,Finset.sum_singleton]
    simp only [weight,mul_one,val₁,val₂,val₃]
    rw [Nat.mul_comm d p,Nat.mul_comm d (p^2),Nat.mul_min_mul_left]
    simpa only [add_comm,add_left_comm,add_assoc] using triple_sum p m d e hp.pos hm de
  have lower := Finset.sum_le_card_nsmul (m*m).divisors (fun d => ∑ j∈(p^2).divisors,weight (d*j)) ((p+2)*m) (fun _ hd => row hd)
  have both := all.trans lower
  rw [centered_sum (p*m) (Nat.mul_pos hp.pos hm)]
  change (∑ x∈(k*k).divisors, weight x)+p*m ≤ _
  change (∑ x∈(k*k).divisors,weight x) ≤ (m*m).divisors.card*((p+2)*m) at both
  rw [Nat.mul_comm (m*m).divisors.card ((p+2)*m)] at both
  omega

end DivBank

open OMA.S_oeis_a141406

namespace DivBank

theorem card_prod (a b : ℕ) :
    (a*b).divisors.card ≤ a.divisors.card*b.divisors.card := by
  rw [Nat.divisors_mul,Finset.mul_def,← Finset.card_product]
  exact Finset.card_image_le

theorem prime_power_card {p : ℕ} (h : p.Prime) (n : ℕ) :
    (p^n).divisors.card=n+1 := by simp [Nat.divisors_prime_pow h]

theorem product_upper (ps : List ℕ) (primes : ∀ p∈ps, p.Prime) :
    (ps.prod*ps.prod).divisors.card ≤ 3^ps.length := by
  induction ps with
  | nil => simp
  | cons p xs ih =>
    have hp := primes p (by simp)
    have tail := ih (fun x h => primes x (by simp [h]))
    simp only [List.prod_cons,List.length_cons,pow_succ]
    rw [show p*xs.prod*(p*xs.prod)=p^2*(xs.prod*xs.prod) by ring]
    exact (card_prod _ _).trans (by rw [prime_power_card hp]; nlinarith)

end DivBank

open OMA.S_oeis_a141406
namespace FiniteDivisors

def factVal : List (ℕ×ℕ) → ℕ
  | [] => 1
  | (p,e)::xs => p^e*factVal xs

def exactSum (cap : ℕ) : List (ℕ×ℕ) → ℕ → ℕ
  | [], t => if t≤cap then t else 0
  | (p,e)::xs,t => if t≤cap then
      ((List.range (2*e+1)).map (fun j => exactSum cap xs (t*p^j))).sum else 0

theorem exact_upper (cap : ℕ) (fs : List (ℕ×ℕ)) (pr : ∀ z∈fs, z.1.Prime) (t : ℕ) :
    (∑ d∈(factVal fs*factVal fs).divisors, if t*d≤cap then t*d else 0) ≤ exactSum cap fs t := by
  induction fs generalizing t with
  | nil => simp [factVal,exactSum]
  | cons z xs ih =>
    obtain ⟨p,e⟩ := z
    have hp : p.Prime := pr (p,e) (by simp)
    have hxs : ∀ v∈xs, v.1.Prime := fun v h => pr v (by simp [h])
    by_cases tooBig : cap<t
    · rw [exactSum,if_neg tooBig.not_ge]
      apply Nat.le_zero.mpr
      apply Finset.sum_eq_zero
      intro d hd
      have dt := Nat.le_mul_of_pos_right t (Nat.pos_of_mem_divisors hd)
      simp only [if_neg (by omega : ¬t*d≤cap)]
    · have num : factVal ((p,e)::xs)*factVal ((p,e)::xs)=p^(2*e)*(factVal xs*factVal xs) := by
        simp only [factVal]; rw [two_mul,pow_add]; ring
      rw [num,Nat.divisors_mul,Finset.mul_def,exactSum,if_pos (by omega : t≤cap)]
      let w (d : ℕ) := if t*d≤cap then t*d else 0
      have first := Finset.sum_image_le_of_nonneg (s:= (p^(2*e)).divisors ×ˢ (factVal xs*factVal xs).divisors)
        (g:=fun z : ℕ×ℕ => z.1*z.2) (f:=w) (fun _ _ => Nat.zero_le _)
      apply first.trans
      rw [Finset.sum_product,Nat.sum_divisors_prime_pow hp]
      rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
      apply Finset.sum_le_sum
      intro j _
      simpa only [w,Nat.mul_assoc] using ih hxs (t*p^j)

def gate (hi V i a T : ℕ) : Bool :=
  let maxK := hi/a*a
  let levels := Nat.log i (hi/a)
  decide (hi<a*i ∨ maxK*(T*3^levels+1)≤2*V ∨
    maxK*(i+(i+2)*(T*3^(levels-1)))≤2*V*i)

def leaf (lo V a T p e : ℕ) (fs : List (ℕ×ℕ)) : Bool :=
  let k := a*p^e
  decide (k<lo ∨ k*(T*(2*e+1)+1)≤2*V ∨
    k+(p+2)*(a*p^(e-1))*(T*(2*e-1))≤2*V ∨ exactSum k ((p,e)::fs) 1≤V)

def scan (lo hi V : ℕ) : ℕ → ℕ → ℕ → ℕ → List (ℕ×ℕ) → Bool
  | 0,i,a,T,_ => gate hi V i a T
  | n+1,i,a,T,fs => gate hi V i a T ||
      (scan lo hi V n (i+1) a T fs &&
       (!decide i.Prime || (List.range (Nat.log i (hi/a))).all (fun j =>
         let e := j+1
         leaf lo V a T i e fs && scan lo hi V n (i+1) (a*i^e) (T*(2*e+1)) ((i,e)::fs))))

end FiniteDivisors

open OMA.S_oeis_a141406 DivBank
namespace FiniteDivisors

theorem extend_count (a T p e : ℕ) (card : (a*a).divisors.card ≤ T) (prime : p.Prime) :
    ((a*p^e)*(a*p^e)).divisors.card ≤ T*(2*e+1) := by
  rw [show a*p^e*(a*p^e)=(a*a)*p^(2*e) by rw [two_mul,pow_add]; ring]
  exact (card_prod _ _).trans (by rw [prime_power_card prime]; exact Nat.mul_le_mul_right _ card)

theorem leaf_sound (lo V a T p e : ℕ) (fs : List (ℕ×ℕ))
    (ha : 0<a) (card : (a*a).divisors.card ≤ T) (eq : factVal fs=a)
    (good : ∀ z∈fs,z.1.Prime) (pr : p.Prime) (ep : 0<e) (low : lo ≤ a*p^e)
    (valid : leaf lo V a T p e fs=true) : S2 ((a*p^e)*(a*p^e)) ≤ V := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  change decide _=true at valid
  rcases of_decide_eq_true valid with off|simple|clip|full
  · omega
  · have both := square_upper (a*p^(j+1)) (Nat.mul_pos ha (pow_pos pr.pos _))
    have bound := Nat.mul_le_mul_left (a*p^(j+1)) (Nat.add_le_add_right (extend_count a T p (j+1) card pr) 1)
    have done_ : 2*S2 ((a*p^(j+1))*(a*p^(j+1))) ≤ 2*V := both.trans (bound.trans simple)
    exact Nat.le_of_mul_le_mul_left done_ (by decide)
  · have eq' : p*(a*p^j)=a*p^(j+1) := by rw [pow_succ]; ring
    have pp := prime_upper p (a*p^j) pr (Nat.mul_pos ha (pow_pos pr.pos _))
    have upper := Nat.mul_le_mul_left ((p+2)*(a*p^j)) (extend_count a T p j card pr)
    rw [eq'] at pp
    simp only [Nat.succ_sub_one] at clip
    rw [show 2*(j+1)-1=2*j+1 by omega] at clip
    have done_ : 2*S2 ((a*p^(j+1))*(a*p^(j+1))) ≤ 2*V := pp.trans ((Nat.add_le_add_left upper _).trans clip)
    exact Nat.le_of_mul_le_mul_left done_ (by decide)
  · have eq' : factVal ((p,j+1)::fs)=a*p^(j+1) := by simp [factVal,eq,Nat.mul_comm]
    have num := exact_upper (a*p^(j+1)) ((p,j+1)::fs) (fun z h => by
      rcases List.mem_cons.mp h with rfl|h
      · exact pr
      · exact good z h) 1
    rw [eq'] at num
    apply le_trans _ full
    simpa only [S2,Nat.mul_self_le_mul_self_iff,Finset.sum_filter,one_mul] using num

private theorem prod_lower (ps : List ℕ) (i : ℕ) (h : ∀ p∈ps, i ≤ p) : i^ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p xs ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ]
    exact (Nat.mul_le_mul (ih (fun t ht => h t (by simp [ht]))) (h p (by simp))).trans_eq (Nat.mul_comm _ _)

private theorem slope_bound (q i m D K V : ℕ) (hp : q.Prime) (hm : 0 < m) (ip : 0 < i)
    (iq : i ≤ q) (count : (m*m).divisors.card ≤ D) (size : q*m ≤ K)
    (cap : K*(i+(i+2)*D) ≤ 2*V*i) : S2 ((q*m)*(q*m)) ≤ V := by
  have natural : i*(q+(q+2)*(m*m).divisors.card) ≤ q*(i+(i+2)*D) := by
    nlinarith [Nat.mul_le_mul_left (i*(q+2)) count,Nat.mul_le_mul_right (2*D) iq]
  have upper := prime_upper q m hp hm
  have scaled : 2*S2 ((q*m)*(q*m))*i ≤ 2*V*i := calc
    _ ≤ (q*m+(q+2)*m*(m*m).divisors.card)*i := Nat.mul_le_mul_right i upper
    _ = m*(i*(q+(q+2)*(m*m).divisors.card)) := by ring
    _ ≤ m*(q*(i+(i+2)*D)) := Nat.mul_le_mul_left m natural
    _ = (q*m)*(i+(i+2)*D) := by ring
    _ ≤ K*(i+(i+2)*D) := Nat.mul_le_mul_right _ size
    _ ≤ _ := cap
  have := Nat.le_of_mul_le_mul_right scaled ip
  omega

theorem gate_sound (hi V i a T r : ℕ) (ha : 0<a) (ii : 1 < i)
    (rr : 1<r) (size : a*r ≤ hi) (count : (a*a).divisors.card ≤ T)
    (rough : ∀ p, p.Prime → p∣r → i ≤ p) (valid : gate hi V i a T=true) :
    S2 ((a*r)*(a*r)) ≤ V := by
  obtain ⟨q,hq,dvd⟩ := Nat.exists_prime_and_dvd rr.ne'
  let s := r/q
  let xs := s.primeFactorsList
  have qs : q*s=r := Nat.mul_div_cancel' dvd
  have spos : 0<s := Nat.pos_of_mul_pos_left (qs ▸ (by omega : 0<r))
  have xf : xs.prod=s := Nat.prod_primeFactorsList spos.ne'
  have prime : ∀ p∈xs,p.Prime := fun _ h => Nat.prime_of_mem_primeFactorsList h
  have low := rough q hq dvd
  have ix : i^xs.length ≤ s := (prod_lower xs i (fun p h => rough p (prime _ h)
    ((Nat.dvd_of_mem_primeFactorsList h).trans (Nat.div_dvd_of_dvd dvd)))).trans_eq xf
  have n_le : r ≤ hi/a := (Nat.le_div_iff_mul_le ha).2 (by simpa only [Nat.mul_comm] using size)
  have level : xs.length+1 ≤ Nat.log i (hi/a) := Nat.le_log_of_pow_le ii <| calc
    i^(xs.length+1) = i*i^xs.length := by rw [pow_succ,Nat.mul_comm]
    _ ≤ q*s := Nat.mul_le_mul low ix
    _ ≤ hi/a := qs ▸ n_le
  have K : a*r ≤ hi/a*a := by simpa only [Nat.mul_comm a] using Nat.mul_le_mul_right a n_le
  have countS : (s*s).divisors.card ≤ 3^xs.length := by simpa only [xf] using product_upper xs prime
  have countAS : ((a*s)*(a*s)).divisors.card ≤ T*3^(Nat.log i (hi/a)-1) := by
    rw [show a*s*(a*s)=(a*a)*(s*s) by ring]
    exact (card_prod _ _).trans (Nat.mul_le_mul count (countS.trans (Nat.pow_le_pow_right (by decide) (by omega))))
  have iden : q*(a*s)=a*r := by rw [←qs]; ring
  have countR : (r*r).divisors.card ≤ 3^(Nat.log i (hi/a)) := by
    have upper := product_upper (q::xs) (fun p hp => by rcases List.mem_cons.mp hp with rfl|h; exact hq; exact prime p h)
    simpa only [List.prod_cons,xf,qs,List.length_cons] using (upper.trans (Nat.pow_le_pow_right (by decide) level))
  change decide _=true at valid
  rcases of_decide_eq_true valid with off|total|clip
  · nlinarith [Nat.mul_le_mul_left a (low.trans (Nat.le_of_dvd (by omega) dvd))]
  · have all : ((a*r)*(a*r)).divisors.card ≤ T*3^(Nat.log i (hi/a)) := by
      rw [show a*r*(a*r)=(a*a)*(r*r) by ring]
      exact (card_prod _ _).trans (Nat.mul_le_mul count countR)
    have up := square_upper (a*r) (Nat.mul_pos ha (by omega))
    have byK := Nat.mul_le_mul K (Nat.add_le_add_right all 1)
    omega
  · rw [←iden]
    exact slope_bound q i (a*s) _ _ V hq (Nat.mul_pos ha spos) (by omega) low countAS (iden ▸ K) clip

end FiniteDivisors

open OMA.S_oeis_a141406 DivBank
namespace FiniteDivisors

theorem scan_sound (lo hi V n i a T : ℕ) (fs : List (ℕ×ℕ)) (r : ℕ)
    (ii : 1 < i) (ha : 0 < a) (rr : 1 < r) (low : lo ≤ a*r) (high : a*r ≤ hi)
    (rough : ∀ q, q.Prime → q∣r → i ≤ q) (primes : ∀ z∈fs, z.1.Prime)
    (eq : factVal fs=a) (card : (a*a).divisors.card ≤ T)
    (valid : scan lo hi V n i a T fs=true) : S2 ((a*r)*(a*r)) ≤ V := by
  induction n generalizing i a T fs r with
  | zero => exact gate_sound hi V i a T r ha ii rr high card rough valid
  | succ n ih =>
    rw [scan,Bool.or_eq_true,Bool.and_eq_true] at valid
    rcases valid with stop|⟨skip,split⟩
    · exact gate_sound hi V i a T r ha ii rr high card rough stop
    by_cases hit : i.Prime ∧ i∣r
    · obtain ⟨prime,dvd⟩ := hit
      let e := r.factorization i
      let s := r/i^e
      have posr : r≠0 := by omega
      have ep : 0 < e := prime.factorization_pos_of_dvd posr dvd
      have sp : 0 < s := Nat.ordCompl_pos i posr
      have ord : i^e*s=r := Nat.ordProj_mul_ordCompl_eq_self r i
      have total : a*i^e*s=a*r := by rw [Nat.mul_assoc,ord]
      have n_le : r ≤ hi/a := (Nat.le_div_iff_mul_le ha).2 (by simpa only [Nat.mul_comm] using high)
      have cap : e ≤ Nat.log i (hi/a) := Nat.le_log_of_pow_le ii ((Nat.ordProj_le i posr).trans n_le)
      have children := split
      simp only [prime,decide_true,Bool.not_true,Bool.false_or,List.all_eq_true] at children
      have child := children (e-1) (List.mem_range.mpr (by omega))
      simp only [Nat.sub_add_cancel ep,Bool.and_eq_true] at child
      by_cases one : s=1
      · have same : a*r=a*i^e := by simpa [one] using total.symm
        rw [same] at low ⊢
        exact leaf_sound lo V a T i e fs ha card eq primes prime ep low child.1
      · have nextRough : ∀ q, q.Prime → q∣s → i+1 ≤ q := by
          intro q hq hdiv
          have le := rough q hq (hdiv.trans (Nat.ordCompl_dvd r i))
          have ne : q≠i := by
            intro he
            subst q
            exact Nat.not_dvd_ordCompl prime posr hdiv
          omega
        rw [←total] at low high ⊢
        apply ih (i+1) (a*i^e) (T*(2*e+1)) ((i,e)::fs) s (by omega) (Nat.mul_pos ha (pow_pos prime.pos _)) (by omega) low high nextRough
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|h
          · exact prime
          · exact primes z h
        · simp only [factVal,eq,Nat.mul_comm]
        · exact extend_count a T i e card prime
        · exact child.2
    · apply ih (i+1) a T fs r (by omega) ha rr low high _ primes eq card skip
      intro q hq hdiv
      have le := rough q hq hdiv
      have ne : q≠i := by rintro rfl; exact hit ⟨hq,hdiv⟩
      omega

theorem band_sound (lo hi B V : ℕ) (pos : 0<B) (earlier : B<lo*lo) (value : V ≤ S1 B)
    (checked : scan lo hi V 220 2 1 1 []=true) (k : ℕ) (hk : 1<k) (low : lo ≤ k) (high : k ≤ hi) :
    ∃ t : ℕ, 1 ≤ t ∧ t<k*k ∧ S2 (k*k) ≤ S1 t := by
  refine ⟨B,pos,earlier.trans_le (Nat.mul_self_le_mul_self low),?_⟩
  have upper := scan_sound lo hi V 220 2 1 1 [] k (by decide) (by decide) hk (by simpa using low) (by simpa using high)
    (fun _ hp _ => hp.two_le) (by simp) rfl (by simp) checked
  simpa only [one_mul] using upper.trans value

end FiniteDivisors

namespace FiniteDivisors
open OMA.S_oeis_a141406 DivBank

private def Covered (lo hi : ℕ) := ∀ k : ℕ, lo ≤ k → k ≤ hi →
  ∃ t : ℕ, 1 ≤ t ∧ t < k*k ∧ S2 (k*k) ≤ S1 t

private theorem join_intervals (lo cut hi : ℕ) (left : Covered lo cut)
    (right : Covered (cut+1) hi) : Covered lo hi := by
  intro k low high
  by_cases h : k ≤ cut
  · exact left k low h
  · exact right k (by omega) high

private theorem checked_interval (lo hi B V : ℕ) (start : 2 ≤ lo) (pos : 0<B)
    (early : B<lo*lo) (lower : V≤S1 B) (verified : scan lo hi V 220 2 1 1 []=true) : Covered lo hi := by
  intro k low high
  exact band_sound lo hi B V pos early lower verified k (start.trans low) low high

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_3780 : 504 ≤ S1 3780 := by
  let xs : List ℕ := [
    1, 3, 5, 9, 15, 27, 45, 135]
  let ys : List ℕ := [
    1, 2, 4, 7, 14, 28]
  have proof := product_certificate 135 28 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<135*28 then a*b else 0)).sum)).sum = 504 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_6720 : 753 ≤ S1 6720 := by
  let xs : List ℕ := [
    1, 2, 4, 8, 16, 32, 64]
  let ys : List ℕ := [
    1, 3, 5, 7, 15, 21, 35, 105]
  have proof := product_certificate 64 105 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<64*105 then a*b else 0)).sum)).sum = 753 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_13860 : 1352 ≤ S1 13860 := by
  let xs : List ℕ := [
    1, 2, 3, 4, 6, 9, 12, 18, 36]
  let ys : List ℕ := [
    1, 5, 7, 11, 35, 55, 77, 385]
  have proof := product_certificate 36 385 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<36*385 then a*b else 0)).sum)).sum = 1352 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_27720 : 2477 ≤ S1 27720 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315]
  let ys : List ℕ := [
    1, 2, 4, 8, 11, 22, 44, 88]
  have proof := product_certificate 315 88 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<315*88 then a*b else 0)).sum)).sum = 2477 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_43680 : 3013 ≤ S1 43680 := by
  let xs : List ℕ := [
    1, 2, 4, 7, 8, 14, 16, 28, 32, 56, 112, 224]
  let ys : List ℕ := [
    1, 3, 5, 13, 15, 39, 65, 195]
  have proof := product_certificate 224 195 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<224*195 then a*b else 0)).sum)).sum = 3013 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_98280 : 5837 ≤ S1 98280 := by
  let xs : List ℕ := [
    1, 2, 4, 5, 7, 8, 10, 14, 20, 28, 35, 40,
    56, 70, 140, 280]
  let ys : List ℕ := [
    1, 3, 9, 13, 27, 39, 117, 351]
  have proof := product_certificate 280 351 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<280*351 then a*b else 0)).sum)).sum = 5837 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_166320 : 9400 ≤ S1 166320 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 15, 21, 27, 35, 45, 63, 105,
    135, 189, 315, 945]
  let ys : List ℕ := [
    1, 2, 4, 8, 11, 16, 22, 44, 88, 176]
  have proof := product_certificate 945 176 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<945*176 then a*b else 0)).sum)).sum = 9400 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_393120 : 16529 ≤ S1 393120 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 15, 21, 27, 35, 45, 63, 105,
    135, 189, 315, 945]
  let ys : List ℕ := [
    1, 2, 4, 8, 13, 16, 26, 32, 52, 104, 208, 416]
  have proof := product_certificate 945 416 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<945*416 then a*b else 0)).sum)).sum = 16529 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_665280 : 24620 ≤ S1 665280 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 15, 21, 27, 35, 45, 63, 105,
    135, 189, 315, 945]
  let ys : List ℕ := [
    1, 2, 4, 8, 11, 16, 22, 32, 44, 64, 88, 176,
    352, 704]
  have proof := product_certificate 945 704 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<945*704 then a*b else 0)).sum)).sum = 24620 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_1441440 : 45819 ≤ S1 1441440 := by
  let xs : List ℕ := [
    1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 32,
    36, 48, 72, 96, 144, 288]
  let ys : List ℕ := [
    1, 5, 7, 11, 13, 35, 55, 65, 77, 91, 143, 385,
    455, 715, 1001, 5005]
  have proof := product_certificate 288 5005 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<288*5005 then a*b else 0)).sum)).sum = 45819 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_2162160 : 61325 ≤ S1 2162160 := by
  let xs : List ℕ := [
    1, 3, 5, 9, 11, 15, 27, 33, 45, 55, 99, 135,
    165, 297, 495, 1485]
  let ys : List ℕ := [
    1, 2, 4, 7, 8, 13, 14, 16, 26, 28, 52, 56,
    91, 104, 112, 182, 208, 364, 728, 1456]
  have proof := product_certificate 1485 1456 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<1485*1456 then a*b else 0)).sum)).sum = 61325 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_5266800 : 101572 ≤ S1 5266800 := by
  let xs : List ℕ := [
    1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99,
    165, 225, 275, 495, 825, 2475]
  let ys : List ℕ := [
    1, 2, 4, 7, 8, 14, 16, 19, 28, 38, 56, 76,
    112, 133, 152, 266, 304, 532, 1064, 2128]
  have proof := product_certificate 2475 2128 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<2475*2128 then a*b else 0)).sum)).sum = 101572 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_7207200 : 144429 ≤ S1 7207200 := by
  let xs : List ℕ := [
    1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99,
    165, 225, 275, 495, 825, 2475]
  let ys : List ℕ := [
    1, 2, 4, 7, 8, 13, 14, 16, 26, 28, 32, 52,
    56, 91, 104, 112, 182, 208, 224, 364, 416, 728, 1456, 2912]
  have proof := product_certificate 2475 2912 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<2475*2912 then a*b else 0)).sum)).sum = 144429 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_10810800 : 193948 ≤ S1 10810800 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 15, 21, 25, 27, 35, 45, 63,
    75, 105, 135, 175, 189, 225, 315, 525, 675, 945, 1575, 4725]
  let ys : List ℕ := [
    1, 2, 4, 8, 11, 13, 16, 22, 26, 44, 52, 88,
    104, 143, 176, 208, 286, 572, 1144, 2288]
  have proof := product_certificate 4725 2288 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<4725*2288 then a*b else 0)).sum)).sum = 193948 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_20540520 : 273632 ≤ S1 20540520 := by
  let xs : List ℕ := [
    1, 5, 7, 11, 13, 35, 55, 65, 77, 91, 143, 385,
    455, 715, 1001, 5005]
  let ys : List ℕ := [
    1, 2, 3, 4, 6, 8, 9, 12, 18, 19, 24, 27,
    36, 38, 54, 57, 72, 76, 108, 114, 152, 171, 216, 228,
    342, 456, 513, 684, 1026, 1368, 2052, 4104]
  have proof := product_certificate 5005 4104 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<5005*4104 then a*b else 0)).sum)).sum = 273632 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_31600800 : 380117 ≤ S1 31600800 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 15, 21, 25, 27, 35, 45, 63,
    75, 105, 135, 175, 189, 225, 315, 525, 675, 945, 1575, 4725]
  let ys : List ℕ := [
    1, 2, 4, 8, 11, 16, 19, 22, 32, 38, 44, 76,
    88, 152, 176, 209, 304, 352, 418, 608, 836, 1672, 3344, 6688]
  have proof := product_certificate 4725 6688 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<4725*6688 then a*b else 0)).sum)).sum = 380117 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_43243200 : 518686 ≤ S1 43243200 := by
  let xs : List ℕ := [
    1, 3, 5, 9, 11, 15, 25, 27, 33, 45, 55, 75,
    99, 135, 165, 225, 275, 297, 495, 675, 825, 1485, 2475, 7425]
  let ys : List ℕ := [
    1, 2, 4, 7, 8, 13, 14, 16, 26, 28, 32, 52,
    56, 64, 91, 104, 112, 182, 208, 224, 364, 416, 448, 728,
    832, 1456, 2912, 5824]
  have proof := product_certificate 7425 5824 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<7425*5824 then a*b else 0)).sum)).sum = 518686 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_82162080 : 793434 ≤ S1 82162080 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 11, 15, 21, 27, 33, 35, 45,
    55, 63, 77, 99, 105, 135, 165, 189, 231, 297, 315, 385,
    495, 693, 945, 1155, 1485, 2079, 3465, 10395]
  let ys : List ℕ := [
    1, 2, 4, 8, 13, 16, 19, 26, 32, 38, 52, 76,
    104, 152, 208, 247, 304, 416, 494, 608, 988, 1976, 3952, 7904]
  have proof := product_certificate 10395 7904 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<10395*7904 then a*b else 0)).sum)).sum = 793434 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_122522400 : 1081317 ≤ S1 122522400 := by
  let xs : List ℕ := [
    1, 2, 4, 5, 8, 10, 13, 16, 20, 25, 26, 32,
    40, 50, 52, 65, 80, 100, 104, 130, 160, 200, 208, 260,
    325, 400, 416, 520, 650, 800, 1040, 1300, 2080, 2600, 5200, 10400]
  let ys : List ℕ := [
    1, 3, 7, 9, 11, 17, 21, 33, 51, 63, 77, 99,
    119, 153, 187, 231, 357, 561, 693, 1071, 1309, 1683, 3927, 11781]
  have proof := product_certificate 10400 11781 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<10400*11781 then a*b else 0)).sum)).sum = 1081317 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_183783600 : 1455286 ≤ S1 183783600 := by
  let xs : List ℕ := [
    1, 3, 7, 9, 11, 13, 21, 27, 33, 39, 63, 77,
    91, 99, 117, 143, 189, 231, 273, 297, 351, 429, 693, 819,
    1001, 1287, 2079, 2457, 3003, 3861, 9009, 27027]
  let ys : List ℕ := [
    1, 2, 4, 5, 8, 10, 16, 17, 20, 25, 34, 40,
    50, 68, 80, 85, 100, 136, 170, 200, 272, 340, 400, 425,
    680, 850, 1360, 1700, 3400, 6800]
  have proof := product_certificate 27027 6800 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<27027*6800 then a*b else 0)).sum)).sum = 1455286 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_294053760 : 1928388 ≤ S1 294053760 := by
  let xs : List ℕ := [
    1, 2, 4, 8, 11, 13, 16, 22, 26, 32, 44, 52,
    64, 88, 104, 128, 143, 176, 208, 286, 352, 416, 572, 704,
    832, 1144, 1408, 1664, 2288, 4576, 9152, 18304]
  let ys : List ℕ := [
    1, 3, 5, 7, 9, 15, 17, 21, 27, 35, 45, 51,
    63, 85, 105, 119, 135, 153, 189, 255, 315, 357, 459, 595,
    765, 945, 1071, 1785, 2295, 3213, 5355, 16065]
  have proof := product_certificate 18304 16065 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<18304*16065 then a*b else 0)).sum)).sum = 1928388 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_465585120 : 2701364 ≤ S1 465585120 := by
  let xs : List ℕ := [
    1, 5, 7, 11, 13, 17, 35, 55, 65, 77, 85, 91,
    119, 143, 187, 221, 385, 455, 595, 715, 935, 1001, 1105, 1309,
    1547, 2431, 5005, 6545, 7735, 12155, 17017, 85085]
  let ys : List ℕ := [
    1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 19, 24,
    32, 36, 38, 48, 57, 72, 76, 96, 114, 144, 152, 171,
    228, 288, 304, 342, 456, 608, 684, 912, 1368, 1824, 2736, 5472]
  have proof := product_certificate 85085 5472 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<85085*5472 then a*b else 0)).sum)).sum = 2701364 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_698377680 : 3635208 ≤ S1 698377680 := by
  let xs : List ℕ := [
    1, 3, 7, 9, 11, 13, 21, 27, 33, 39, 63, 77,
    91, 99, 117, 143, 189, 231, 273, 297, 351, 429, 693, 819,
    1001, 1287, 2079, 2457, 3003, 3861, 9009, 27027]
  let ys : List ℕ := [
    1, 2, 4, 5, 8, 10, 16, 17, 19, 20, 34, 38,
    40, 68, 76, 80, 85, 95, 136, 152, 170, 190, 272, 304,
    323, 340, 380, 646, 680, 760, 1292, 1360, 1520, 1615, 2584, 3230,
    5168, 6460, 12920, 25840]
  have proof := product_certificate 27027 25840 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<27027*25840 then a*b else 0)).sum)).sum = 3635208 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_1029188160 : 4561138 ≤ S1 1029188160 := by
  let xs : List ℕ := [
    1, 2, 4, 7, 8, 11, 14, 16, 22, 28, 32, 44,
    49, 56, 64, 77, 88, 98, 112, 154, 176, 196, 224, 308,
    352, 392, 448, 539, 616, 704, 784, 1078, 1232, 1568, 2156, 2464,
    3136, 4312, 4928, 8624, 17248, 34496]
  let ys : List ℕ := [
    1, 3, 5, 9, 13, 15, 17, 27, 39, 45, 51, 65,
    85, 117, 135, 153, 195, 221, 255, 351, 459, 585, 663, 765,
    1105, 1755, 1989, 2295, 3315, 5967, 9945, 29835]
  have proof := product_certificate 34496 29835 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<34496*29835 then a*b else 0)).sum)).sum = 4561138 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_1286485200 : 5443382 ≤ S1 1286485200 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 15, 21, 25, 27, 35, 45, 49,
    63, 75, 105, 135, 147, 175, 189, 225, 245, 315, 441, 525,
    675, 735, 945, 1225, 1323, 1575, 2205, 3675, 4725, 6615, 11025, 33075]
  let ys : List ℕ := [
    1, 2, 4, 8, 11, 13, 16, 17, 22, 26, 34, 44,
    52, 68, 88, 104, 136, 143, 176, 187, 208, 221, 272, 286,
    374, 442, 572, 748, 884, 1144, 1496, 1768, 2288, 2431, 2992, 3536,
    4862, 9724, 19448, 38896]
  have proof := product_certificate 33075 38896 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<33075*38896 then a*b else 0)).sum)).sum = 5443382 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_1643241600 : 6524970 ≤ S1 1643241600 := by
  let xs : List ℕ := [
    1, 2, 4, 5, 8, 10, 13, 16, 20, 25, 26, 32,
    40, 50, 52, 64, 65, 80, 100, 104, 128, 130, 160, 200,
    208, 260, 320, 325, 400, 416, 520, 640, 650, 800, 832, 1040,
    1300, 1600, 1664, 2080, 2600, 3200, 4160, 5200, 8320, 10400, 20800, 41600]
  let ys : List ℕ := [
    1, 3, 7, 9, 11, 19, 21, 27, 33, 57, 63, 77,
    99, 133, 171, 189, 209, 231, 297, 399, 513, 627, 693, 1197,
    1463, 1881, 2079, 3591, 4389, 5643, 13167, 39501]
  have proof := product_certificate 41600 39501 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<41600*39501 then a*b else 0)).sum)).sum = 6524970 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_2572970400 : 9088010 ≤ S1 2572970400 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 15, 21, 25, 27, 35, 45, 49,
    63, 75, 105, 135, 147, 175, 189, 225, 245, 315, 441, 525,
    675, 735, 945, 1225, 1323, 1575, 2205, 3675, 4725, 6615, 11025, 33075]
  let ys : List ℕ := [
    1, 2, 4, 8, 11, 13, 16, 17, 22, 26, 32, 34,
    44, 52, 68, 88, 104, 136, 143, 176, 187, 208, 221, 272,
    286, 352, 374, 416, 442, 544, 572, 748, 884, 1144, 1496, 1768,
    2288, 2431, 2992, 3536, 4576, 4862, 5984, 7072, 9724, 19448, 38896, 77792]
  have proof := product_certificate 33075 77792 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<33075*77792 then a*b else 0)).sum)).sum = 9088010 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_4227022800 : 12758540 ≤ S1 4227022800 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 13, 15, 21, 25, 27, 35, 39,
    45, 63, 65, 75, 91, 105, 117, 135, 175, 189, 195, 225,
    273, 315, 325, 351, 455, 525, 585, 675, 819, 945, 975, 1365,
    1575, 1755, 2275, 2457, 2925, 4095, 4725, 6825, 8775, 12285, 20475, 61425]
  let ys : List ℕ := [
    1, 2, 4, 8, 11, 16, 17, 22, 23, 34, 44, 46,
    68, 88, 92, 136, 176, 184, 187, 253, 272, 368, 374, 391,
    506, 748, 782, 1012, 1496, 1564, 2024, 2992, 3128, 4048, 4301, 6256,
    8602, 17204, 34408, 68816]
  have proof := product_certificate 61425 68816 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<61425*68816 then a*b else 0)).sum)).sum = 12758540 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_5145940800 : 14721294 ≤ S1 5145940800 := by
  let xs : List ℕ := [
    1, 3, 5, 9, 11, 13, 15, 25, 27, 33, 39, 45,
    55, 65, 75, 99, 117, 135, 143, 165, 195, 225, 275, 297,
    325, 351, 429, 495, 585, 675, 715, 825, 975, 1287, 1485, 1755,
    2145, 2475, 2925, 3575, 3861, 6435, 7425, 8775, 10725, 19305, 32175, 96525]
  let ys : List ℕ := [
    1, 2, 4, 7, 8, 14, 16, 17, 28, 32, 34, 49,
    56, 64, 68, 98, 112, 119, 136, 196, 224, 238, 272, 392,
    448, 476, 544, 784, 833, 952, 1088, 1568, 1666, 1904, 3136, 3332,
    3808, 6664, 7616, 13328, 26656, 53312]
  have proof := product_certificate 96525 53312 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<96525*53312 then a*b else 0)).sum)).sum = 14721294 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_6763236480 : 16898428 ≤ S1 6763236480 := by
  let xs : List ℕ := [
    1, 5, 7, 11, 13, 17, 35, 55, 65, 77, 85, 91,
    119, 143, 187, 221, 385, 455, 595, 715, 935, 1001, 1105, 1309,
    1547, 2431, 5005, 6545, 7735, 12155, 17017, 85085]
  let ys : List ℕ := [
    1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 23, 24,
    27, 32, 36, 46, 48, 54, 64, 69, 72, 92, 96, 108,
    128, 138, 144, 184, 192, 207, 216, 276, 288, 368, 384, 414,
    432, 552, 576, 621, 736, 828, 864, 1104, 1152, 1242, 1472, 1656,
    1728, 2208, 2484, 2944, 3312, 3456, 4416, 4968, 6624, 8832, 9936, 13248,
    19872, 26496, 39744, 79488]
  have proof := product_certificate 85085 79488 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<85085*79488 then a*b else 0)).sum)).sum = 16898428 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_9777287520 : 22748801 ≤ S1 9777287520 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 15, 17, 21, 27, 35, 45, 49,
    51, 63, 85, 105, 119, 135, 147, 153, 189, 245, 255, 315,
    357, 441, 459, 595, 735, 765, 833, 945, 1071, 1323, 1785, 2205,
    2295, 2499, 3213, 4165, 5355, 6615, 7497, 12495, 16065, 22491, 37485, 112455]
  let ys : List ℕ := [
    1, 2, 4, 8, 11, 13, 16, 19, 22, 26, 32, 38,
    44, 52, 76, 88, 104, 143, 152, 176, 208, 209, 247, 286,
    304, 352, 416, 418, 494, 572, 608, 836, 988, 1144, 1672, 1976,
    2288, 2717, 3344, 3952, 4576, 5434, 6688, 7904, 10868, 21736, 43472, 86944]
  have proof := product_certificate 112455 86944 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<112455*86944 then a*b else 0)).sum)).sum = 22748801 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_13967553600 : 31799301 ≤ S1 13967553600 := by
  let xs : List ℕ := [
    1, 3, 5, 9, 11, 15, 17, 25, 27, 33, 45, 51,
    55, 75, 85, 99, 135, 153, 165, 187, 225, 255, 275, 297,
    425, 459, 495, 561, 675, 765, 825, 935, 1275, 1485, 1683, 2295,
    2475, 2805, 3825, 4675, 5049, 7425, 8415, 11475, 14025, 25245, 42075, 126225]
  let ys : List ℕ := [
    1, 2, 4, 7, 8, 13, 14, 16, 19, 26, 28, 32,
    38, 52, 56, 64, 76, 91, 104, 112, 133, 152, 182, 208,
    224, 247, 266, 304, 364, 416, 448, 494, 532, 608, 728, 832,
    988, 1064, 1216, 1456, 1729, 1976, 2128, 2912, 3458, 3952, 4256, 5824,
    6916, 7904, 8512, 13832, 15808, 27664, 55328, 110656]
  have proof := product_certificate 126225 110656 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<126225*110656 then a*b else 0)).sum)).sum = 31799301 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_20951330400 : 41175713 ≤ S1 20951330400 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 11, 15, 21, 25, 27, 33, 35,
    45, 55, 63, 75, 77, 81, 99, 105, 135, 165, 175, 189,
    225, 231, 275, 297, 315, 385, 405, 495, 525, 567, 675, 693,
    825, 891, 945, 1155, 1485, 1575, 1925, 2025, 2079, 2475, 2835, 3465,
    4455, 4725, 5775, 6237, 7425, 10395, 14175, 17325, 22275, 31185, 51975, 155925]
  let ys : List ℕ := [
    1, 2, 4, 8, 13, 16, 17, 19, 26, 32, 34, 38,
    52, 68, 76, 104, 136, 152, 208, 221, 247, 272, 304, 323,
    416, 442, 494, 544, 608, 646, 884, 988, 1292, 1768, 1976, 2584,
    3536, 3952, 4199, 5168, 7072, 7904, 8398, 10336, 16796, 33592, 67184, 134368]
  have proof := product_certificate 155925 134368 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<155925*134368 then a*b else 0)).sum)).sum = 41175713 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_32125373280 : 53414414 ≤ S1 32125373280 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 11, 15, 17, 21, 27, 33, 35,
    45, 51, 55, 63, 77, 85, 99, 105, 119, 135, 153, 165,
    187, 189, 231, 255, 297, 315, 357, 385, 459, 495, 561, 595,
    693, 765, 935, 945, 1071, 1155, 1309, 1485, 1683, 1785, 2079, 2295,
    2805, 3213, 3465, 3927, 5049, 5355, 6545, 8415, 10395, 11781, 16065, 19635,
    25245, 35343, 58905, 176715]
  let ys : List ℕ := [
    1, 2, 4, 8, 13, 16, 19, 23, 26, 32, 38, 46,
    52, 76, 92, 104, 152, 184, 208, 247, 299, 304, 368, 416,
    437, 494, 598, 608, 736, 874, 988, 1196, 1748, 1976, 2392, 3496,
    3952, 4784, 5681, 6992, 7904, 9568, 11362, 13984, 22724, 45448, 90896, 181792]
  have proof := product_certificate 176715 181792 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<176715*181792 then a*b else 0)).sum)).sum = 53414414 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_41902660800 : 66831165 ≤ S1 41902660800 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 13, 15, 21, 25, 27, 35, 39,
    45, 63, 65, 75, 81, 91, 105, 117, 135, 175, 189, 195,
    225, 273, 315, 325, 351, 405, 455, 525, 567, 585, 675, 819,
    945, 975, 1053, 1365, 1575, 1755, 2025, 2275, 2457, 2835, 2925, 4095,
    4725, 5265, 6825, 7371, 8775, 12285, 14175, 20475, 26325, 36855, 61425, 184275]
  let ys : List ℕ := [
    1, 2, 4, 8, 11, 16, 17, 19, 22, 32, 34, 38,
    44, 64, 68, 76, 88, 136, 152, 176, 187, 209, 272, 304,
    323, 352, 374, 418, 544, 608, 646, 704, 748, 836, 1088, 1216,
    1292, 1496, 1672, 2584, 2992, 3344, 3553, 5168, 5984, 6688, 7106, 10336,
    11968, 13376, 14212, 20672, 28424, 56848, 113696, 227392]
  have proof := product_certificate 184275 227392 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<184275*227392 then a*b else 0)).sum)).sum = 66831165 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_55870214400 : 78322424 ≤ S1 55870214400 := by
  let xs : List ℕ := [
    1, 3, 7, 9, 11, 13, 17, 21, 27, 33, 39, 51,
    63, 77, 91, 99, 117, 119, 143, 153, 187, 189, 221, 231,
    273, 297, 351, 357, 429, 459, 561, 663, 693, 819, 1001, 1071,
    1287, 1309, 1547, 1683, 1989, 2079, 2431, 2457, 3003, 3213, 3861, 3927,
    4641, 5049, 5967, 7293, 9009, 11781, 13923, 17017, 21879, 27027, 35343, 41769,
    51051, 65637, 153153, 459459]
  let ys : List ℕ := [
    1, 2, 4, 5, 8, 10, 16, 19, 20, 25, 32, 38,
    40, 50, 64, 76, 80, 95, 100, 128, 152, 160, 190, 200,
    256, 304, 320, 380, 400, 475, 608, 640, 760, 800, 950, 1216,
    1280, 1520, 1600, 1900, 2432, 3040, 3200, 3800, 4864, 6080, 6400, 7600,
    12160, 15200, 24320, 30400, 60800, 121600]
  have proof := product_certificate 459459 121600 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<459459*121600 then a*b else 0)).sum)).sum = 78322424 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_73329656400 : 92867398 ≤ S1 73329656400 := by
  let xs : List ℕ := [
    1, 3, 5, 9, 11, 13, 15, 25, 27, 33, 39, 45,
    55, 65, 75, 81, 99, 117, 135, 143, 165, 195, 225, 275,
    297, 325, 351, 405, 429, 495, 585, 675, 715, 825, 891, 975,
    1053, 1287, 1485, 1755, 2025, 2145, 2475, 2925, 3575, 3861, 4455, 5265,
    6435, 7425, 8775, 10725, 11583, 19305, 22275, 26325, 32175, 57915, 96525, 289575]
  let ys : List ℕ := [
    1, 2, 4, 7, 8, 14, 16, 17, 19, 28, 34, 38,
    49, 56, 68, 76, 98, 112, 119, 133, 136, 152, 196, 238,
    266, 272, 304, 323, 392, 476, 532, 646, 784, 833, 931, 952,
    1064, 1292, 1666, 1862, 1904, 2128, 2261, 2584, 3332, 3724, 4522, 5168,
    6664, 7448, 9044, 13328, 14896, 15827, 18088, 31654, 36176, 63308, 126616, 253232]
  have proof := product_certificate 289575 253232 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<289575*253232 then a*b else 0)).sum)).sum = 92867398 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_96376119840 : 112775678 ≤ S1 96376119840 := by
  let xs : List ℕ := [
    1, 5, 7, 11, 13, 17, 19, 35, 55, 65, 77, 85,
    91, 95, 119, 133, 143, 187, 209, 221, 247, 323, 385, 455,
    595, 665, 715, 935, 1001, 1045, 1105, 1235, 1309, 1463, 1547, 1615,
    1729, 2261, 2431, 2717, 3553, 4199, 5005, 6545, 7315, 7735, 8645, 11305,
    12155, 13585, 17017, 17765, 19019, 20995, 24871, 29393, 46189, 85085, 95095, 124355,
    146965, 230945, 323323, 1616615]
  let ys : List ℕ := [
    1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 23, 24,
    27, 32, 36, 46, 48, 54, 69, 72, 81, 92, 96, 108,
    138, 144, 162, 184, 207, 216, 276, 288, 324, 368, 414, 432,
    552, 621, 648, 736, 828, 864, 1104, 1242, 1296, 1656, 1863, 2208,
    2484, 2592, 3312, 3726, 4968, 6624, 7452, 9936, 14904, 19872, 29808, 59616]
  have proof := product_certificate 1616615 59616 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<1616615*59616 then a*b else 0)).sum)).sum = 112775678 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_107084577600 : 124849323 ≤ S1 107084577600 := by
  let xs : List ℕ := [
    1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16,
    18, 20, 24, 25, 30, 32, 36, 40, 45, 48, 50, 60,
    64, 72, 75, 80, 90, 96, 100, 120, 144, 150, 160, 180,
    192, 200, 225, 240, 288, 300, 320, 360, 400, 450, 480, 576,
    600, 720, 800, 900, 960, 1200, 1440, 1600, 1800, 2400, 2880, 3600,
    4800, 7200, 14400]
  let ys : List ℕ := [
    1, 7, 11, 13, 17, 19, 23, 77, 91, 119, 133, 143,
    161, 187, 209, 221, 247, 253, 299, 323, 391, 437, 1001, 1309,
    1463, 1547, 1729, 1771, 2093, 2261, 2431, 2717, 2737, 3059, 3289, 3553,
    4199, 4301, 4807, 5083, 5681, 7429, 17017, 19019, 23023, 24871, 29393, 30107,
    33649, 35581, 39767, 46189, 52003, 55913, 62491, 81719, 96577, 323323, 391391, 437437,
    572033, 676039, 1062347, 7436429]
  have proof := product_certificate 14400 7436429 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<14400*7436429 then a*b else 0)).sum)).sum = 124849323 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_139675536000 : 143332611 ≤ S1 139675536000 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 15, 17, 21, 25, 27, 35, 45,
    51, 63, 75, 85, 105, 119, 125, 135, 153, 175, 189, 225,
    255, 315, 357, 375, 425, 459, 525, 595, 675, 765, 875, 945,
    1071, 1125, 1275, 1575, 1785, 2125, 2295, 2625, 2975, 3213, 3375, 3825,
    4725, 5355, 6375, 7875, 8925, 11475, 14875, 16065, 19125, 23625, 26775, 44625,
    57375, 80325, 133875, 401625]
  let ys : List ℕ := [
    1, 2, 4, 8, 11, 13, 16, 19, 22, 26, 32, 38,
    44, 52, 64, 76, 88, 104, 128, 143, 152, 176, 208, 209,
    247, 286, 304, 352, 416, 418, 494, 572, 608, 704, 832, 836,
    988, 1144, 1216, 1408, 1664, 1672, 1976, 2288, 2432, 2717, 3344, 3952,
    4576, 5434, 6688, 7904, 9152, 10868, 13376, 15808, 18304, 21736, 26752, 31616,
    43472, 86944, 173888, 347776]
  have proof := product_certificate 401625 347776 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<401625*347776 then a*b else 0)).sum)).sum = 143332611 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_160626866400 : 173598081 ≤ S1 160626866400 := by
  let xs : List ℕ := [
    1, 3, 7, 9, 11, 13, 17, 21, 27, 33, 39, 51,
    63, 77, 91, 99, 117, 119, 143, 153, 187, 189, 221, 231,
    273, 297, 351, 357, 429, 459, 561, 663, 693, 819, 1001, 1071,
    1287, 1309, 1547, 1683, 1989, 2079, 2431, 2457, 3003, 3213, 3861, 3927,
    4641, 5049, 5967, 7293, 9009, 11781, 13923, 17017, 21879, 27027, 35343, 41769,
    51051, 65637, 153153, 459459]
  let ys : List ℕ := [
    1, 2, 4, 5, 8, 10, 16, 19, 20, 23, 25, 32,
    38, 40, 46, 50, 76, 80, 92, 95, 100, 115, 152, 160,
    184, 190, 200, 230, 304, 368, 380, 400, 437, 460, 475, 575,
    608, 736, 760, 800, 874, 920, 950, 1150, 1520, 1748, 1840, 1900,
    2185, 2300, 3040, 3496, 3680, 3800, 4370, 4600, 6992, 7600, 8740, 9200,
    10925, 13984, 15200, 17480, 18400, 21850, 34960, 43700, 69920, 87400, 174800, 349600]
  have proof := product_certificate 459459 349600 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<459459*349600 then a*b else 0)).sum)).sum = 173598081 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_214169155200 : 198374861 ≤ S1 214169155200 := by
  let xs : List ℕ := [
    1, 2, 4, 8, 11, 16, 17, 19, 22, 32, 34, 38,
    44, 64, 68, 76, 88, 128, 136, 152, 176, 187, 209, 272,
    304, 323, 352, 374, 418, 544, 608, 646, 704, 748, 836, 1088,
    1216, 1292, 1408, 1496, 1672, 2176, 2432, 2584, 2992, 3344, 3553, 5168,
    5984, 6688, 7106, 10336, 11968, 13376, 14212, 20672, 23936, 26752, 28424, 41344,
    56848, 113696, 227392, 454784]
  let ys : List ℕ := [
    1, 3, 5, 7, 9, 13, 15, 21, 23, 25, 35, 39,
    45, 63, 65, 69, 75, 91, 105, 115, 117, 161, 175, 195,
    207, 225, 273, 299, 315, 325, 345, 455, 483, 525, 575, 585,
    805, 819, 897, 975, 1035, 1365, 1449, 1495, 1575, 1725, 2093, 2275,
    2415, 2691, 2925, 4025, 4095, 4485, 5175, 6279, 6825, 7245, 7475, 10465,
    12075, 13455, 18837, 20475, 22425, 31395, 36225, 52325, 67275, 94185, 156975, 470925]
  have proof := product_certificate 454784 470925 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<454784*470925 then a*b else 0)).sum)).sum = 198374861 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_240940299600 : 218842138 ≤ S1 240940299600 := by
  let xs : List ℕ := [
    1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16,
    18, 20, 24, 25, 27, 30, 36, 40, 45, 48, 50, 54,
    60, 72, 75, 80, 81, 90, 100, 108, 120, 135, 144, 150,
    162, 180, 200, 216, 225, 240, 270, 300, 324, 360, 400, 405,
    432, 450, 540, 600, 648, 675, 720, 810, 900, 1080, 1200, 1296,
    1350, 1620, 1800, 2025, 2160, 2700, 3240, 3600, 4050, 5400, 6480, 8100,
    10800, 16200, 32400]
  let ys : List ℕ := [
    1, 7, 11, 13, 17, 19, 23, 77, 91, 119, 133, 143,
    161, 187, 209, 221, 247, 253, 299, 323, 391, 437, 1001, 1309,
    1463, 1547, 1729, 1771, 2093, 2261, 2431, 2717, 2737, 3059, 3289, 3553,
    4199, 4301, 4807, 5083, 5681, 7429, 17017, 19019, 23023, 24871, 29393, 30107,
    33649, 35581, 39767, 46189, 52003, 55913, 62491, 81719, 96577, 323323, 391391, 437437,
    572033, 676039, 1062347, 7436429]
  have proof := product_certificate 32400 7436429 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<32400*7436429 then a*b else 0)).sum)).sum = 218842138 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_321253732800 : 282338322 ≤ S1 321253732800 := by
  let xs : List ℕ := [
    1, 2, 4, 5, 8, 10, 16, 17, 19, 20, 25, 32,
    34, 38, 40, 50, 64, 68, 76, 80, 85, 95, 100, 136,
    152, 160, 170, 190, 200, 272, 304, 320, 323, 340, 380, 400,
    425, 475, 544, 608, 646, 680, 760, 800, 850, 950, 1088, 1216,
    1292, 1360, 1520, 1600, 1615, 1700, 1900, 2584, 2720, 3040, 3230, 3400,
    3800, 5168, 5440, 6080, 6460, 6800, 7600, 8075, 10336, 12920, 13600, 15200,
    16150, 20672, 25840, 27200, 30400, 32300, 51680, 64600, 103360, 129200, 258400, 516800]
  let ys : List ℕ := [
    1, 3, 7, 9, 11, 13, 21, 23, 27, 33, 39, 63,
    69, 77, 91, 99, 117, 143, 161, 189, 207, 231, 253, 273,
    297, 299, 351, 429, 483, 621, 693, 759, 819, 897, 1001, 1287,
    1449, 1771, 2079, 2093, 2277, 2457, 2691, 3003, 3289, 3861, 4347, 5313,
    6279, 6831, 8073, 9009, 9867, 15939, 18837, 23023, 27027, 29601, 47817, 56511,
    69069, 88803, 207207, 621621]
  have proof := product_certificate 516800 621621 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<516800*621621 then a*b else 0)).sum)).sum = 282338322 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_419026608000 : 302517701 ≤ S1 419026608000 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 11, 15, 21, 25, 27, 33, 35,
    45, 55, 63, 75, 77, 81, 99, 105, 125, 135, 165, 175,
    189, 225, 231, 275, 297, 315, 375, 385, 405, 495, 525, 567,
    675, 693, 825, 875, 891, 945, 1125, 1155, 1375, 1485, 1575, 1925,
    2025, 2079, 2475, 2625, 2835, 3375, 3465, 4125, 4455, 4725, 5775, 6237,
    7425, 7875, 9625, 10125, 10395, 12375, 14175, 17325, 22275, 23625, 28875, 31185,
    37125, 51975, 70875, 86625, 111375, 155925, 259875, 779625]
  let ys : List ℕ := [
    1, 2, 4, 8, 13, 16, 17, 19, 26, 32, 34, 38,
    52, 64, 68, 76, 104, 128, 136, 152, 208, 221, 247, 272,
    304, 323, 416, 442, 494, 544, 608, 646, 832, 884, 988, 1088,
    1216, 1292, 1664, 1768, 1976, 2176, 2432, 2584, 3536, 3952, 4199, 5168,
    7072, 7904, 8398, 10336, 14144, 15808, 16796, 20672, 28288, 31616, 33592, 41344,
    67184, 134368, 268736, 537472]
  have proof := product_certificate 779625 537472 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<779625*537472 then a*b else 0)).sum)).sum = 302517701 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_481880599200 : 366930556 ≤ S1 481880599200 := by
  let xs : List ℕ := [
    1, 3, 7, 9, 11, 13, 17, 21, 27, 33, 39, 51,
    63, 77, 81, 91, 99, 117, 119, 143, 153, 187, 189, 221,
    231, 273, 297, 351, 357, 429, 459, 561, 567, 663, 693, 819,
    891, 1001, 1053, 1071, 1287, 1309, 1377, 1547, 1683, 1989, 2079, 2431,
    2457, 3003, 3213, 3861, 3927, 4641, 5049, 5967, 6237, 7293, 7371, 9009,
    9639, 11583, 11781, 13923, 15147, 17017, 17901, 21879, 27027, 35343, 41769, 51051,
    65637, 81081, 106029, 125307, 153153, 196911, 459459, 1378377]
  let ys : List ℕ := [
    1, 2, 4, 5, 8, 10, 16, 19, 20, 23, 25, 32,
    38, 40, 46, 50, 76, 80, 92, 95, 100, 115, 152, 160,
    184, 190, 200, 230, 304, 368, 380, 400, 437, 460, 475, 575,
    608, 736, 760, 800, 874, 920, 950, 1150, 1520, 1748, 1840, 1900,
    2185, 2300, 3040, 3496, 3680, 3800, 4370, 4600, 6992, 7600, 8740, 9200,
    10925, 13984, 15200, 17480, 18400, 21850, 34960, 43700, 69920, 87400, 174800, 349600]
  have proof := product_certificate 1378377 349600 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<1378377*349600 then a*b else 0)).sum)).sum = 366930556 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_642507465600 : 449398743 ≤ S1 642507465600 := by
  let xs : List ℕ := [
    1, 3, 7, 9, 13, 17, 19, 21, 27, 39, 51, 57,
    63, 91, 117, 119, 133, 153, 171, 189, 221, 247, 273, 323,
    351, 357, 399, 459, 513, 663, 741, 819, 969, 1071, 1197, 1547,
    1729, 1989, 2223, 2261, 2457, 2907, 3213, 3591, 4199, 4641, 5187, 5967,
    6669, 6783, 8721, 12597, 13923, 15561, 20349, 29393, 37791, 41769, 46683, 61047,
    88179, 113373, 264537, 793611]
  let ys : List ℕ := [
    1, 2, 4, 5, 8, 10, 11, 16, 20, 22, 23, 25,
    32, 40, 44, 46, 50, 55, 64, 80, 88, 92, 100, 110,
    115, 128, 160, 176, 184, 200, 220, 230, 253, 275, 320, 352,
    368, 400, 440, 460, 506, 550, 575, 640, 704, 736, 800, 880,
    920, 1012, 1100, 1150, 1265, 1408, 1472, 1600, 1760, 1840, 2024, 2200,
    2300, 2530, 2944, 3200, 3520, 3680, 4048, 4400, 4600, 5060, 6325, 7040,
    7360, 8096, 8800, 9200, 10120, 12650, 14720, 16192, 17600, 18400, 20240, 25300,
    32384, 35200, 36800, 40480, 50600, 73600, 80960, 101200, 161920, 202400, 404800, 809600]
  have proof := product_certificate 793611 809600 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<793611*809600 then a*b else 0)).sum)).sum = 449398743 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_879955876800 : 510133911 ≤ S1 879955876800 := by
  let xs : List ℕ := [
    1, 3, 5, 9, 11, 13, 15, 25, 27, 33, 39, 45,
    55, 65, 75, 81, 99, 117, 135, 143, 165, 195, 225, 243,
    275, 297, 325, 351, 405, 429, 495, 585, 675, 715, 825, 891,
    975, 1053, 1215, 1287, 1485, 1755, 2025, 2145, 2475, 2673, 2925, 3159,
    3575, 3861, 4455, 5265, 6075, 6435, 7425, 8775, 10725, 11583, 13365, 15795,
    19305, 22275, 26325, 32175, 34749, 57915, 66825, 78975, 96525, 173745, 289575, 868725]
  let ys : List ℕ := [
    1, 2, 4, 7, 8, 14, 16, 17, 19, 28, 32, 34,
    38, 49, 56, 64, 68, 76, 98, 112, 119, 133, 136, 152,
    196, 224, 238, 266, 272, 304, 323, 392, 448, 476, 532, 544,
    608, 646, 784, 833, 931, 952, 1064, 1088, 1216, 1292, 1568, 1666,
    1862, 1904, 2128, 2261, 2584, 3136, 3332, 3724, 3808, 4256, 4522, 5168,
    6664, 7448, 7616, 8512, 9044, 10336, 13328, 14896, 15827, 18088, 20672, 26656,
    29792, 31654, 36176, 53312, 59584, 63308, 72352, 126616, 144704, 253232, 506464, 1012928]
  have proof := product_certificate 868725 1012928 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<868725*1012928 then a*b else 0)).sum)).sum = 510133911 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_1124388064800 : 660981069 ≤ S1 1124388064800 := by
  let xs : List ℕ := [
    1, 2, 4, 8, 11, 13, 16, 17, 19, 22, 26, 32,
    34, 38, 44, 52, 68, 76, 88, 104, 136, 143, 152, 176,
    187, 208, 209, 221, 247, 272, 286, 304, 323, 352, 374, 416,
    418, 442, 494, 544, 572, 608, 646, 748, 836, 884, 988, 1144,
    1292, 1496, 1672, 1768, 1976, 2288, 2431, 2584, 2717, 2992, 3344, 3536,
    3553, 3952, 4199, 4576, 4862, 5168, 5434, 5984, 6688, 7072, 7106, 7904,
    8398, 9724, 10336, 10868, 14212, 16796, 19448, 21736, 28424, 33592, 38896, 43472,
    46189, 56848, 67184, 77792, 86944, 92378, 113696, 134368, 184756, 369512, 739024, 1478048]
  let ys : List ℕ := [
    1, 3, 5, 7, 9, 15, 21, 23, 25, 27, 35, 45,
    49, 63, 69, 75, 105, 115, 135, 147, 161, 175, 189, 207,
    225, 245, 315, 345, 441, 483, 525, 575, 621, 675, 735, 805,
    945, 1035, 1127, 1225, 1323, 1449, 1575, 1725, 2205, 2415, 3105, 3381,
    3675, 4025, 4347, 4725, 5175, 5635, 6615, 7245, 10143, 11025, 12075, 15525,
    16905, 21735, 28175, 30429, 33075, 36225, 50715, 84525, 108675, 152145, 253575, 760725]
  have proof := product_certificate 1478048 760725 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<1478048*760725 then a*b else 0)).sum)).sum = 660981069 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_1499184086400 : 754542262 ≤ S1 1499184086400 := by
  let xs : List ℕ := [
    1, 3, 7, 9, 11, 13, 19, 21, 33, 39, 49, 57,
    63, 77, 91, 99, 117, 133, 143, 147, 171, 209, 231, 247,
    273, 399, 429, 441, 539, 627, 637, 693, 741, 819, 931, 1001,
    1197, 1287, 1463, 1617, 1729, 1881, 1911, 2223, 2717, 2793, 3003, 4389,
    4851, 5187, 5733, 7007, 8151, 8379, 9009, 10241, 12103, 13167, 15561, 19019,
    21021, 24453, 30723, 36309, 57057, 63063, 92169, 108927, 133133, 171171, 399399, 1198197]
  let ys : List ℕ := [
    1, 2, 4, 5, 8, 10, 16, 17, 20, 23, 25, 32,
    34, 40, 46, 50, 64, 68, 80, 85, 92, 100, 115, 128,
    136, 160, 170, 184, 200, 230, 272, 320, 340, 368, 391, 400,
    425, 460, 544, 575, 640, 680, 736, 782, 800, 850, 920, 1088,
    1150, 1360, 1472, 1564, 1600, 1700, 1840, 1955, 2176, 2300, 2720, 2944,
    3128, 3200, 3400, 3680, 3910, 4600, 5440, 6256, 6800, 7360, 7820, 9200,
    9775, 10880, 12512, 13600, 14720, 15640, 18400, 19550, 25024, 27200, 31280, 36800,
    39100, 50048, 54400, 62560, 73600, 78200, 125120, 156400, 250240, 312800, 625600, 1251200]
  have proof := product_certificate 1198197 1251200 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<1198197*1251200 then a*b else 0)).sum)).sum = 754542262 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_1927522396800 : 950045496 ≤ S1 1927522396800 := by
  let xs : List ℕ := [
    1, 3, 7, 9, 11, 13, 17, 21, 27, 33, 39, 51,
    63, 77, 81, 91, 99, 117, 119, 143, 153, 187, 189, 221,
    231, 273, 297, 351, 357, 429, 459, 561, 567, 663, 693, 819,
    891, 1001, 1053, 1071, 1287, 1309, 1377, 1547, 1683, 1989, 2079, 2431,
    2457, 3003, 3213, 3861, 3927, 4641, 5049, 5967, 6237, 7293, 7371, 9009,
    9639, 11583, 11781, 13923, 15147, 17017, 17901, 21879, 27027, 35343, 41769, 51051,
    65637, 81081, 106029, 125307, 153153, 196911, 459459, 1378377]
  let ys : List ℕ := [
    1, 2, 4, 5, 8, 10, 16, 19, 20, 23, 25, 32,
    38, 40, 46, 50, 64, 76, 80, 92, 95, 100, 115, 128,
    152, 160, 184, 190, 200, 230, 304, 320, 368, 380, 400, 437,
    460, 475, 575, 608, 640, 736, 760, 800, 874, 920, 950, 1150,
    1216, 1472, 1520, 1600, 1748, 1840, 1900, 2185, 2300, 2432, 2944, 3040,
    3200, 3496, 3680, 3800, 4370, 4600, 6080, 6992, 7360, 7600, 8740, 9200,
    10925, 12160, 13984, 14720, 15200, 17480, 18400, 21850, 27968, 30400, 34960, 36800,
    43700, 55936, 60800, 69920, 73600, 87400, 139840, 174800, 279680, 349600, 699200, 1398400]
  have proof := product_certificate 1378377 1398400 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<1378377*1398400 then a*b else 0)).sum)).sum = 950045496 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_2248776129600 : 1075498332 ≤ S1 2248776129600 := by
  let xs : List ℕ := [
    1, 3, 5, 9, 11, 13, 15, 17, 25, 27, 33, 39,
    45, 51, 55, 65, 75, 85, 99, 117, 135, 143, 153, 165,
    187, 195, 221, 225, 255, 275, 297, 325, 351, 425, 429, 459,
    495, 561, 585, 663, 675, 715, 765, 825, 935, 975, 1105, 1275,
    1287, 1485, 1683, 1755, 1989, 2145, 2295, 2431, 2475, 2805, 2925, 3315,
    3575, 3825, 3861, 4675, 5049, 5525, 5967, 6435, 7293, 7425, 8415, 8775,
    9945, 10725, 11475, 12155, 14025, 16575, 19305, 21879, 25245, 29835, 32175, 36465,
    42075, 49725, 60775, 65637, 96525, 109395, 126225, 149175, 182325, 328185, 546975, 1640925]
  let ys : List ℕ := [
    1, 2, 4, 7, 8, 14, 16, 19, 23, 28, 32, 38,
    46, 49, 56, 64, 76, 92, 98, 112, 133, 152, 161, 184,
    196, 224, 266, 304, 322, 368, 392, 437, 448, 532, 608, 644,
    736, 784, 874, 931, 1064, 1127, 1216, 1288, 1472, 1568, 1748, 1862,
    2128, 2254, 2576, 3059, 3136, 3496, 3724, 4256, 4508, 5152, 6118, 6992,
    7448, 8512, 9016, 10304, 12236, 13984, 14896, 18032, 21413, 24472, 27968, 29792,
    36064, 42826, 48944, 59584, 72128, 85652, 97888, 171304, 195776, 342608, 685216, 1370432]
  have proof := product_certificate 1640925 1370432 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<1640925*1370432 then a*b else 0)).sum)).sum = 1075498332 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_2810970162000 : 1127616213 ≤ S1 2810970162000 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 11, 15, 21, 25, 27, 33, 35,
    45, 49, 55, 63, 75, 77, 99, 105, 125, 135, 147, 165,
    175, 189, 225, 231, 245, 275, 297, 315, 375, 385, 441, 495,
    525, 539, 675, 693, 735, 825, 875, 945, 1125, 1155, 1225, 1323,
    1375, 1485, 1575, 1617, 1925, 2079, 2205, 2475, 2625, 2695, 3375, 3465,
    3675, 4125, 4725, 4851, 5775, 6125, 6615, 7425, 7875, 8085, 9625, 10395,
    11025, 12375, 13475, 14553, 17325, 18375, 23625, 24255, 28875, 33075, 37125, 40425,
    51975, 55125, 67375, 72765, 86625, 121275, 165375, 202125, 259875, 363825, 606375, 1819125]
  let ys : List ℕ := [
    1, 2, 4, 8, 13, 16, 17, 19, 23, 26, 34, 38,
    46, 52, 68, 76, 92, 104, 136, 152, 184, 208, 221, 247,
    272, 299, 304, 323, 368, 391, 437, 442, 494, 598, 646, 782,
    874, 884, 988, 1196, 1292, 1564, 1748, 1768, 1976, 2392, 2584, 3128,
    3496, 3536, 3952, 4199, 4784, 5083, 5168, 5681, 6256, 6992, 7429, 8398,
    10166, 11362, 14858, 16796, 20332, 22724, 29716, 33592, 40664, 45448, 59432, 67184,
    81328, 90896, 96577, 118864, 193154, 386308, 772616, 1545232]
  have proof := product_certificate 1819125 1545232 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<1819125*1545232 then a*b else 0)).sum)).sum = 1127616213 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_3212537328000 : 1287496997 ≤ S1 3212537328000 := by
  let xs : List ℕ := [
    1, 2, 4, 5, 7, 8, 10, 14, 16, 17, 20, 25,
    28, 32, 34, 35, 40, 50, 56, 64, 68, 70, 80, 85,
    100, 112, 119, 125, 128, 136, 140, 160, 170, 175, 200, 224,
    238, 250, 272, 280, 320, 340, 350, 400, 425, 448, 476, 500,
    544, 560, 595, 640, 680, 700, 800, 850, 875, 896, 952, 1000,
    1088, 1120, 1190, 1360, 1400, 1600, 1700, 1750, 1904, 2000, 2125, 2176,
    2240, 2380, 2720, 2800, 2975, 3200, 3400, 3500, 3808, 4000, 4250, 4480,
    4760, 5440, 5600, 5950, 6800, 7000, 7616, 8000, 8500, 9520, 10880, 11200,
    11900, 13600, 14000, 14875, 15232, 16000, 17000, 19040, 22400, 23800, 27200, 28000,
    29750, 34000, 38080, 47600, 54400, 56000, 59500, 68000, 76160, 95200, 112000, 119000,
    136000, 190400, 238000, 272000, 380800, 476000, 952000, 1904000]
  let ys : List ℕ := [
    1, 3, 9, 11, 13, 19, 23, 27, 33, 39, 57, 69,
    99, 117, 143, 171, 207, 209, 247, 253, 297, 299, 351, 429,
    437, 513, 621, 627, 741, 759, 897, 1287, 1311, 1881, 2223, 2277,
    2691, 2717, 3289, 3861, 3933, 4807, 5643, 5681, 6669, 6831, 8073, 8151,
    9867, 11799, 14421, 17043, 24453, 29601, 43263, 51129, 62491, 73359, 88803, 129789,
    153387, 187473, 562419, 1687257]
  have proof := product_certificate 1904000 1687257 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<1904000*1687257 then a*b else 0)).sum)).sum = 1287496997 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_3373164194400 : 1397616148 ≤ S1 3373164194400 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 15, 19, 21, 25, 27, 35, 45,
    49, 57, 63, 75, 81, 95, 105, 133, 135, 147, 171, 175,
    189, 225, 245, 285, 315, 399, 405, 441, 475, 513, 525, 567,
    665, 675, 735, 855, 931, 945, 1197, 1225, 1323, 1425, 1539, 1575,
    1995, 2025, 2205, 2565, 2793, 2835, 3325, 3591, 3675, 3969, 4275, 4655,
    4725, 5985, 6615, 7695, 8379, 9975, 10773, 11025, 12825, 13965, 14175, 17955,
    19845, 23275, 25137, 29925, 33075, 38475, 41895, 53865, 69825, 75411, 89775, 99225,
    125685, 209475, 269325, 377055, 628425, 1885275]
  let ys : List ℕ := [
    1, 2, 4, 8, 11, 13, 16, 17, 22, 23, 26, 32,
    34, 44, 46, 52, 68, 88, 92, 104, 136, 143, 176, 184,
    187, 208, 221, 253, 272, 286, 299, 352, 368, 374, 391, 416,
    442, 506, 544, 572, 598, 736, 748, 782, 884, 1012, 1144, 1196,
    1496, 1564, 1768, 2024, 2288, 2392, 2431, 2992, 3128, 3289, 3536, 4048,
    4301, 4576, 4784, 4862, 5083, 5984, 6256, 6578, 7072, 8096, 8602, 9568,
    9724, 10166, 12512, 13156, 17204, 19448, 20332, 26312, 34408, 38896, 40664, 52624,
    55913, 68816, 77792, 81328, 105248, 111826, 137632, 162656, 223652, 447304, 894608, 1789216]
  have proof := product_certificate 1885275 1789216 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<1885275*1789216 then a*b else 0)).sum)).sum = 1397616148 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_3855044793600 : 1485638965 ≤ S1 3855044793600 := by
  let xs : List ℕ := [
    1, 5, 7, 11, 13, 17, 19, 25, 35, 55, 65, 77,
    85, 91, 95, 119, 133, 143, 175, 187, 209, 221, 247, 275,
    323, 325, 385, 425, 455, 475, 595, 665, 715, 935, 1001, 1045,
    1105, 1235, 1309, 1463, 1547, 1615, 1729, 1925, 2261, 2275, 2431, 2717,
    2975, 3325, 3553, 3575, 4199, 4675, 5005, 5225, 5525, 6175, 6545, 7315,
    7735, 8075, 8645, 11305, 12155, 13585, 17017, 17765, 19019, 20995, 24871, 25025,
    29393, 32725, 36575, 38675, 43225, 46189, 56525, 60775, 67925, 85085, 88825, 95095,
    104975, 124355, 146965, 230945, 323323, 425425, 475475, 621775, 734825, 1154725, 1616615, 8083075]
  let ys : List ℕ := [
    1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 23, 24,
    27, 32, 36, 46, 48, 54, 64, 69, 72, 81, 92, 96,
    108, 128, 138, 144, 162, 184, 192, 207, 216, 256, 276, 288,
    324, 368, 384, 414, 432, 552, 576, 621, 648, 736, 768, 828,
    864, 1104, 1152, 1242, 1296, 1472, 1656, 1728, 1863, 2208, 2304, 2484,
    2592, 2944, 3312, 3456, 3726, 4416, 4968, 5184, 5888, 6624, 6912, 7452,
    8832, 9936, 10368, 13248, 14904, 17664, 19872, 20736, 26496, 29808, 39744, 52992,
    59616, 79488, 119232, 158976, 238464, 476928]
  have proof := product_certificate 8083075 476928 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<8083075*476928 then a*b else 0)).sum)).sum = 1485638965 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_4658179125600 : 1738774045 ≤ S1 4658179125600 := by
  let xs : List ℕ := [
    1, 3, 5, 9, 11, 13, 15, 23, 25, 27, 33, 39,
    45, 55, 65, 69, 75, 99, 115, 117, 135, 143, 165, 195,
    207, 225, 253, 275, 297, 299, 325, 345, 351, 429, 495, 575,
    585, 621, 675, 715, 759, 825, 897, 975, 1035, 1265, 1287, 1485,
    1495, 1725, 1755, 2145, 2277, 2475, 2691, 2925, 3105, 3289, 3575, 3795,
    3861, 4485, 5175, 6325, 6435, 6831, 7425, 7475, 8073, 8775, 9867, 10725,
    11385, 13455, 15525, 16445, 18975, 19305, 22425, 29601, 32175, 34155, 40365, 49335,
    56925, 67275, 82225, 88803, 96525, 148005, 170775, 201825, 246675, 444015, 740025, 2220075]
  let ys : List ℕ := [
    1, 2, 4, 7, 8, 14, 16, 17, 19, 28, 29, 32,
    34, 38, 56, 58, 68, 76, 112, 116, 119, 133, 136, 152,
    203, 224, 232, 238, 266, 272, 304, 323, 406, 464, 476, 493,
    532, 544, 551, 608, 646, 812, 928, 952, 986, 1064, 1102, 1292,
    1624, 1904, 1972, 2128, 2204, 2261, 2584, 3248, 3451, 3808, 3857, 3944,
    4256, 4408, 4522, 5168, 6496, 6902, 7714, 7888, 8816, 9044, 9367, 10336,
    13804, 15428, 15776, 17632, 18088, 18734, 27608, 30856, 36176, 37468, 55216, 61712,
    65569, 72352, 74936, 110432, 123424, 131138, 149872, 262276, 299744, 524552, 1049104, 2098208]
  have proof := product_certificate 2220075 2098208 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<2220075*2098208 then a*b else 0)).sum)).sum = 1738774045 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_6210905500800 : 1984020529 ≤ S1 6210905500800 := by
  let xs : List ℕ := [
    1, 3, 7, 9, 11, 13, 17, 19, 21, 33, 39, 51,
    57, 63, 77, 91, 99, 117, 119, 133, 143, 153, 171, 187,
    209, 221, 231, 247, 273, 323, 357, 399, 429, 561, 627, 663,
    693, 741, 819, 969, 1001, 1071, 1197, 1287, 1309, 1463, 1547, 1683,
    1729, 1881, 1989, 2223, 2261, 2431, 2717, 2907, 3003, 3553, 3927, 4199,
    4389, 4641, 5187, 6783, 7293, 8151, 9009, 10659, 11781, 12597, 13167, 13923,
    15561, 17017, 19019, 20349, 21879, 24453, 24871, 29393, 31977, 37791, 46189, 51051,
    57057, 74613, 88179, 138567, 153153, 171171, 223839, 264537, 323323, 415701, 969969, 2909907]
  let ys : List ℕ := [
    1, 2, 4, 5, 8, 10, 16, 20, 23, 25, 29, 32,
    40, 46, 50, 58, 64, 80, 92, 100, 115, 116, 128, 145,
    160, 184, 200, 230, 232, 290, 320, 368, 400, 460, 464, 575,
    580, 640, 667, 725, 736, 800, 920, 928, 1150, 1160, 1334, 1450,
    1472, 1600, 1840, 1856, 2300, 2320, 2668, 2900, 2944, 3200, 3335, 3680,
    3712, 4600, 4640, 5336, 5800, 6670, 7360, 9200, 9280, 10672, 11600, 13340,
    14720, 16675, 18400, 18560, 21344, 23200, 26680, 33350, 36800, 42688, 46400, 53360,
    66700, 73600, 85376, 92800, 106720, 133400, 213440, 266800, 426880, 533600, 1067200, 2134400]
  have proof := product_certificate 2909907 2134400 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<2909907*2134400 then a*b else 0)).sum)).sum = 1984020529 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_6746328388800 : 2276515615 ≤ S1 6746328388800 := by
  let xs : List ℕ := [
    1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16, 18,
    21, 24, 27, 28, 32, 36, 42, 48, 49, 54, 56, 63,
    64, 72, 81, 84, 96, 98, 108, 112, 126, 144, 147, 162,
    168, 189, 192, 196, 216, 224, 252, 288, 294, 324, 336, 378,
    392, 432, 441, 448, 504, 567, 576, 588, 648, 672, 756, 784,
    864, 882, 1008, 1134, 1176, 1296, 1323, 1344, 1512, 1568, 1728, 1764,
    2016, 2268, 2352, 2592, 2646, 3024, 3136, 3528, 3969, 4032, 4536, 4704,
    5184, 5292, 6048, 7056, 7938, 9072, 9408, 10584, 12096, 14112, 15876, 18144,
    21168, 28224, 31752, 36288, 42336, 63504, 84672, 127008, 254016]
  let ys : List ℕ := [
    1, 5, 11, 13, 17, 19, 23, 25, 55, 65, 85, 95,
    115, 143, 187, 209, 221, 247, 253, 275, 299, 323, 325, 391,
    425, 437, 475, 575, 715, 935, 1045, 1105, 1235, 1265, 1495, 1615,
    1955, 2185, 2431, 2717, 3289, 3553, 3575, 4199, 4301, 4675, 4807, 5083,
    5225, 5525, 5681, 6175, 6325, 7429, 7475, 8075, 9775, 10925, 12155, 13585,
    16445, 17765, 20995, 21505, 24035, 25415, 28405, 37145, 46189, 55913, 60775, 62491,
    67925, 81719, 82225, 88825, 96577, 104975, 107525, 120175, 127075, 142025, 185725, 230945,
    279565, 312455, 408595, 482885, 1062347, 1154725, 1397825, 1562275, 2042975, 2414425, 5311735, 26558675]
  have proof := product_certificate 254016 26558675 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<254016*26558675 then a*b else 0)).sum)).sum = 2276515615 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_9316358251200 : 2832578167 ≤ S1 9316358251200 := by
  let xs : List ℕ := [
    1, 2, 4, 8, 11, 13, 16, 17, 19, 22, 26, 32,
    34, 38, 44, 52, 64, 68, 76, 88, 104, 136, 143, 152,
    176, 187, 208, 209, 221, 247, 272, 286, 304, 323, 352, 374,
    416, 418, 442, 494, 544, 572, 608, 646, 704, 748, 832, 836,
    884, 988, 1088, 1144, 1216, 1292, 1496, 1672, 1768, 1976, 2288, 2431,
    2584, 2717, 2992, 3344, 3536, 3553, 3952, 4199, 4576, 4862, 5168, 5434,
    5984, 6688, 7072, 7106, 7904, 8398, 9152, 9724, 10336, 10868, 11968, 13376,
    14144, 14212, 15808, 16796, 19448, 20672, 21736, 28424, 33592, 38896, 43472, 46189,
    56848, 67184, 77792, 86944, 92378, 113696, 134368, 155584, 173888, 184756, 227392, 268736,
    369512, 739024, 1478048, 2956096]
  let ys : List ℕ := [
    1, 3, 5, 7, 9, 15, 21, 23, 25, 27, 29, 35,
    45, 63, 69, 75, 87, 105, 115, 135, 145, 161, 175, 189,
    203, 207, 225, 261, 315, 345, 435, 483, 525, 575, 609, 621,
    667, 675, 725, 783, 805, 945, 1015, 1035, 1305, 1449, 1575, 1725,
    1827, 2001, 2175, 2415, 3045, 3105, 3335, 3915, 4025, 4347, 4669, 4725,
    5075, 5175, 5481, 6003, 6525, 7245, 9135, 10005, 12075, 14007, 15225, 15525,
    16675, 18009, 19575, 21735, 23345, 27405, 30015, 36225, 42021, 45675, 50025, 70035,
    90045, 108675, 116725, 126063, 137025, 150075, 210105, 350175, 450225, 630315, 1050525, 3151575]
  have proof := product_certificate 2956096 3151575 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<2956096*3151575 then a*b else 0)).sum)).sum = 2832578167 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_10869084626400 : 2919791783 ≤ S1 10869084626400 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 13, 15, 21, 23, 25, 35, 39,
    45, 49, 63, 65, 69, 75, 91, 105, 115, 117, 147, 161,
    175, 195, 207, 225, 245, 273, 299, 315, 325, 345, 441, 455,
    483, 525, 575, 585, 637, 735, 805, 819, 897, 975, 1035, 1127,
    1225, 1365, 1449, 1495, 1575, 1725, 1911, 2093, 2205, 2275, 2415, 2691,
    2925, 3185, 3381, 3675, 4025, 4095, 4485, 5175, 5635, 5733, 6279, 6825,
    7245, 7475, 9555, 10143, 10465, 11025, 12075, 13455, 14651, 15925, 16905, 18837,
    20475, 22425, 28175, 28665, 31395, 36225, 43953, 47775, 50715, 52325, 67275, 73255,
    84525, 94185, 131859, 143325, 156975, 219765, 253575, 366275, 470925, 659295, 1098825, 3296475]
  let ys : List ℕ := [
    1, 2, 4, 8, 11, 16, 17, 19, 22, 29, 32, 34,
    38, 44, 58, 68, 76, 88, 116, 136, 152, 176, 187, 209,
    232, 272, 304, 319, 323, 352, 374, 418, 464, 493, 544, 551,
    608, 638, 646, 748, 836, 928, 986, 1102, 1276, 1292, 1496, 1672,
    1972, 2204, 2552, 2584, 2992, 3344, 3553, 3944, 4408, 5104, 5168, 5423,
    5984, 6061, 6688, 7106, 7888, 8816, 9367, 10208, 10336, 10846, 12122, 14212,
    15776, 17632, 18734, 21692, 24244, 28424, 37468, 43384, 48488, 56848, 74936, 86768,
    96976, 103037, 113696, 149872, 173536, 193952, 206074, 299744, 412148, 824296, 1648592, 3297184]
  have proof := product_certificate 3296475 3297184 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<3296475*3297184 then a*b else 0)).sum)).sum = 2919791783 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_12850149312000 : 3104062176 ≤ S1 12850149312000 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 11, 13, 15, 21, 25, 27, 33,
    35, 39, 45, 55, 63, 65, 75, 77, 91, 99, 105, 117,
    125, 135, 143, 165, 175, 189, 195, 225, 231, 273, 275, 297,
    315, 325, 351, 375, 385, 429, 455, 495, 525, 585, 675, 693,
    715, 819, 825, 875, 945, 975, 1001, 1125, 1155, 1287, 1365, 1375,
    1485, 1575, 1625, 1755, 1925, 2079, 2145, 2275, 2457, 2475, 2625, 2925,
    3003, 3375, 3465, 3575, 3861, 4095, 4125, 4725, 4875, 5005, 5775, 6435,
    6825, 7425, 7875, 8775, 9009, 9625, 10395, 10725, 11375, 12285, 12375, 14625,
    15015, 17325, 17875, 19305, 20475, 23625, 25025, 27027, 28875, 32175, 34125, 37125,
    43875, 45045, 51975, 53625, 61425, 75075, 86625, 96525, 102375, 125125, 135135, 160875,
    225225, 259875, 307125, 375375, 482625, 675675, 1126125, 3378375]
  let ys : List ℕ := [
    1, 2, 4, 8, 16, 17, 19, 23, 32, 34, 38, 46,
    64, 68, 76, 92, 128, 136, 152, 184, 256, 272, 304, 323,
    368, 391, 437, 512, 544, 608, 646, 736, 782, 874, 1088, 1216,
    1292, 1472, 1564, 1748, 2176, 2432, 2584, 2944, 3128, 3496, 4352, 4864,
    5168, 5888, 6256, 6992, 7429, 8704, 9728, 10336, 11776, 12512, 13984, 14858,
    20672, 25024, 27968, 29716, 41344, 50048, 55936, 59432, 82688, 100096, 111872, 118864,
    165376, 200192, 223744, 237728, 475456, 950912, 1901824, 3803648]
  have proof := product_certificate 3378375 3803648 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<3378375*3803648 then a*b else 0)).sum)).sum = 3104062176 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_13974537376800 : 3680199692 ≤ S1 13974537376800 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 11, 15, 21, 23, 25, 27, 33,
    35, 45, 55, 63, 69, 75, 77, 81, 99, 105, 115, 135,
    161, 165, 175, 189, 207, 225, 231, 253, 275, 297, 315, 345,
    385, 405, 483, 495, 525, 567, 575, 621, 675, 693, 759, 805,
    825, 891, 945, 1035, 1155, 1265, 1449, 1485, 1575, 1725, 1771, 1863,
    1925, 2025, 2079, 2277, 2415, 2475, 2835, 3105, 3465, 3795, 4025, 4347,
    4455, 4725, 5175, 5313, 5775, 6237, 6325, 6831, 7245, 7425, 8855, 9315,
    10395, 11385, 12075, 13041, 14175, 15525, 15939, 17325, 18975, 20493, 21735, 22275,
    26565, 31185, 34155, 36225, 44275, 46575, 47817, 51975, 56925, 65205, 79695, 102465,
    108675, 132825, 143451, 155925, 170775, 239085, 326025, 398475, 512325, 717255, 1195425, 3586275]
  let ys : List ℕ := [
    1, 2, 4, 8, 13, 16, 17, 19, 26, 29, 32, 34,
    38, 52, 58, 68, 76, 104, 116, 136, 152, 208, 221, 232,
    247, 272, 304, 323, 377, 416, 442, 464, 493, 494, 544, 551,
    608, 646, 754, 884, 928, 986, 988, 1102, 1292, 1508, 1768, 1972,
    1976, 2204, 2584, 3016, 3536, 3944, 3952, 4199, 4408, 5168, 6032, 6409,
    7072, 7163, 7888, 7904, 8398, 8816, 9367, 10336, 12064, 12818, 14326, 15776,
    16796, 17632, 18734, 25636, 28652, 33592, 37468, 51272, 57304, 67184, 74936, 102544,
    114608, 121771, 134368, 149872, 205088, 229216, 243542, 299744, 487084, 974168, 1948336, 3896672]
  have proof := product_certificate 3586275 3896672 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<3586275*3896672 then a*b else 0)).sum)).sum = 3680199692 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_17990209036800 : 4131533399 ≤ S1 17990209036800 := by
  let xs : List ℕ := [
    1, 2, 4, 5, 8, 10, 16, 17, 19, 20, 25, 32,
    34, 38, 40, 50, 64, 68, 76, 80, 85, 95, 100, 128,
    136, 152, 160, 170, 190, 200, 256, 272, 304, 320, 323, 340,
    380, 400, 425, 475, 512, 544, 608, 640, 646, 680, 760, 800,
    850, 950, 1088, 1216, 1280, 1292, 1360, 1520, 1600, 1615, 1700, 1900,
    2176, 2432, 2560, 2584, 2720, 3040, 3200, 3230, 3400, 3800, 4352, 4864,
    5168, 5440, 6080, 6400, 6460, 6800, 7600, 8075, 8704, 9728, 10336, 10880,
    12160, 12800, 12920, 13600, 15200, 16150, 20672, 21760, 24320, 25840, 27200, 30400,
    32300, 41344, 43520, 48640, 51680, 54400, 60800, 64600, 82688, 103360, 108800, 121600,
    129200, 165376, 206720, 217600, 243200, 258400, 413440, 516800, 826880, 1033600, 2067200, 4134400]
  let ys : List ℕ := [
    1, 3, 7, 9, 11, 13, 21, 23, 27, 33, 39, 49,
    63, 69, 77, 91, 99, 117, 143, 147, 161, 189, 207, 231,
    253, 273, 297, 299, 351, 429, 441, 483, 539, 621, 637, 693,
    759, 819, 897, 1001, 1127, 1287, 1323, 1449, 1617, 1771, 1911, 2079,
    2093, 2277, 2457, 2691, 3003, 3289, 3381, 3861, 4347, 4851, 5313, 5733,
    6279, 6831, 7007, 8073, 9009, 9867, 10143, 12397, 14553, 14651, 15939, 17199,
    18837, 21021, 23023, 27027, 29601, 30429, 37191, 43953, 47817, 56511, 63063, 69069,
    88803, 111573, 131859, 161161, 189189, 207207, 334719, 395577, 483483, 621621, 1450449, 4351347]
  have proof := product_certificate 4134400 4351347 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<4134400*4351347 then a*b else 0)).sum)).sum = 4131533399 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_20238985166400 : 4607165130 ≤ S1 20238985166400 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 15, 17, 21, 25, 27, 35, 45,
    49, 51, 63, 75, 81, 85, 105, 119, 135, 147, 153, 175,
    189, 225, 243, 245, 255, 315, 357, 405, 425, 441, 459, 525,
    567, 595, 675, 735, 765, 833, 945, 1071, 1215, 1225, 1275, 1323,
    1377, 1575, 1701, 1785, 2025, 2205, 2295, 2499, 2835, 2975, 3213, 3675,
    3825, 3969, 4131, 4165, 4725, 5355, 6075, 6615, 6885, 7497, 8505, 8925,
    9639, 11025, 11475, 11907, 12495, 14175, 16065, 19845, 20655, 20825, 22491, 26775,
    28917, 33075, 34425, 37485, 42525, 48195, 59535, 62475, 67473, 80325, 99225, 103275,
    112455, 144585, 187425, 202419, 240975, 297675, 337365, 562275, 722925, 1012095, 1686825, 5060475]
  let ys : List ℕ := [
    1, 2, 4, 8, 11, 13, 16, 19, 22, 23, 26, 32,
    38, 44, 46, 52, 64, 76, 88, 92, 104, 143, 152, 176,
    184, 208, 209, 247, 253, 286, 299, 304, 352, 368, 416, 418,
    437, 494, 506, 572, 598, 608, 704, 736, 832, 836, 874, 988,
    1012, 1144, 1196, 1216, 1472, 1672, 1748, 1976, 2024, 2288, 2392, 2717,
    3289, 3344, 3496, 3952, 4048, 4576, 4784, 4807, 5434, 5681, 6578, 6688,
    6992, 7904, 8096, 9152, 9568, 9614, 10868, 11362, 13156, 13376, 13984, 15808,
    16192, 19136, 19228, 21736, 22724, 26312, 27968, 38456, 43472, 45448, 52624, 62491,
    76912, 86944, 90896, 105248, 124982, 153824, 173888, 181792, 210496, 249964, 307648, 363584,
    499928, 999856, 1999712, 3999424]
  have proof := product_certificate 5060475 3999424 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<5060475*3999424 then a*b else 0)).sum)).sum = 4607165130 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_24736537425600 : 5044053371 ≤ S1 24736537425600 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 11, 15, 21, 25, 27, 33, 35,
    45, 49, 55, 63, 75, 77, 99, 105, 121, 135, 147, 165,
    175, 189, 225, 231, 245, 275, 297, 315, 363, 385, 441, 495,
    525, 539, 605, 675, 693, 735, 825, 847, 945, 1089, 1155, 1225,
    1323, 1485, 1575, 1617, 1815, 1925, 2079, 2205, 2475, 2541, 2695, 3025,
    3267, 3465, 3675, 4235, 4725, 4851, 5445, 5775, 5929, 6615, 7425, 7623,
    8085, 9075, 10395, 11025, 12705, 13475, 14553, 16335, 17325, 17787, 21175, 22869,
    24255, 27225, 29645, 33075, 38115, 40425, 51975, 53361, 63525, 72765, 81675, 88935,
    114345, 121275, 148225, 160083, 190575, 266805, 363825, 444675, 571725, 800415, 1334025, 4002075]
  let ys : List ℕ := [
    1, 2, 4, 8, 13, 16, 17, 19, 23, 26, 32, 34,
    38, 46, 52, 64, 68, 76, 92, 104, 136, 152, 184, 208,
    221, 247, 272, 299, 304, 323, 368, 391, 416, 437, 442, 494,
    544, 598, 608, 646, 736, 782, 832, 874, 884, 988, 1088, 1196,
    1216, 1292, 1472, 1564, 1748, 1768, 1976, 2392, 2584, 3128, 3496, 3536,
    3952, 4199, 4784, 5083, 5168, 5681, 6256, 6992, 7072, 7429, 7904, 8398,
    9568, 10166, 10336, 11362, 12512, 13984, 14144, 14858, 15808, 16796, 19136, 20332,
    20672, 22724, 25024, 27968, 29716, 33592, 40664, 45448, 59432, 67184, 81328, 90896,
    96577, 118864, 134368, 162656, 181792, 193154, 237728, 268736, 325312, 363584, 386308, 475456,
    772616, 1545232, 3090464, 6180928]
  have proof := product_certificate 4002075 6180928 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<4002075*6180928 then a*b else 0)).sum)).sum = 5044053371 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_27949074753600 : 5998908494 ≤ S1 27949074753600 := by
  let xs : List ℕ := [
    1, 2, 4, 8, 11, 16, 17, 19, 22, 23, 32, 34,
    38, 44, 46, 64, 68, 76, 88, 92, 136, 152, 176, 184,
    187, 209, 253, 272, 304, 323, 352, 368, 374, 391, 418, 437,
    506, 544, 608, 646, 704, 736, 748, 782, 836, 874, 1012, 1088,
    1216, 1292, 1472, 1496, 1564, 1672, 1748, 2024, 2584, 2992, 3128, 3344,
    3496, 3553, 4048, 4301, 4807, 5168, 5984, 6256, 6688, 6992, 7106, 7429,
    8096, 8602, 9614, 10336, 11968, 12512, 13376, 13984, 14212, 14858, 16192, 17204,
    19228, 20672, 25024, 27968, 28424, 29716, 34408, 38456, 56848, 59432, 68816, 76912,
    81719, 113696, 118864, 137632, 153824, 163438, 227392, 237728, 275264, 307648, 326876, 475456,
    653752, 1307504, 2615008, 5230016]
  let ys : List ℕ := [
    1, 3, 5, 7, 9, 13, 15, 21, 25, 27, 29, 35,
    39, 45, 63, 65, 75, 81, 87, 91, 105, 117, 135, 145,
    175, 189, 195, 203, 225, 261, 273, 315, 325, 351, 377, 405,
    435, 455, 525, 567, 585, 609, 675, 725, 783, 819, 945, 975,
    1015, 1053, 1131, 1305, 1365, 1575, 1755, 1827, 1885, 2025, 2175, 2275,
    2349, 2457, 2639, 2835, 2925, 3045, 3393, 3915, 4095, 4725, 5075, 5265,
    5481, 5655, 6525, 6825, 7371, 7917, 8775, 9135, 9425, 10179, 11745, 12285,
    13195, 14175, 15225, 16443, 16965, 19575, 20475, 23751, 26325, 27405, 28275, 30537,
    36855, 39585, 45675, 50895, 58725, 61425, 65975, 71253, 82215, 84825, 118755, 137025,
    152685, 184275, 197925, 213759, 254475, 356265, 411075, 593775, 763425, 1068795, 1781325, 5343975]
  have proof := product_certificate 5230016 5343975 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<5230016*5343975 then a*b else 0)).sum)).sum = 5998908494 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_32607253879200 : 6639893441 ≤ S1 32607253879200 := by
  let xs : List ℕ := [
    1, 3, 9, 11, 13, 17, 19, 23, 27, 33, 39, 51,
    57, 69, 99, 117, 143, 153, 171, 187, 207, 209, 221, 247,
    253, 297, 299, 323, 351, 391, 429, 437, 459, 513, 561, 621,
    627, 663, 741, 759, 897, 969, 1173, 1287, 1311, 1683, 1881, 1989,
    2223, 2277, 2431, 2691, 2717, 2907, 3289, 3519, 3553, 3861, 3933, 4199,
    4301, 4807, 5049, 5083, 5643, 5681, 5967, 6669, 6831, 7293, 7429, 8073,
    8151, 8721, 9867, 10557, 10659, 11799, 12597, 12903, 14421, 15249, 17043, 21879,
    22287, 24453, 29601, 31977, 37791, 38709, 43263, 45747, 46189, 51129, 55913, 62491,
    65637, 66861, 73359, 81719, 88803, 95931, 96577, 113373, 116127, 129789, 137241, 138567,
    153387, 167739, 187473, 200583, 245157, 289731, 415701, 503217, 562419, 735471, 869193, 1062347,
    1247103, 1509651, 1687257, 2206413, 2607579, 3187041, 9561123, 28683369]
  let ys : List ℕ := [
    1, 2, 4, 5, 7, 8, 10, 14, 16, 20, 25, 28,
    29, 32, 35, 40, 49, 50, 56, 58, 70, 80, 98, 100,
    112, 116, 140, 145, 160, 175, 196, 200, 203, 224, 232, 245,
    280, 290, 350, 392, 400, 406, 464, 490, 560, 580, 700, 725,
    784, 800, 812, 928, 980, 1015, 1120, 1160, 1225, 1400, 1421, 1450,
    1568, 1624, 1960, 2030, 2320, 2450, 2800, 2842, 2900, 3248, 3920, 4060,
    4640, 4900, 5075, 5600, 5684, 5800, 6496, 7105, 7840, 8120, 9800, 10150,
    11368, 11600, 14210, 16240, 19600, 20300, 22736, 23200, 28420, 32480, 35525, 39200,
    40600, 45472, 56840, 71050, 81200, 113680, 142100, 162400, 227360, 284200, 568400, 1136800]
  have proof := product_certificate 28683369 1136800 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<28683369*1136800 then a*b else 0)).sum)).sum = 6639893441 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_40477970332800 : 7345714985 ≤ S1 40477970332800 := by
  let xs : List ℕ := [
    1, 2, 4, 8, 11, 13, 16, 17, 19, 22, 26, 32,
    34, 38, 44, 52, 64, 68, 76, 88, 104, 128, 136, 143,
    152, 176, 187, 208, 209, 221, 247, 272, 286, 304, 323, 352,
    374, 416, 418, 442, 494, 544, 572, 608, 646, 704, 748, 832,
    836, 884, 988, 1088, 1144, 1216, 1292, 1408, 1496, 1664, 1672, 1768,
    1976, 2176, 2288, 2431, 2432, 2584, 2717, 2992, 3344, 3536, 3553, 3952,
    4199, 4576, 4862, 5168, 5434, 5984, 6688, 7072, 7106, 7904, 8398, 9152,
    9724, 10336, 10868, 11968, 13376, 14144, 14212, 15808, 16796, 18304, 19448, 20672,
    21736, 23936, 26752, 28288, 28424, 31616, 33592, 38896, 41344, 43472, 46189, 56848,
    67184, 77792, 86944, 92378, 113696, 134368, 155584, 173888, 184756, 227392, 268736, 311168,
    347776, 369512, 454784, 537472, 739024, 1478048, 2956096, 5912192]
  let ys : List ℕ := [
    1, 3, 5, 7, 9, 15, 21, 23, 25, 27, 35, 45,
    49, 63, 69, 75, 81, 105, 115, 135, 147, 161, 175, 189,
    207, 225, 243, 245, 315, 345, 405, 441, 483, 525, 567, 575,
    621, 675, 735, 805, 945, 1035, 1127, 1215, 1225, 1323, 1449, 1575,
    1701, 1725, 1863, 2025, 2205, 2415, 2835, 3105, 3381, 3675, 3969, 4025,
    4347, 4725, 5175, 5589, 5635, 6075, 6615, 7245, 8505, 9315, 10143, 11025,
    11907, 12075, 13041, 14175, 15525, 16905, 19845, 21735, 27945, 28175, 30429, 33075,
    36225, 39123, 42525, 46575, 50715, 59535, 65205, 84525, 91287, 99225, 108675, 139725,
    152145, 195615, 253575, 273861, 297675, 326025, 456435, 760725, 978075, 1369305, 2282175, 6846525]
  have proof := product_certificate 5912192 6846525 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<5912192*6846525 then a*b else 0)).sum)).sum = 7345714985 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_44975522592000 : 7711985592 ≤ S1 44975522592000 := by
  let xs : List ℕ := [
    1, 3, 5, 9, 11, 13, 15, 17, 25, 27, 33, 39,
    45, 51, 55, 65, 75, 85, 99, 117, 125, 135, 143, 153,
    165, 187, 195, 221, 225, 255, 275, 297, 325, 351, 375, 425,
    429, 459, 495, 561, 585, 663, 675, 715, 765, 825, 935, 975,
    1105, 1125, 1275, 1287, 1375, 1485, 1625, 1683, 1755, 1989, 2125, 2145,
    2295, 2431, 2475, 2805, 2925, 3315, 3375, 3575, 3825, 3861, 4125, 4675,
    4875, 5049, 5525, 5967, 6375, 6435, 7293, 7425, 8415, 8775, 9945, 10725,
    11475, 12155, 12375, 14025, 14625, 16575, 17875, 19125, 19305, 21879, 23375, 25245,
    27625, 29835, 32175, 36465, 37125, 42075, 43875, 49725, 53625, 57375, 60775, 65637,
    70125, 82875, 96525, 109395, 126225, 149175, 160875, 182325, 210375, 248625, 303875, 328185,
    482625, 546975, 631125, 745875, 911625, 1640925, 2734875, 8204625]
  let ys : List ℕ := [
    1, 2, 4, 7, 8, 14, 16, 19, 23, 28, 32, 38,
    46, 49, 56, 64, 76, 92, 98, 112, 128, 133, 152, 161,
    184, 196, 224, 256, 266, 304, 322, 368, 392, 437, 448, 532,
    608, 644, 736, 784, 874, 896, 931, 1064, 1127, 1216, 1288, 1472,
    1568, 1748, 1792, 1862, 2128, 2254, 2432, 2576, 2944, 3059, 3136, 3496,
    3724, 4256, 4508, 4864, 5152, 5888, 6118, 6272, 6992, 7448, 8512, 9016,
    10304, 12236, 12544, 13984, 14896, 17024, 18032, 20608, 21413, 24472, 27968, 29792,
    34048, 36064, 41216, 42826, 48944, 55936, 59584, 72128, 85652, 97888, 111872, 119168,
    144256, 171304, 195776, 238336, 288512, 342608, 391552, 685216, 783104, 1370432, 2740864, 5481728]
  have proof := product_certificate 8204625 5481728 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<8204625*5481728 then a*b else 0)).sum)).sum = 7711985592 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_48910880818800 : 8380014567 ≤ S1 48910880818800 := by
  let xs : List ℕ := [
    1, 3, 5, 9, 11, 15, 17, 19, 25, 27, 33, 45,
    51, 55, 57, 75, 81, 85, 95, 99, 135, 153, 165, 171,
    187, 209, 225, 255, 275, 285, 297, 323, 405, 425, 459, 475,
    495, 513, 561, 627, 675, 765, 825, 855, 891, 935, 969, 1045,
    1275, 1377, 1425, 1485, 1539, 1615, 1683, 1881, 2025, 2295, 2475, 2565,
    2805, 2907, 3135, 3553, 3825, 4275, 4455, 4675, 4845, 5049, 5225, 5643,
    6885, 7425, 7695, 8075, 8415, 8721, 9405, 10659, 11475, 12825, 14025, 14535,
    15147, 15675, 16929, 17765, 22275, 24225, 25245, 26163, 28215, 31977, 34425, 38475,
    42075, 43605, 47025, 53295, 72675, 75735, 84645, 88825, 95931, 126225, 130815, 141075,
    159885, 218025, 266475, 287793, 378675, 423225, 479655, 654075, 799425, 1438965, 2398275, 7194825]
  let ys : List ℕ := [
    1, 2, 4, 7, 8, 13, 14, 16, 23, 26, 28, 29,
    46, 49, 52, 56, 58, 91, 92, 98, 104, 112, 116, 161,
    182, 184, 196, 203, 208, 232, 299, 322, 364, 368, 377, 392,
    406, 464, 598, 637, 644, 667, 728, 754, 784, 812, 1127, 1196,
    1274, 1288, 1334, 1421, 1456, 1508, 1624, 2093, 2254, 2392, 2548, 2576,
    2639, 2668, 2842, 3016, 3248, 4186, 4508, 4669, 4784, 5096, 5278, 5336,
    5684, 6032, 8372, 8671, 9016, 9338, 10192, 10556, 10672, 11368, 14651, 16744,
    17342, 18032, 18473, 18676, 21112, 22736, 29302, 32683, 33488, 34684, 36946, 37352,
    42224, 58604, 60697, 65366, 69368, 73892, 74704, 117208, 121394, 130732, 138736, 147784,
    234416, 242788, 261464, 295568, 424879, 485576, 522928, 849758, 971152, 1699516, 3399032, 6798064]
  have proof := product_certificate 7194825 6798064 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<7194825*6798064 then a*b else 0)).sum)).sum = 8380014567 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_55898149507200 : 9564439113 ≤ S1 55898149507200 := by
  let xs : List ℕ := [
    1, 3, 5, 9, 11, 15, 17, 19, 25, 27, 33, 45,
    51, 55, 57, 75, 81, 85, 95, 99, 135, 153, 165, 171,
    187, 209, 225, 255, 275, 285, 297, 323, 405, 425, 459, 475,
    495, 513, 561, 627, 675, 765, 825, 855, 891, 935, 969, 1045,
    1275, 1377, 1425, 1485, 1539, 1615, 1683, 1881, 2025, 2295, 2475, 2565,
    2805, 2907, 3135, 3553, 3825, 4275, 4455, 4675, 4845, 5049, 5225, 5643,
    6885, 7425, 7695, 8075, 8415, 8721, 9405, 10659, 11475, 12825, 14025, 14535,
    15147, 15675, 16929, 17765, 22275, 24225, 25245, 26163, 28215, 31977, 34425, 38475,
    42075, 43605, 47025, 53295, 72675, 75735, 84645, 88825, 95931, 126225, 130815, 141075,
    159885, 218025, 266475, 287793, 378675, 423225, 479655, 654075, 799425, 1438965, 2398275, 7194825]
  let ys : List ℕ := [
    1, 2, 4, 7, 8, 13, 14, 16, 23, 26, 28, 29,
    32, 46, 52, 56, 58, 64, 91, 92, 104, 112, 116, 128,
    161, 182, 184, 203, 208, 224, 232, 299, 322, 364, 368, 377,
    406, 416, 448, 464, 598, 644, 667, 728, 736, 754, 812, 832,
    896, 928, 1196, 1288, 1334, 1456, 1472, 1508, 1624, 1664, 1856, 2093,
    2392, 2576, 2639, 2668, 2912, 2944, 3016, 3248, 3712, 4186, 4669, 4784,
    5152, 5278, 5336, 5824, 6032, 6496, 8372, 8671, 9338, 9568, 10304, 10556,
    10672, 11648, 12064, 12992, 16744, 17342, 18676, 19136, 20608, 21112, 21344, 24128,
    25984, 33488, 34684, 37352, 38272, 42224, 42688, 48256, 60697, 66976, 69368, 74704,
    84448, 85376, 121394, 133952, 138736, 149408, 168896, 242788, 267904, 277472, 298816, 337792,
    485576, 554944, 597632, 971152, 1109888, 1942304, 3884608, 7769216]
  have proof := product_certificate 7194825 7769216 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<7194825*7769216 then a*b else 0)).sum)).sum = 9564439113 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_65214507758400 : 10830649279 ≤ S1 65214507758400 := by
  let xs : List ℕ := [
    1, 3, 9, 11, 13, 17, 19, 23, 27, 33, 39, 51,
    57, 69, 99, 117, 143, 153, 171, 187, 207, 209, 221, 247,
    253, 297, 299, 323, 351, 391, 429, 437, 459, 513, 561, 621,
    627, 663, 741, 759, 897, 969, 1173, 1287, 1311, 1683, 1881, 1989,
    2223, 2277, 2431, 2691, 2717, 2907, 3289, 3519, 3553, 3861, 3933, 4199,
    4301, 4807, 5049, 5083, 5643, 5681, 5967, 6669, 6831, 7293, 7429, 8073,
    8151, 8721, 9867, 10557, 10659, 11799, 12597, 12903, 14421, 15249, 17043, 21879,
    22287, 24453, 29601, 31977, 37791, 38709, 43263, 45747, 46189, 51129, 55913, 62491,
    65637, 66861, 73359, 81719, 88803, 95931, 96577, 113373, 116127, 129789, 137241, 138567,
    153387, 167739, 187473, 200583, 245157, 289731, 415701, 503217, 562419, 735471, 869193, 1062347,
    1247103, 1509651, 1687257, 2206413, 2607579, 3187041, 9561123, 28683369]
  let ys : List ℕ := [
    1, 2, 4, 5, 7, 8, 10, 14, 16, 20, 25, 28,
    29, 32, 35, 40, 49, 50, 56, 58, 64, 70, 80, 98,
    100, 112, 116, 140, 145, 160, 175, 196, 200, 203, 224, 232,
    245, 280, 290, 320, 350, 392, 400, 406, 448, 464, 490, 560,
    580, 700, 725, 784, 800, 812, 928, 980, 1015, 1120, 1160, 1225,
    1400, 1421, 1450, 1568, 1600, 1624, 1856, 1960, 2030, 2240, 2320, 2450,
    2800, 2842, 2900, 3136, 3248, 3920, 4060, 4640, 4900, 5075, 5600, 5684,
    5800, 6496, 7105, 7840, 8120, 9280, 9800, 10150, 11200, 11368, 11600, 12992,
    14210, 15680, 16240, 19600, 20300, 22736, 23200, 28420, 32480, 35525, 39200, 40600,
    45472, 46400, 56840, 64960, 71050, 78400, 81200, 90944, 113680, 142100, 162400, 227360,
    284200, 324800, 454720, 568400, 1136800, 2273600]
  have proof := product_certificate 28683369 2273600 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<28683369*2273600 then a*b else 0)).sum)).sum = 10830649279 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_74530866009600 : 10888652815 ≤ S1 74530866009600 := by
  let xs : List ℕ := [
    1, 3, 7, 9, 11, 13, 17, 19, 21, 27, 33, 39,
    51, 57, 63, 77, 91, 99, 117, 119, 133, 143, 153, 171,
    187, 189, 209, 221, 231, 247, 273, 297, 323, 351, 357, 399,
    429, 459, 513, 561, 627, 663, 693, 741, 819, 969, 1001, 1071,
    1197, 1287, 1309, 1463, 1547, 1683, 1729, 1881, 1989, 2079, 2223, 2261,
    2431, 2457, 2717, 2907, 3003, 3213, 3553, 3591, 3861, 3927, 4199, 4389,
    4641, 5049, 5187, 5643, 5967, 6669, 6783, 7293, 8151, 8721, 9009, 10659,
    11781, 12597, 13167, 13923, 15561, 17017, 19019, 20349, 21879, 24453, 24871, 27027,
    29393, 31977, 35343, 37791, 39501, 41769, 46189, 46683, 51051, 57057, 61047, 65637,
    73359, 74613, 88179, 95931, 113373, 138567, 153153, 171171, 223839, 264537, 323323, 415701,
    459459, 513513, 671517, 793611, 969969, 1247103, 2909907, 8729721]
  let ys : List ℕ := [
    1, 2, 4, 5, 8, 10, 16, 20, 23, 25, 29, 32,
    40, 46, 50, 58, 64, 80, 92, 100, 115, 116, 128, 145,
    160, 184, 200, 230, 232, 256, 290, 320, 368, 400, 460, 464,
    512, 575, 580, 640, 667, 725, 736, 800, 920, 928, 1150, 1160,
    1280, 1334, 1450, 1472, 1600, 1840, 1856, 2300, 2320, 2560, 2668, 2900,
    2944, 3200, 3335, 3680, 3712, 4600, 4640, 5336, 5800, 5888, 6400, 6670,
    7360, 7424, 9200, 9280, 10672, 11600, 11776, 12800, 13340, 14720, 14848, 16675,
    18400, 18560, 21344, 23200, 26680, 29440, 33350, 36800, 37120, 42688, 46400, 53360,
    58880, 66700, 73600, 74240, 85376, 92800, 106720, 133400, 147200, 170752, 185600, 213440,
    266800, 294400, 341504, 371200, 426880, 533600, 853760, 1067200, 1707520, 2134400, 4268800, 8537600]
  have proof := product_certificate 8729721 8537600 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<8729721*8537600 then a*b else 0)).sum)).sum = 10888652815 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem base_83847224260800 : 12147645571 ≤ S1 83847224260800 := by
  let xs : List ℕ := [
    1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16,
    18, 20, 24, 25, 27, 30, 32, 36, 40, 45, 48, 50,
    54, 60, 64, 72, 75, 80, 81, 90, 96, 100, 108, 120,
    135, 144, 150, 160, 162, 180, 192, 200, 216, 225, 240, 243,
    270, 288, 300, 320, 324, 360, 400, 405, 432, 450, 480, 486,
    540, 576, 600, 648, 675, 720, 800, 810, 864, 900, 960, 972,
    1080, 1200, 1215, 1296, 1350, 1440, 1600, 1620, 1728, 1800, 1944, 2025,
    2160, 2400, 2430, 2592, 2700, 2880, 3240, 3600, 3888, 4050, 4320, 4800,
    4860, 5184, 5400, 6075, 6480, 7200, 7776, 8100, 8640, 9720, 10800, 12150,
    12960, 14400, 15552, 16200, 19440, 21600, 24300, 25920, 32400, 38880, 43200, 48600,
    64800, 77760, 97200, 129600, 194400, 388800]
  let ys : List ℕ := [
    1, 7, 11, 13, 17, 19, 23, 29, 77, 91, 119, 133,
    143, 161, 187, 203, 209, 221, 247, 253, 299, 319, 323, 377,
    391, 437, 493, 551, 667, 1001, 1309, 1463, 1547, 1729, 1771, 2093,
    2233, 2261, 2431, 2639, 2717, 2737, 3059, 3289, 3451, 3553, 3857, 4147,
    4199, 4301, 4669, 4807, 5083, 5423, 5681, 6061, 6409, 7163, 7337, 7429,
    8671, 9367, 11339, 12673, 17017, 19019, 23023, 24871, 29029, 29393, 30107, 33649,
    35581, 37961, 39767, 42427, 44863, 46189, 50141, 51359, 52003, 55913, 60697, 62491,
    65569, 70499, 78793, 79373, 81719, 88711, 95381, 96577, 103037, 121771, 124729, 139403,
    147407, 164749, 215441, 323323, 391391, 437437, 493493, 551551, 572033, 667667, 676039, 721259,
    852397, 873103, 975821, 1031849, 1062347, 1153243, 1339481, 1508087, 1621477, 1812239, 2369851, 2800733,
    7436429, 9376367, 11350339, 12685673, 16588957, 19605131, 30808063, 215656441]
  have proof := product_certificate 388800 215656441 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have calcSum : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<388800*215656441 then a*b else 0)).sum)).sum = 12147645571 := by
    dsimp only [xs,ys]; decide +kernel
  rw [calcSum] at proof
  exact proof

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_62_83 : Covered 62 83 :=
  checked_interval 62 83 3780 504 (by decide) (by decide) (by decide)
    base_3780 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_84_119 : Covered 84 119 :=
  checked_interval 84 119 6720 753 (by decide) (by decide) (by decide)
    base_6720 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_120_167 : Covered 120 167 :=
  checked_interval 120 167 13860 1352 (by decide) (by decide) (by decide)
    base_13860 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_168_209 : Covered 168 209 :=
  checked_interval 168 209 27720 2477 (by decide) (by decide) (by decide)
    base_27720 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_210_329 : Covered 210 329 :=
  checked_interval 210 329 43680 3013 (by decide) (by decide) (by decide)
    base_43680 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_330_419 : Covered 330 419 :=
  checked_interval 330 419 98280 5837 (by decide) (by decide) (by decide)
    base_98280 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_420_629 : Covered 420 629 :=
  checked_interval 420 629 166320 9400 (by decide) (by decide) (by decide)
    base_166320 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_630_839 : Covered 630 839 :=
  checked_interval 630 839 393120 16529 (by decide) (by decide) (by decide)
    base_393120 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_840_1259 : Covered 840 1259 :=
  checked_interval 840 1259 665280 24620 (by decide) (by decide) (by decide)
    base_665280 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_1260_1679 : Covered 1260 1679 :=
  checked_interval 1260 1679 1441440 45819 (by decide) (by decide) (by decide)
    base_1441440 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_1680_2309 : Covered 1680 2309 :=
  checked_interval 1680 2309 2162160 61325 (by decide) (by decide) (by decide)
    base_2162160 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_2310_2785 : Covered 2310 2785 :=
  checked_interval 2310 2785 5266800 101572 (by decide) (by decide) (by decide)
    base_5266800 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_2786_3359 : Covered 2786 3359 :=
  checked_interval 2786 3359 7207200 144429 (by decide) (by decide) (by decide)
    base_7207200 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_3360_4619 : Covered 3360 4619 :=
  checked_interval 3360 4619 10810800 193948 (by decide) (by decide) (by decide)
    base_10810800 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_4620_5657 : Covered 4620 5657 :=
  checked_interval 4620 5657 20540520 273632 (by decide) (by decide) (by decide)
    base_20540520 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_5658_6929 : Covered 5658 6929 :=
  checked_interval 5658 6929 31600800 380117 (by decide) (by decide) (by decide)
    base_31600800 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_6930_9239 : Covered 6930 9239 :=
  checked_interval 6930 9239 43243200 518686 (by decide) (by decide) (by decide)
    base_43243200 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_9240_11316 : Covered 9240 11316 :=
  checked_interval 9240 11316 82162080 793434 (by decide) (by decide) (by decide)
    base_82162080 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_11317_13859 : Covered 11317 13859 :=
  checked_interval 11317 13859 122522400 1081317 (by decide) (by decide) (by decide)
    base_122522400 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_13860_17397 : Covered 13860 17397 :=
  checked_interval 13860 17397 183783600 1455286 (by decide) (by decide) (by decide)
    base_183783600 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_17398_21839 : Covered 17398 21839 :=
  checked_interval 17398 21839 294053760 1928388 (by decide) (by decide) (by decide)
    base_294053760 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_21840_26748 : Covered 21840 26748 :=
  checked_interval 21840 26748 465585120 2701364 (by decide) (by decide) (by decide)
    base_465585120 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_26749_32759 : Covered 26749 32759 :=
  checked_interval 26749 32759 698377680 3635208 (by decide) (by decide) (by decide)
    base_698377680 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_32760_36678 : Covered 32760 36678 :=
  checked_interval 32760 36678 1029188160 4561138 (by decide) (by decide) (by decide)
    base_1029188160 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_36679_41066 : Covered 36679 41066 :=
  checked_interval 36679 41066 1286485200 5443382 (by decide) (by decide) (by decide)
    base_1286485200 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_41067_51479 : Covered 41067 51479 :=
  checked_interval 41067 51479 1643241600 6524970 (by decide) (by decide) (by decide)
    base_1643241600 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_51480_65429 : Covered 51480 65429 :=
  checked_interval 51480 65429 2572970400 9088010 (by decide) (by decide) (by decide)
    base_2572970400 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_65430_73763 : Covered 65430 73763 :=
  checked_interval 65430 73763 4227022800 12758540 (by decide) (by decide) (by decide)
    base_4227022800 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_73764_83159 : Covered 73764 83159 :=
  checked_interval 73764 83159 5145940800 14721294 (by decide) (by decide) (by decide)
    base_5145940800 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_83160_99945 : Covered 83160 99945 :=
  checked_interval 83160 99945 6763236480 16898428 (by decide) (by decide) (by decide)
    base_6763236480 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_99946_120119 : Covered 99946 120119 :=
  checked_interval 99946 120119 9777287520 22748801 (by decide) (by decide) (by decide)
    base_9777287520 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_120120_147115 : Covered 120120 147115 :=
  checked_interval 120120 147115 13967553600 31799301 (by decide) (by decide) (by decide)
    base_13967553600 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_147116_180179 : Covered 147116 180179 :=
  checked_interval 147116 180179 20951330400 41175713 (by decide) (by decide) (by decide)
    base_20951330400 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_180180_206559 : Covered 180180 206559 :=
  checked_interval 180180 206559 32125373280 53414414 (by decide) (by decide) (by decide)
    base_32125373280 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_206560_236802 : Covered 206560 236802 :=
  checked_interval 206560 236802 41902660800 66831165 (by decide) (by decide) (by decide)
    base_41902660800 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_236803_271473 : Covered 236803 271473 :=
  checked_interval 236803 271473 55870214400 78322424 (by decide) (by decide) (by decide)
    base_55870214400 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_271474_311219 : Covered 271474 311219 :=
  checked_interval 271474 311219 73329656400 92867398 (by decide) (by decide) (by decide)
    base_73329656400 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_311220_345231 : Covered 311220 345231 :=
  checked_interval 311220 345231 96376119840 112775678 (by decide) (by decide) (by decide)
    base_96376119840 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_345232_382960 : Covered 345232 382960 :=
  checked_interval 345232 382960 107084577600 124849323 (by decide) (by decide) (by decide)
    base_107084577600 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_382961_424813 : Covered 382961 424813 :=
  checked_interval 382961 424813 139675536000 143332611 (by decide) (by decide) (by decide)
    base_139675536000 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_424814_471239 : Covered 424814 471239 :=
  checked_interval 424814 471239 160626866400 173598081 (by decide) (by decide) (by decide)
    base_160626866400 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_471240_524050 : Covered 471240 524050 :=
  checked_interval 471240 524050 214169155200 198374861 (by decide) (by decide) (by decide)
    base_214169155200 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_524051_582779 : Covered 524051 582779 :=
  checked_interval 524051 582779 240940299600 218842138 (by decide) (by decide) (by decide)
    base_240940299600 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_582780_648089 : Covered 582780 648089 :=
  checked_interval 582780 648089 321253732800 282338322 (by decide) (by decide) (by decide)
    base_321253732800 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_648090_720719 : Covered 648090 720719 :=
  checked_interval 648090 720719 419026608000 302517701 (by decide) (by decide) (by decide)
    base_419026608000 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_720720_826240 : Covered 720720 826240 :=
  checked_interval 720720 826240 481880599200 366930556 (by decide) (by decide) (by decide)
    base_481880599200 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_826241_947211 : Covered 826241 947211 :=
  checked_interval 826241 947211 642507465600 449398743 (by decide) (by decide) (by decide)
    base_642507465600 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_947212_1085893 : Covered 947212 1085893 :=
  checked_interval 947212 1085893 879955876800 510133911 (by decide) (by decide) (by decide)
    base_879955876800 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_1085894_1244879 : Covered 1085894 1244879 :=
  checked_interval 1085894 1244879 1124388064800 660981069 (by decide) (by decide) (by decide)
    base_1124388064800 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_1244880_1408839 : Covered 1244880 1408839 :=
  checked_interval 1244880 1408839 1499184086400 754542262 (by decide) (by decide) (by decide)
    base_1499184086400 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_1408840_1498748 : Covered 1408840 1498748 :=
  checked_interval 1408840 1498748 1927522396800 950045496 (by decide) (by decide) (by decide)
    base_1927522396800 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_1498749_1594394 : Covered 1498749 1594394 :=
  checked_interval 1498749 1594394 1927522396800 950045496 (by decide) (by decide) (by decide)
    base_1927522396800 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_1594395_1696144 : Covered 1594395 1696144 :=
  checked_interval 1594395 1696144 2248776129600 1075498332 (by decide) (by decide) (by decide)
    base_2248776129600 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_1696145_1804388 : Covered 1696145 1804388 :=
  checked_interval 1696145 1804388 2810970162000 1127616213 (by decide) (by decide) (by decide)
    base_2810970162000 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_1804389_1919539 : Covered 1804389 1919539 :=
  checked_interval 1804389 1919539 3212537328000 1287496997 (by decide) (by decide) (by decide)
    base_3212537328000 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_1919540_2042039 : Covered 1919540 2042039 :=
  checked_interval 1919540 2042039 3373164194400 1397616148 (by decide) (by decide) (by decide)
    base_3373164194400 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_2042040_2259888 : Covered 2042040 2259888 :=
  checked_interval 2042040 2259888 3855044793600 1485638965 (by decide) (by decide) (by decide)
    base_3855044793600 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_2259889_2500977 : Covered 2259889 2500977 :=
  checked_interval 2259889 2500977 4658179125600 1738774045 (by decide) (by decide) (by decide)
    base_4658179125600 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_2500978_2767786 : Covered 2500978 2767786 :=
  checked_interval 2500978 2767786 6210905500800 1984020529 (by decide) (by decide) (by decide)
    base_6210905500800 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_2767787_3063059 : Covered 2767787 3063059 :=
  checked_interval 2767787 3063059 6746328388800 2276515615 (by decide) (by decide) (by decide)
    base_6746328388800 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_3063060_3329462 : Covered 3063060 3329462 :=
  checked_interval 3063060 3329462 9316358251200 2832578167 (by decide) (by decide) (by decide)
    base_9316358251200 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_3329463_3619034 : Covered 3329463 3619034 :=
  checked_interval 3329463 3619034 10869084626400 2919791783 (by decide) (by decide) (by decide)
    base_10869084626400 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_3619035_3933791 : Covered 3619035 3933791 :=
  checked_interval 3619035 3933791 12850149312000 3104062176 (by decide) (by decide) (by decide)
    base_12850149312000 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_3933792_4275923 : Covered 3933792 4275923 :=
  checked_interval 3933792 4275923 13974537376800 3680199692 (by decide) (by decide) (by decide)
    base_13974537376800 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_4275924_4647811 : Covered 4275924 4647811 :=
  checked_interval 4275924 4647811 17990209036800 4131533399 (by decide) (by decide) (by decide)
    base_17990209036800 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_4647812_5052044 : Covered 4647812 5052044 :=
  checked_interval 4647812 5052044 20238985166400 4607165130 (by decide) (by decide) (by decide)
    base_20238985166400 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_5052045_5491434 : Covered 5052045 5491434 :=
  checked_interval 5052045 5491434 24736537425600 5044053371 (by decide) (by decide) (by decide)
    base_24736537425600 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_5491435_5969039 : Covered 5491435 5969039 :=
  checked_interval 5491435 5969039 27949074753600 5998908494 (by decide) (by decide) (by decide)
    base_27949074753600 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_5969040_6366729 : Covered 5969040 6366729 :=
  checked_interval 5969040 6366729 32607253879200 6639893441 (by decide) (by decide) (by decide)
    base_32607253879200 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_6366730_6790916 : Covered 6366730 6790916 :=
  checked_interval 6366730 6790916 40477970332800 7345714985 (by decide) (by decide) (by decide)
    base_40477970332800 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_6790917_7243364 : Covered 6790917 7243364 :=
  checked_interval 6790917 7243364 44975522592000 7711985592 (by decide) (by decide) (by decide)
    base_44975522592000 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_7243365_7725956 : Covered 7243365 7725956 :=
  checked_interval 7243365 7725956 48910880818800 8380014567 (by decide) (by decide) (by decide)
    base_48910880818800 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_7725957_8240701 : Covered 7725957 8240701 :=
  checked_interval 7725957 8240701 55898149507200 9564439113 (by decide) (by decide) (by decide)
    base_55898149507200 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_8240702_8789742 : Covered 8240702 8789742 :=
  checked_interval 8240702 8789742 65214507758400 10830649279 (by decide) (by decide) (by decide)
    base_65214507758400 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_8789743_9375362 : Covered 8789743 9375362 :=
  checked_interval 8789743 9375362 74530866009600 10888652815 (by decide) (by decide) (by decide)
    base_74530866009600 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem span_9375363_10000000 : Covered 9375363 10000000 :=
  checked_interval 9375363 10000000 83847224260800 12147645571 (by decide) (by decide) (by decide)
    base_83847224260800 (by decide +kernel)

private theorem span_62_119 : Covered 62 119 :=
  join_intervals 62 83 119 span_62_83 span_84_119

private theorem span_120_209 : Covered 120 209 :=
  join_intervals 120 167 209 span_120_167 span_168_209

private theorem span_62_209 : Covered 62 209 :=
  join_intervals 62 119 209 span_62_119 span_120_209

private theorem span_210_419 : Covered 210 419 :=
  join_intervals 210 329 419 span_210_329 span_330_419

private theorem span_630_1259 : Covered 630 1259 :=
  join_intervals 630 839 1259 span_630_839 span_840_1259

private theorem span_420_1259 : Covered 420 1259 :=
  join_intervals 420 629 1259 span_420_629 span_630_1259

private theorem span_210_1259 : Covered 210 1259 :=
  join_intervals 210 419 1259 span_210_419 span_420_1259

private theorem span_62_1259 : Covered 62 1259 :=
  join_intervals 62 209 1259 span_62_209 span_210_1259

private theorem span_1260_2309 : Covered 1260 2309 :=
  join_intervals 1260 1679 2309 span_1260_1679 span_1680_2309

private theorem span_2786_4619 : Covered 2786 4619 :=
  join_intervals 2786 3359 4619 span_2786_3359 span_3360_4619

private theorem span_2310_4619 : Covered 2310 4619 :=
  join_intervals 2310 2785 4619 span_2310_2785 span_2786_4619

private theorem span_1260_4619 : Covered 1260 4619 :=
  join_intervals 1260 2309 4619 span_1260_2309 span_2310_4619

private theorem span_4620_6929 : Covered 4620 6929 :=
  join_intervals 4620 5657 6929 span_4620_5657 span_5658_6929

private theorem span_9240_13859 : Covered 9240 13859 :=
  join_intervals 9240 11316 13859 span_9240_11316 span_11317_13859

private theorem span_6930_13859 : Covered 6930 13859 :=
  join_intervals 6930 9239 13859 span_6930_9239 span_9240_13859

private theorem span_4620_13859 : Covered 4620 13859 :=
  join_intervals 4620 6929 13859 span_4620_6929 span_6930_13859

private theorem span_1260_13859 : Covered 1260 13859 :=
  join_intervals 1260 4619 13859 span_1260_4619 span_4620_13859

private theorem span_62_13859 : Covered 62 13859 :=
  join_intervals 62 1259 13859 span_62_1259 span_1260_13859

private theorem span_13860_21839 : Covered 13860 21839 :=
  join_intervals 13860 17397 21839 span_13860_17397 span_17398_21839

private theorem span_21840_32759 : Covered 21840 32759 :=
  join_intervals 21840 26748 32759 span_21840_26748 span_26749_32759

private theorem span_13860_32759 : Covered 13860 32759 :=
  join_intervals 13860 21839 32759 span_13860_21839 span_21840_32759

private theorem span_32760_41066 : Covered 32760 41066 :=
  join_intervals 32760 36678 41066 span_32760_36678 span_36679_41066

private theorem span_51480_73763 : Covered 51480 73763 :=
  join_intervals 51480 65429 73763 span_51480_65429 span_65430_73763

private theorem span_41067_73763 : Covered 41067 73763 :=
  join_intervals 41067 51479 73763 span_41067_51479 span_51480_73763

private theorem span_32760_73763 : Covered 32760 73763 :=
  join_intervals 32760 41066 73763 span_32760_41066 span_41067_73763

private theorem span_13860_73763 : Covered 13860 73763 :=
  join_intervals 13860 32759 73763 span_13860_32759 span_32760_73763

private theorem span_73764_99945 : Covered 73764 99945 :=
  join_intervals 73764 83159 99945 span_73764_83159 span_83160_99945

private theorem span_120120_180179 : Covered 120120 180179 :=
  join_intervals 120120 147115 180179 span_120120_147115 span_147116_180179

private theorem span_99946_180179 : Covered 99946 180179 :=
  join_intervals 99946 120119 180179 span_99946_120119 span_120120_180179

private theorem span_73764_180179 : Covered 73764 180179 :=
  join_intervals 73764 99945 180179 span_73764_99945 span_99946_180179

private theorem span_180180_236802 : Covered 180180 236802 :=
  join_intervals 180180 206559 236802 span_180180_206559 span_206560_236802

private theorem span_271474_345231 : Covered 271474 345231 :=
  join_intervals 271474 311219 345231 span_271474_311219 span_311220_345231

private theorem span_236803_345231 : Covered 236803 345231 :=
  join_intervals 236803 271473 345231 span_236803_271473 span_271474_345231

private theorem span_180180_345231 : Covered 180180 345231 :=
  join_intervals 180180 236802 345231 span_180180_236802 span_236803_345231

private theorem span_73764_345231 : Covered 73764 345231 :=
  join_intervals 73764 180179 345231 span_73764_180179 span_180180_345231

private theorem span_13860_345231 : Covered 13860 345231 :=
  join_intervals 13860 73763 345231 span_13860_73763 span_73764_345231

private theorem span_62_345231 : Covered 62 345231 :=
  join_intervals 62 13859 345231 span_62_13859 span_13860_345231

private theorem span_345232_424813 : Covered 345232 424813 :=
  join_intervals 345232 382960 424813 span_345232_382960 span_382961_424813

private theorem span_424814_524050 : Covered 424814 524050 :=
  join_intervals 424814 471239 524050 span_424814_471239 span_471240_524050

private theorem span_345232_524050 : Covered 345232 524050 :=
  join_intervals 345232 424813 524050 span_345232_424813 span_424814_524050

private theorem span_524051_648089 : Covered 524051 648089 :=
  join_intervals 524051 582779 648089 span_524051_582779 span_582780_648089

private theorem span_720720_947211 : Covered 720720 947211 :=
  join_intervals 720720 826240 947211 span_720720_826240 span_826241_947211

private theorem span_648090_947211 : Covered 648090 947211 :=
  join_intervals 648090 720719 947211 span_648090_720719 span_720720_947211

private theorem span_524051_947211 : Covered 524051 947211 :=
  join_intervals 524051 648089 947211 span_524051_648089 span_648090_947211

private theorem span_345232_947211 : Covered 345232 947211 :=
  join_intervals 345232 524050 947211 span_345232_524050 span_524051_947211

private theorem span_947212_1244879 : Covered 947212 1244879 :=
  join_intervals 947212 1085893 1244879 span_947212_1085893 span_1085894_1244879

private theorem span_1408840_1594394 : Covered 1408840 1594394 :=
  join_intervals 1408840 1498748 1594394 span_1408840_1498748 span_1498749_1594394

private theorem span_1244880_1594394 : Covered 1244880 1594394 :=
  join_intervals 1244880 1408839 1594394 span_1244880_1408839 span_1408840_1594394

private theorem span_947212_1594394 : Covered 947212 1594394 :=
  join_intervals 947212 1244879 1594394 span_947212_1244879 span_1244880_1594394

private theorem span_1594395_1804388 : Covered 1594395 1804388 :=
  join_intervals 1594395 1696144 1804388 span_1594395_1696144 span_1696145_1804388

private theorem span_1919540_2259888 : Covered 1919540 2259888 :=
  join_intervals 1919540 2042039 2259888 span_1919540_2042039 span_2042040_2259888

private theorem span_1804389_2259888 : Covered 1804389 2259888 :=
  join_intervals 1804389 1919539 2259888 span_1804389_1919539 span_1919540_2259888

private theorem span_1594395_2259888 : Covered 1594395 2259888 :=
  join_intervals 1594395 1804388 2259888 span_1594395_1804388 span_1804389_2259888

private theorem span_947212_2259888 : Covered 947212 2259888 :=
  join_intervals 947212 1594394 2259888 span_947212_1594394 span_1594395_2259888

private theorem span_345232_2259888 : Covered 345232 2259888 :=
  join_intervals 345232 947211 2259888 span_345232_947211 span_947212_2259888

private theorem span_2259889_2767786 : Covered 2259889 2767786 :=
  join_intervals 2259889 2500977 2767786 span_2259889_2500977 span_2500978_2767786

private theorem span_2767787_3329462 : Covered 2767787 3329462 :=
  join_intervals 2767787 3063059 3329462 span_2767787_3063059 span_3063060_3329462

private theorem span_2259889_3329462 : Covered 2259889 3329462 :=
  join_intervals 2259889 2767786 3329462 span_2259889_2767786 span_2767787_3329462

private theorem span_3329463_3933791 : Covered 3329463 3933791 :=
  join_intervals 3329463 3619034 3933791 span_3329463_3619034 span_3619035_3933791

private theorem span_4275924_5052044 : Covered 4275924 5052044 :=
  join_intervals 4275924 4647811 5052044 span_4275924_4647811 span_4647812_5052044

private theorem span_3933792_5052044 : Covered 3933792 5052044 :=
  join_intervals 3933792 4275923 5052044 span_3933792_4275923 span_4275924_5052044

private theorem span_3329463_5052044 : Covered 3329463 5052044 :=
  join_intervals 3329463 3933791 5052044 span_3329463_3933791 span_3933792_5052044

private theorem span_2259889_5052044 : Covered 2259889 5052044 :=
  join_intervals 2259889 3329462 5052044 span_2259889_3329462 span_3329463_5052044

private theorem span_5052045_5969039 : Covered 5052045 5969039 :=
  join_intervals 5052045 5491434 5969039 span_5052045_5491434 span_5491435_5969039

private theorem span_6366730_7243364 : Covered 6366730 7243364 :=
  join_intervals 6366730 6790916 7243364 span_6366730_6790916 span_6790917_7243364

private theorem span_5969040_7243364 : Covered 5969040 7243364 :=
  join_intervals 5969040 6366729 7243364 span_5969040_6366729 span_6366730_7243364

private theorem span_5052045_7243364 : Covered 5052045 7243364 :=
  join_intervals 5052045 5969039 7243364 span_5052045_5969039 span_5969040_7243364

private theorem span_7243365_8240701 : Covered 7243365 8240701 :=
  join_intervals 7243365 7725956 8240701 span_7243365_7725956 span_7725957_8240701

private theorem span_8789743_10000000 : Covered 8789743 10000000 :=
  join_intervals 8789743 9375362 10000000 span_8789743_9375362 span_9375363_10000000

private theorem span_8240702_10000000 : Covered 8240702 10000000 :=
  join_intervals 8240702 8789742 10000000 span_8240702_8789742 span_8789743_10000000

private theorem span_7243365_10000000 : Covered 7243365 10000000 :=
  join_intervals 7243365 8240701 10000000 span_7243365_8240701 span_8240702_10000000

private theorem span_5052045_10000000 : Covered 5052045 10000000 :=
  join_intervals 5052045 7243364 10000000 span_5052045_7243364 span_7243365_10000000

private theorem span_2259889_10000000 : Covered 2259889 10000000 :=
  join_intervals 2259889 5052044 10000000 span_2259889_5052044 span_5052045_10000000

private theorem span_345232_10000000 : Covered 345232 10000000 :=
  join_intervals 345232 2259888 10000000 span_345232_2259888 span_2259889_10000000

private theorem span_62_10000000 : Covered 62 10000000 :=
  join_intervals 62 345231 10000000 span_62_345231 span_345232_10000000

end FiniteDivisors

theorem OMA.solution : OMA.R_oeis_a141406_R1_H2_R2.H1 := by
  intro k square upper _
  have lower : 62 ≤ k := by
    by_contra! h
    have bound : k*k ≤ 61*61 := Nat.mul_self_le_mul_self (by omega)
    omega
  exact FiniteDivisors.span_62_10000000 k lower upper
