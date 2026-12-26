import OMAStatements.S_oeis_a141406
import Mathlib.Algebra.Order.Chebyshev

-- Credit: @rongou
-- A pair of disjoint lists of primes supplies a strict-divisor witness by
-- Cauchy-Schwarz on dyadic intervals. The infinite hypothesis concerns
-- ordinary primorials and the divisor count only. The finite hypotheses
-- correspond to the two independently certified ranges in the project notes.
namespace OMA.R_oeis_a141406_R2
open OMA.S_oeis_a141406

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

theorem scale_lower (q B : ℕ) (hq : 0<q) (hB : 0<B) : q*S1 B≤S1 (q*q*B) := by
  let ds := B.divisors.filter (fun d => d*d<B)
  let m (d : ℕ) := q*d
  have inj : Set.InjOn m ↑ds := fun _ _ _ _ he => Nat.mul_left_cancel hq he
  have sub : ds.image m ⊆ (q*q*B).divisors.filter (fun x => x*x<q*q*B) := by
    rintro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨dv,lt⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (by simp) (Nat.dvd_of_mem_divisors dv),by positivity⟩,?_⟩
    have hi := Nat.mul_lt_mul_of_pos_left lt (Nat.mul_pos hq hq)
    dsimp [m]; nlinarith
  have lower := Finset.sum_le_sum_of_subset_of_nonneg (f:=id) sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image inj] at lower
  change q*(∑ d∈ds,d)≤_
  simpa only [Finset.mul_sum,m,id_eq,S1] using lower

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

theorem centered_nonsquare (B : ℕ) (nonsq : ∀ d : ℕ, d*d ≠ B) :
    2*S1 B = ∑ d∈B.divisors, min d (B/d) := by
  let f (d : ℕ) := if d*d<B then d else 0
  have cut : S1 B=∑ d∈B.divisors,f d := by simp only [S1,Finset.sum_filter,f]
  have symm : (∑ d∈B.divisors,f (B/d))=∑ d∈B.divisors,f d := Nat.sum_div_divisors _ _
  calc 2*S1 B = (∑ d∈B.divisors,f d)+(∑ d∈B.divisors,f (B/d)) := by rw [cut,symm]; omega
       _ = ∑ d∈B.divisors, (f d+f (B/d)) := Finset.sum_add_distrib.symm
       _ = _ := by
        apply Finset.sum_congr rfl
        intro d hd
        let e := B/d
        have eq : e*d=B := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
        have dp := Nat.pos_of_mem_divisors hd
        have ep : 0<e := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
          (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
        change f d+f e = min d e
        rcases lt_trichotomy d e with lt|same|gt
        · have low : d*d<B := eq ▸ Nat.mul_lt_mul_of_pos_right lt dp
          have high : B≤e*e := eq ▸ Nat.mul_le_mul_left e lt.le
          simp only [f,if_pos low,if_neg high.not_gt,add_zero,min_eq_left lt.le]
        · exact False.elim (nonsq d (by simpa [←same] using eq))
        · have low : e*e<B := eq ▸ Nat.mul_lt_mul_of_pos_left gt ep
          have high : B≤d*d := eq ▸ Nat.mul_le_mul_right d gt.le
          simp only [f,if_pos low,if_neg high.not_gt,zero_add,min_eq_right gt.le]

theorem collision_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (inc : ∀ x∈s, f x∈t) :
    s.card^2 ≤ t.card * ((s ×ˢ s).filter (fun z => f z.1=f z.2)).card := by
  classical
  let pairs := (s ×ˢ s).filter (fun z => f z.1=f z.2)
  let fiber (b : β) := s.filter (fun x => f x=b)
  have count : s.card=∑ b∈t,(fiber b).card := Finset.card_eq_sum_card_fiberwise inc
  have mem {z : α×α} (hz : z∈pairs) : z.1∈s := (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  have counts : pairs.card=∑ b∈t,(fiber b).card^2 := by
    rw [Finset.card_eq_sum_card_fiberwise (t:=t) (f:=fun z : α×α => f z.1) (fun z h => inc z.1 (mem h))]
    apply Finset.sum_congr rfl
    intro b _
    have eq : pairs.filter (fun z => f z.1=b)=fiber b ×ˢ fiber b := by
      ext z
      simp only [pairs,fiber,Finset.mem_product,Finset.mem_filter]
      grind
    rw [eq,Finset.card_product,pow_two]
  change s.card^2 ≤ t.card*pairs.card
  rw [count,counts]
  exact sq_sum_le_card_mul_sum_sq

private theorem bin_bound {a b : ℕ} (hb : 0<b) (eq : Nat.log 2 a=Nat.log 2 b) : a≤2*b := by
  have ab := Nat.lt_pow_succ_log_self (by decide : 1<2) a
  rw [eq,pow_succ] at ab
  have bp := Nat.pow_log_le_self 2 hb.ne'
  omega

theorem paired_lower {α : Type*} [DecidableEq α] (s : Finset α) (a c : α → ℕ)
    (A C : ℕ) (ap : 0<A) (cp : 0<C) (cop : A.Coprime C) (nonsq : ∀ d : ℕ, d*d≠A*C)
    (adiv : ∀ i∈s,a i∣A) (cdiv : ∀ i∈s,c i∣C)
    (injA : Set.InjOn a ↑s) (injC : Set.InjOn c ↑s)
    (le : ∀ i∈s,a i ≤ c i) (slope : ∀ i∈s,c i*A ≤ a i*C) :
    A*s.card^2 ≤ 4*(Nat.log 2 A+1)*S1 (A*C) := by
  classical
  let hb := Nat.log 2 A+1
  let f (i : α) := Nat.log 2 (a i)
  let pairs := (s ×ˢ s).filter (fun z => f z.1=f z.2)
  let v (z : α × α) := a z.1*(C / c z.2)
  let w (d : ℕ) := min d (A*C/d)
  have coll : s.card^2 ≤ hb*pairs.card := by
    have := collision_count s (Finset.range hb) f (fun i h => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_of_dvd ap (adiv i h)))))
    simpa only [Finset.card_range] using this
  have parts {z : α×α} (h : z∈pairs) : z.1∈s ∧ z.2∈s := Finset.mem_product.mp (Finset.mem_filter.mp h).1
  have apos {i : α} (h : i∈s) := Nat.pos_of_dvd_of_pos (adiv i h) ap
  have cpos {i : α} (h : i∈s) := Nat.pos_of_dvd_of_pos (cdiv i h) cp
  have gcdA {z : α×α} (h : z∈pairs) : (v z).gcd A = a z.1 := by
    obtain ⟨hx,hy⟩ := parts h
    have g := (cop.symm.coprime_dvd_left (Nat.div_dvd_of_dvd (cdiv _ hy))).gcd_mul_right_cancel (a z.1)
    exact g.trans (Nat.gcd_eq_left (adiv _ hx))
  have inj : Set.InjOn v ↑pairs := by
    intro z hz t ht same
    have ae := (gcdA hz).symm.trans ((congrArg (fun n => n.gcd A) same).trans (gcdA ht))
    have ze := injA (parts hz).1 (parts ht).1 ae
    change a z.1*(C / c z.2)=a t.1*(C / c t.2) at same
    rw [ae] at same
    have de := Nat.mul_left_cancel (apos (parts ht).1) same
    have ce := (Nat.div_div_self (cdiv _ (parts hz).2) cp.ne').symm.trans
      ((congrArg (fun n => C/n) de).trans (Nat.div_div_self (cdiv _ (parts ht).2) cp.ne'))
    exact Prod.ext ze (injC (parts hz).2 (parts ht).2 ce)
  have belongs : pairs.image v ⊆ (A*C).divisors := by
    rintro d hd
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hx,hy⟩ := parts hz
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (adiv _ hx) (Nat.div_dvd_of_dvd (cdiv _ hy)),(Nat.mul_pos ap cp).ne'⟩
  have lower {z : α×α} (hz : z∈pairs) : A≤2*w (v z) := by
    obtain ⟨hx,hy⟩ := parts hz
    have cell := (Finset.mem_filter.mp hz).2
    have xy := bin_bound (apos hy) cell
    have yx := bin_bound (apos hx) cell.symm
    let l := A/a z.1
    let r := C/c z.2
    have ll : a z.1*l=A := Nat.mul_div_cancel' (adiv _ hx)
    have rr : c z.2*r=C := Nat.mul_div_cancel' (cdiv _ hy)
    have mid : A ≤ a z.2*r := by
      apply Nat.le_of_mul_le_mul_left _ (cpos hy)
      calc c z.2*A ≤ a z.2*C := slope _ hy
           _ = c z.2*(a z.2*r) := by rw [←rr]; ring
    have vl : A≤2*v z := by
      calc A ≤ a z.2*r := mid
           _ ≤ (2*a z.1)*r := Nat.mul_le_mul_right _ yx
           _ = 2*v z := by dsimp [v,r]; ring
    have ma : A*C=(l*c z.2)*v z := by
      change A*C = (l*c z.2)*(a z.1*r)
      calc A*C = (a z.1*l)*(c z.2*r) := congrArg₂ (·*·) ll.symm rr.symm
           _ = _ := by ring
    have vp : 0 < v z := Nat.mul_pos (apos hx) (Nat.pos_of_mul_pos_left (rr ▸ cp))
    have comp : A*C/v z=l*c z.2 := by rw [ma,Nat.mul_div_cancel _ vp]
    have vr : A ≤ 2*(A*C/v z) := by
      rw [comp,←ll]
      have ac : a z.1≤2*c z.2 := xy.trans (Nat.mul_le_mul_left 2 (le _ hy))
      calc a z.1*l ≤ (2*c z.2)*l := Nat.mul_le_mul_right _ ac
           _ = _ := by ring
    dsimp only [w]
    rcases le_total (v z) (A*C/v z) with lt|lt
    · simpa only [min_eq_left lt] using vl
    · simpa only [min_eq_right lt] using vr
  have injection_sum := Finset.sum_le_sum_of_subset_of_nonneg (f:=w) belongs (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image inj] at injection_sum
  have mass : A*pairs.card ≤ 2*(∑ d∈(A*C).divisors,w d) := calc
    A*pairs.card = ∑ _∈pairs, A := by simp [Nat.mul_comm]
    _ ≤ ∑ z∈pairs, 2*w (v z) := Finset.sum_le_sum (fun _ h => lower h)
    _ = 2*(∑ z∈pairs, w (v z)) := (Finset.mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left 2 injection_sum
  change A*pairs.card ≤ 2*(∑ d∈(A*C).divisors,min d (A*C/d)) at mass
  rw [←centered_nonsquare (A*C) nonsq] at mass
  change A*s.card^2 ≤ 4*hb*S1 (A*C)
  calc A*s.card^2 ≤ A*(hb*pairs.card) := Nat.mul_le_mul_left A coll
       _ = hb*(A*pairs.card) := by ring
       _ ≤ hb*(2*(2*S1 (A*C))) := Nat.mul_le_mul_left hb mass
       _ = _ := by ring

private theorem subset_product_inj {s : Finset ℕ} {p : ℕ→ℕ} (hp : ∀ i, (p i).Prime)
    (pi : Function.Injective p) :
    Set.InjOn (fun u : Finset ℕ => ∏ i∈u, p i) ↑s.powerset := by
  have mem (i : ℕ) (t : Finset ℕ) : p i∣∏ j∈t,p j ↔ i∈t := by
    rw [(Nat.prime_iff.mp (hp i)).dvd_finsetProd_iff]
    constructor
    · rintro ⟨j,hj,d⟩
      exact pi ((Nat.prime_dvd_prime_iff_eq (hp _) (hp _)).mp d) ▸ hj
    · intro hi
      exact ⟨i,hi,dvd_refl _⟩
  intro u _ v _ eq
  change (∏ i∈u,p i)=(∏ i∈v,p i) at eq
  ext i
  rw [←mem i u,←mem i v,eq]

private theorem prime_product_squarefree (s : Finset ℕ) (p : ℕ→ℕ) (hp : ∀ i, (p i).Prime)
    (pi : Function.Injective p) : Squarefree (∏ i∈s,p i) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ ne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp i) (hp j)).mpr (fun eq => ne (pi eq)))
  · exact fun i _ => (Nat.prime_iff.mp (hp i)).squarefree

theorem prime_blocks (s : Finset ℕ) (nonempty : s.Nonempty) (p q : ℕ→ℕ)
    (pp : ∀ i, (p i).Prime) (qp : ∀ i, (q i).Prime)
    (pi : Function.Injective p) (qi : Function.Injective q)
    (disj : ∀ i∈s,∀ j∈s,p i≠q j) (order : ∀ i∈s,p i≤q i) :
    let A := ∏ i∈s,p i
    let C := ∏ i∈s,q i
    A*4^s.card ≤ 4*(Nat.log 2 A+1)*S1 (A*C) := by
  let a (u : Finset ℕ) := ∏ i∈u,p i
  let c (u : Finset ℕ) := ∏ i∈u,q i
  let A := a s
  let C := c s
  have ha : 0<A := Finset.prod_pos (fun i _ => (pp i).pos)
  have hc : 0<C := Finset.prod_pos (fun i _ => (qp i).pos)
  have cop : A.Coprime C := Nat.coprime_prod_left_iff.mpr (fun i hi =>
    Nat.coprime_prod_right_iff.mpr (fun j hj => (Nat.coprime_primes (pp i) (qp j)).mpr (disj i hi j hj)))
  have sq : Squarefree (A*C) := squarefree_mul_iff.mpr ⟨Nat.coprime_iff_isRelPrime.mp cop,
    prime_product_squarefree s p pp pi,prime_product_squarefree s q qp qi⟩
  have nonsq (d : ℕ) : d*d≠A*C := by
    intro eq
    have one : d=1 := Nat.isUnit_iff.mp (sq d (dvd_of_eq eq))
    obtain ⟨i,hi⟩ := nonempty
    have dv : p i∣A*C := (Finset.dvd_prod_of_mem p hi).trans (dvd_mul_right A C)
    rw [←eq,one,one_mul] at dv
    exact (pp i).not_dvd_one dv
  have small {u : Finset ℕ} (hu : u⊆s) : a u≤c u := Finset.prod_le_prod' (fun i hi => order i (hu hi))
  have slope (u : Finset ℕ) (h : u∈s.powerset) : c u*A ≤ a u*C := by
    have sub := Finset.mem_powerset.mp h
    have ab : a (s\u)*a u=A := Finset.prod_sdiff sub
    have cb : c (s\u)*c u=C := Finset.prod_sdiff sub
    have bound := Nat.mul_le_mul_left (a u*c u) (small (show s\u⊆s from Finset.sdiff_subset))
    rw [←ab,←cb]
    nlinarith only [bound]
  have lower := paired_lower s.powerset a c A C ha hc cop nonsq
    (fun u h => Finset.prod_dvd_prod_of_subset u s p (Finset.mem_powerset.mp h))
    (fun u h => Finset.prod_dvd_prod_of_subset u s q (Finset.mem_powerset.mp h))
    (subset_product_inj pp pi) (subset_product_inj qp qi) (fun _ h => small (Finset.mem_powerset.mp h)) slope
  change A*4^s.card ≤ 4*(Nat.log 2 A+1)*S1 (A*C)
  have pow : (2^s.card : ℕ)^2 = 4^s.card := by
    rw [←pow_mul,show s.card*2=2*s.card by omega,pow_mul]
    rfl
  simpa only [Finset.card_powerset,pow] using lower

theorem alternating_prime_lower (m : ℕ) (hm : 0 < m) :
    let A := ∏ i∈Finset.range m, Nat.nth Nat.Prime (2*i)
    let C := ∏ i∈Finset.range m, Nat.nth Nat.Prime (2*i+1)
    A*4^m ≤ 4*(Nat.log 2 A+1)*S1 (A*C) := by
  let p := Nat.nth Nat.Prime
  have mono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have lower := prime_blocks (Finset.range m) ⟨0,Finset.mem_range.mpr hm⟩
    (fun i => p (2*i)) (fun i => p (2*i+1))
    (fun _ => Nat.prime_nth_prime _) (fun _ => Nat.prime_nth_prime _)
    (fun _ _ h => by have := mono.injective h; omega) (fun _ _ h => by have := mono.injective h; omega)
    (fun i _ j _ h => by have := mono.injective h; omega) (fun i _ => mono.monotone (by omega))
  simpa only [Finset.card_range] using lower

theorem dominate_from_base (k B : ℕ) (hk : 0<k) (bp : 0<B) (sm : B<k*k)
    (norm : B*((k*k).divisors.card+1)^2 ≤ (S1 B)^2) :
    ∃ t : ℕ, 1≤t ∧ t<k*k ∧ S2 (k*k)≤S1 t := by
  let q := (((k*k-1)/B).sqrt)
  let T := (k*k).divisors.card+1
  have qpos : 0<q := Nat.sqrt_pos.mpr ((Nat.le_div_iff_mul_le bp).2 (by simpa using (show B≤k*k-1 by omega)))
  have lower : q*q*B ≤ k*k-1 := (Nat.le_div_iff_mul_le bp).1 (Nat.sqrt_le _)
  have jump : k*k-1 < ((q+1)*(q+1))*B := (Nat.div_lt_iff_lt_mul bp).1 (Nat.lt_succ_sqrt _)
  have cap : k*k ≤ (2*q)*(2*q)*B :=
    (show k*k ≤ ((q+1)*(q+1))*B by omega).trans (Nat.mul_le_mul_right B (Nat.mul_self_le_mul_self (by omega)))
  have norm' : B*(T*T) ≤ (S1 B)*(S1 B) := by simpa only [sq,T] using norm
  have sqbound : (k*T)*(k*T) ≤ (2*q*S1 B)*(2*q*S1 B) := by
    calc (k*T)*(k*T) = (k*k)*(T*T) := by ring
         _ ≤ ((2*q)*(2*q)*B)*(T*T) := Nat.mul_le_mul_right _ cap
         _ = ((2*q)*(2*q))*(B*(T*T)) := by ring
         _ ≤ ((2*q)*(2*q))*((S1 B)*(S1 B)) := Nat.mul_le_mul_left _ norm'
         _ = _ := by ring
  have upper := (square_upper k hk).trans (Nat.mul_self_le_mul_self_iff.mp sqbound)
  have linear : S2 (k*k) ≤ q*S1 B := Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc] using upper) (by decide : 0<2)
  exact ⟨q*q*B,Nat.mul_pos (Nat.mul_pos qpos qpos) bp,by omega,linear.trans (scale_lower q B qpos bp)⟩

theorem normal_from_pairs (A C h n t v : ℕ) (hh : 0<h)
    (mass : A*n ≤ 4*h*v) (count : 16*h^2*C*t^2 ≤ A*n^2) :
    (A*C)*t^2 ≤ v^2 := by
  have d := Nat.mul_le_mul_left A count
  have first := Nat.mul_self_le_mul_self mass
  have e : (16*h^2)*((A*C)*t^2) ≤ (16*h^2)*v^2 := calc
    _ = A*(16*h^2*C*t^2) := by ring
    _ ≤ A*(A*n^2) := d
    _ = (A*n)*(A*n) := by ring
    _ ≤ (4*h*v)*(4*h*v) := first
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left e (by positivity)

-- The bounded-divisor enumeration and record comparison follow the merged
-- reduction oeis-a141406.R1.H2.R2.
private theorem strict_le_inclusive (n : ℕ) : S1 n ≤ S2 n := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨hdiv, hlt⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hdiv, hlt.le⟩
  · intros
    omega

private theorem sums_eq_of_not_square {n : ℕ} (h : ¬ ∃ k : ℕ, k * k = n) :
    S2 n = S1 n := by
  unfold S1 S2
  congr 1
  ext d
  simp only [Finset.mem_filter]
  exact and_congr_right (fun _ => ⟨fun hle => lt_of_le_of_ne hle (fun heq => h ⟨d, heq⟩), LT.lt.le⟩)

private theorem bounded_sum_eq {n : ℕ} (hn : 0 < n) (hmax : n ≤ 3780)
    (cut : ℕ → Prop) [DecidablePred cut] (hcut : ∀ d, cut d → d * d ≤ n) :
    ((List.range' 1 61).filter (fun d => decide (d ∣ n ∧ cut d))).sum =
      ∑ d ∈ n.divisors.filter cut, d := by
  let ds := (List.range' 1 61).filter (fun d => decide (d ∣ n ∧ cut d))
  have hnodup : ds.Nodup := List.Nodup.filter _ List.nodup_range'
  let fs : Finset ℕ := ⟨(ds : Multiset ℕ), Multiset.coe_nodup.mpr hnodup⟩
  have hset : fs = n.divisors.filter cut := by
    ext d
    simp only [fs, ds, Finset.mem_mk, Multiset.mem_coe, List.mem_filter, List.mem_range'_1,
      decide_eq_true_eq, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hdiv, hc⟩
      exact ⟨⟨hdiv, hn.ne'⟩, hc⟩
    · rintro ⟨⟨hdiv, _⟩, hc⟩
      have hlt : d < 62 := by
        by_contra! h
        have hprod : 62 * 62 ≤ d * d := Nat.mul_le_mul h h
        exact (by decide : ¬ 62 * 62 ≤ (3780 : ℕ)) (hprod.trans ((hcut d hc).trans hmax))
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdiv hn, hlt⟩, hdiv, hc⟩
  rw [← hset]
  change ds.sum = ((ds : Multiset ℕ).map id).sum
  simp


set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem initial_records :
    (¬ P 3600 ∧ Q 3600) ∧
    (∀ n : ℕ, 3600 < n → n < 3780 → ¬ P n ∧ ¬ Q n) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 3780 → S2 m ≤ S1 3780) ∧ P 3780 ∧ Q 3780 := by
  let strict (n : ℕ) := ((List.range' 1 61).filter (fun d => decide (d∣n ∧ d*d < n))).sum
  let incl (n : ℕ) := ((List.range' 1 61).filter (fun d => decide (d∣n ∧ d*d ≤ n))).sum
  have seq (n : ℕ) (hn : 0 < n) (hm : n ≤ 3780) : strict n=S1 n :=
    bounded_sum_eq hn hm _ (fun _ h => h.le)
  have ieq (n : ℕ) (hn : 0 < n) (hm : n ≤ 3780) : incl n=S2 n :=
    bounded_sum_eq hn hm _ (fun _ h => h)
  have s0 : S1 3360=479 := by rw [←seq 3360 (by decide) (by decide)]; dsimp only [strict]; decide +kernel
  have s1 : S1 3600=427 := by rw [←seq 3600 (by decide) (by decide)]; dsimp only [strict]; decide +kernel
  have i1 : S2 3600=487 := by rw [←ieq 3600 (by decide) (by decide)]; dsimp only [incl]; decide +kernel
  have s2 : S1 3780=504 := by rw [←seq 3780 (by decide) (by decide)]; dsimp only [strict]; decide +kernel
  have i2 : S2 3780=504 := by rw [←ieq 3780 (by decide) (by decide)]; dsimp only [incl]; decide +kernel
  let test (m : ℕ) := decide (incl m < 504 ∧ (3600 ≤ m ∨ incl m < 487) ∧
    (m ≤ 3600 ∨ (strict m ≤ 479 ∧ incl m ≤ 487)))
  have checks (b : ℕ) (small : b < 20) :
      ((List.range 189).all (fun j => test (189*b+j)))=true := by
    interval_cases b <;> (dsimp only [test,strict,incl]; decide +kernel)
  have flags (m : ℕ) (hm : 1 ≤ m) (lt : m < 3780) : S2 m < 504 ∧
      (3600 ≤ m ∨ S2 m < 487) ∧ (m ≤ 3600 ∨ (S1 m ≤ 479 ∧ S2 m ≤ 487)) := by
    have hb := checks (m/189) (by omega)
    have hc := List.all_eq_true.mp hb (m%189) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    rw [show 189*(m/189)+m%189=m by omega] at hc
    have h := of_decide_eq_true hc
    simpa only [seq m hm lt.le,ieq m hm lt.le] using h
  constructor
  · constructor
    · intro h
      have less := h 3360 (by decide) (by decide)
      omega
    · intro m hm lt
      have v := (flags m hm (by omega)).2.1
      omega
  refine ⟨?_,?_,?_,?_⟩
  · intro n large lt
    have b := (flags n (by omega) lt).2.2
    constructor
    · intro h
      have past := h 3360 (by decide) (by omega)
      omega
    · intro h
      have past := h 3600 (by decide) large
      omega
  · intro m hm le
    by_cases eq : m=3780
    · simpa only [eq,s2,i2] using (show (504 : ℕ) ≤ 504 from le_rfl)
    · have b := (flags m hm (lt_of_le_of_ne le eq)).1
      omega
  · intro m hm lt
    exact (strict_le_inclusive m).trans_lt (by rw [s2]; exact (flags m hm lt).1)
  · intro m hm lt
    rw [i2]; exact (flags m hm lt).1

private theorem late_record_equivalence
    (dominate : ∀ k : ℕ, 3780 < k * k →
      ∃ t : ℕ, 1 ≤ t ∧ t < k * k ∧ S2 (k * k) ≤ S1 t)
    {n : ℕ} (hn : 3780 < n) : P n ↔ Q n := by
  constructor
  · intro hp m hm hmn
    have hcovered : ∃ t : ℕ, 1 ≤ t ∧ t < n ∧ S2 m ≤ S1 t := by
      by_cases hbase : m ≤ 3780
      · exact ⟨3780, by decide, hn, initial_records.2.2.1 m hm hbase⟩
      · by_cases hsq : ∃ k : ℕ, k * k = m
        · obtain ⟨k, rfl⟩ := hsq
          obtain ⟨t, ht, htm, hdom⟩ := dominate k (lt_of_not_ge hbase)
          exact ⟨t, ht, htm.trans hmn, hdom⟩
        · exact ⟨m, hm, hmn, (sums_eq_of_not_square hsq).le⟩
    obtain ⟨t, ht, htn, hdom⟩ := hcovered
    exact hdom.trans_lt ((hp t ht htn).trans_le (strict_le_inclusive n))
  · intro hq m hm hmn
    have hnotSquare : ¬ ∃ k : ℕ, k * k = n := by
      rintro ⟨k, rfl⟩
      obtain ⟨t, ht, htn, hdom⟩ := dominate k hn
      exact (hq t ht htn).not_ge (hdom.trans (strict_le_inclusive t))
    exact (strict_le_inclusive m).trans_lt ((hq m hm hmn).trans_le (sums_eq_of_not_square hnotSquare).le)


theorem records_from_roots (dom : ∀ k : ℕ, 62 ≤ k →
    ∃ t : ℕ, 1 ≤ t ∧ t < k*k ∧ S2 (k*k) ≤ S1 t) :
    IsGreatest {n : ℕ | 1 ≤ n ∧ Xor (P n) (Q n)} 3600 := by
  constructor
  · exact ⟨by decide,Or.inr ⟨initial_records.1.2,initial_records.1.1⟩⟩
  · rintro n ⟨_,hx⟩
    by_contra! large
    by_cases edge : n < 3780
    · obtain ⟨hp,hq⟩ := initial_records.2.1 n large edge
      rcases hx with ⟨h,_⟩|⟨h,_⟩
      · exact hp h
      · exact hq h
    · have eq : P n ↔ Q n := by
        by_cases same : n=3780
        · subst n; exact ⟨fun _ => initial_records.2.2.2.2,fun _ => initial_records.2.2.2.1⟩
        · apply late_record_equivalence _ (by omega)
          intro k sq
          apply dom k
          by_contra! small
          have bound : k*k ≤ 61*61 := Nat.mul_self_le_mul_self (by omega)
          omega
      rcases hx with ⟨hp,hq⟩|⟨hq,hp⟩
      · exact hq (eq.mp hp)
      · exact hp (eq.mpr hq)

/-- Finite profile and divisor-sum comparisons below the first cutoff. -/
def H1 : Prop := ∀ k : ℕ, 62 ≤ k → k < 2^88 → ∃ B : ℕ, 0 < B ∧ B < k*k ∧
  (∑ d∈(k*k).divisors, min d (k*k/d)) + k ≤ 2*S1 B

/-- Scaled witness and normalized upper bound in the finite middle range. -/
def H2 : Prop := ∀ k : ℕ, 2^88 ≤ k → k < 2^972 → ∃ B c : ℕ,
  0 < B ∧ B.sqrt+1 ≤ k ∧ c*k ≤ (k/(B.sqrt+1))*S1 B ∧
  (∑ d∈(k*k).divisors, min d (k*k/d)) + k ≤ 2*(c*k)

/-- An explicit primorial and divisor-count comparison for all larger roots.
    Lean's nth-prime index starts at zero. -/
def H3 : Prop := ∀ k : ℕ, 2^972 ≤ k → ∃ m : ℕ, 0 < m ∧
  let A := ∏ i∈Finset.range m, Nat.nth Nat.Prime (2*i)
  let C := ∏ i∈Finset.range m, Nat.nth Nat.Prime (2*i+1)
  A*C < k*k ∧ 16*(Nat.log 2 A+1)^2*C*((k*k).divisors.card+1)^2 ≤ A*16^m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a141406.main := by
  intro finite middle tail
  apply records_from_roots
  intro k hk
  have kp : 0 < k := by omega
  by_cases low : k < 2^88
  · obtain ⟨B,pos,small,bound⟩ := finite k hk low
    rw [←centered_sum k kp] at bound
    exact ⟨B,pos,small,Nat.le_of_mul_le_mul_left bound (by decide)⟩
  by_cases mid : k < 2^972
  · obtain ⟨B,c,pos,start,lower,upper⟩ := middle k (le_of_not_gt low) mid
    let v := B.sqrt+1
    let q := k/v
    have vp : 0 < v := Nat.zero_lt_succ _
    have qp : 0 < q := (Nat.le_div_iff_mul_le vp).2 ((one_mul v).le.trans start)
    have grid : q*v ≤ k := Nat.div_mul_le_self k v
    have sqm := Nat.lt_succ_sqrt B
    have cut : q*q*B < k*k := calc
      _ < q*q*(v*v) := Nat.mul_lt_mul_of_pos_left sqm (Nat.mul_pos qp qp)
      _ = (q*v)*(q*v) := by ring
      _ ≤ _ := Nat.mul_self_le_mul_self grid
    rw [←centered_sum k kp] at upper
    have inc := Nat.le_of_mul_le_mul_left upper (by decide)
    exact ⟨q*q*B,Nat.mul_pos (Nat.mul_pos qp qp) pos,cut,(inc.trans lower).trans (scale_lower q B qp pos)⟩
  · obtain ⟨m,mp,conditions⟩ := tail k (le_of_not_gt mid)
    let A := ∏ i∈Finset.range m, Nat.nth Nat.Prime (2*i)
    let C := ∏ i∈Finset.range m, Nat.nth Nat.Prime (2*i+1)
    change A*C < k*k ∧ 16*(Nat.log 2 A+1)^2*C*((k*k).divisors.card+1)^2 ≤ A*16^m at conditions
    have ap : 0 < A := Finset.prod_pos (fun i _ => (Nat.prime_nth_prime (2*i)).pos)
    have cp : 0 < C := Finset.prod_pos (fun i _ => (Nat.prime_nth_prime (2*i+1)).pos)
    apply dominate_from_base k (A*C) kp (Nat.mul_pos ap cp) conditions.1
    apply normal_from_pairs A C (Nat.log 2 A+1) (4^m) _ _ (Nat.zero_lt_succ _) (alternating_prime_lower m mp)
    have powers : (4^m : ℕ)^2=16^m := by
      rw [←pow_mul,show m*2=2*m by omega,pow_mul]
      rfl
    rw [powers]
    exact conditions.2

end OMA.R_oeis_a141406_R2
