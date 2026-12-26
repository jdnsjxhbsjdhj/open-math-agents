import OMAReductions.R_oeis_a247834_R1_H2_R1

-- Step oeis-a247834.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a247834.R1.H2.R1
-- Credit: @meat-daemon-404
-- H1 := ∀ p : ℕ, p ≤ 300 → p.Prime → p ≠ 3 → OMA.S_oeis_a247834.occurs (p ^ 3)

-- The classification and the height estimate below use the R2 lemmas of
-- @i-qedaudit for the statement by @OriRune. The two rank comparisons
-- are specialized to the range where a finite set of prime witnesses suffices.
namespace A247834Small
open Finset OMA.S_oeis_a247834

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/oeis-a247834.R2.lean#L38-L58 (via LTS Wiki)
theorem count_dyadic (h : ℕ) :
    2^h ≤ h+1 + h*(2^h).primeCounting := by
  have lo := Chebyshev.psi_ge (2^h)
  have hi := Chebyshev.psi_le_primeCounting_mul_log (2^h)
  have hlog : Real.log ((2^h : ℕ) : ℝ) = (h : ℝ)*Real.log 2 := by
    simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have h1 : 1 ≤ (2:ℝ)^h := one_le_pow₀ (by norm_num)
  have extra : Real.log (((2^h : ℕ) : ℝ)+1) ≤ ((h:ℝ)+1)*Real.log 2 := by
    calc Real.log (((2^h : ℕ) : ℝ)+1) ≤ Real.log ((2:ℝ)^(h+1)) := by
          apply Real.log_le_log (by positivity)
          push_cast
          rw [pow_succ]
          linarith
      _ = ((h:ℝ)+1)*Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  rw [hlog] at hi
  have comb : ((2^h : ℕ) : ℝ)*Real.log 2 ≤
      (((h+1+h*(2^h).primeCounting : ℕ) : ℝ))*Real.log 2 := by
    push_cast
    push_cast at lo hi extra
    nlinarith [lo,hi,extra]
  exact_mod_cast (le_of_mul_le_mul_right comb (Real.log_pos (by norm_num : (1:ℝ)<2)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/oeis-a247834.R2.lean#L61-L79 (via LTS Wiki)
theorem minFac_cube {m : ℕ} (hm : 1 < m) (hnp : ¬m.Prime)
    (hn2 : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m=p*q) : m.minFac^3 ≤ m := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨u, hu⟩ := Nat.minFac_dvd m
  change m = p*u at hu
  have hu2 : 2≤u := by
    by_contra! h
    rcases (show u=0 ∨ u=1 by omega) with he|he
    · simp [he] at hu; omega
    · simp [he] at hu; exact hnp (hu ▸ hp)
  have hcomp : ¬u.Prime := fun h => hn2 ⟨p,u,hp,h,hu⟩
  have huD : u ∣ m := hu ▸ dvd_mul_left u p
  have hv : p ≤ u.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : u≠1)).two_le
    ((Nat.minFac_dvd u).trans huD)
  have hs := (Nat.pow_le_pow_left hv 2).trans (Nat.minFac_sq_le_self (by omega) hcomp)
  calc m.minFac^3 = p*p^2 := by change p^3 = _; ring
    _ ≤ p*u := Nat.mul_le_mul_left _ hs
    _ = m := hu.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/oeis-a247834.R2.lean#L82-L95 (via LTS Wiki)
theorem count_le_rank_add (m k : ℕ)
    (hk : ((Nat.primesLE m.sqrt).filter fun p => m.minFac≤p).card=k) :
    m.sqrt.primeCounting ≤ k+m.minFac := by
  let s := Nat.primesLE m.sqrt
  have hsub : (s.filter fun p => ¬ m.minFac≤p) ⊆ range m.minFac := by
    intro p hp
    exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2)
  have hn : (s.filter fun p => ¬m.minFac≤p).card ≤ m.minFac := by
    simpa only [card_range] using card_le_card hsub
  have hsplit := s.card_filter_add_card_filter_not (fun p => m.minFac≤p)
  have hpos : (s.filter fun p => m.minFac≤p).card = k := hk
  rw [←Nat.primesLE_card_eq_primeCounting]
  change s.card ≤ _
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/oeis-a247834.R2.lean#L97-L100 (via LTS Wiki)
lemma power_dominates_linear (a : ℕ) (ha : 7 ≤ a) : 15*a+4 ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/oeis-a247834.R2.lean#L103-L128 (via LTS Wiki)
theorem height_bound {k m a : ℕ} (hm : m ∈ candidates k)
    (low : 8^a ≤ m.sqrt) (high : m.sqrt < 8^(a+1)) (ha : 7 ≤ a) : 4^a ≤ k := by
  obtain ⟨hm1,hnp,_,rank,hn2⟩ := hm
  have hs := minFac_cube hm1 hnp hn2
  have upper := (Nat.sqrt_lt'.mp (Nat.lt_succ_self m.sqrt)).trans_le
    (Nat.pow_le_pow_left high 2)
  have eqs : (8^(a+1):ℕ)^2=(4^(a+1))^3 := by
    rw [←pow_mul, Nat.mul_comm (a+1) 2, pow_mul, ←pow_mul 4, Nat.mul_comm (a+1) 3, pow_mul]
    norm_num
  have hs' : m.minFac < 4^(a+1) :=
    (Nat.pow_lt_pow_iff_left (by decide)).mp (hs.trans_lt (by simpa only [eqs] using upper))
  have h8 : (2:ℕ)^(3*a)=8^a := by rw [pow_mul]; norm_num
  have cnt := count_dyadic (3*a)
  rw [h8] at cnt
  have bound := (Nat.monotone_primeCounting low).trans (count_le_rank_add m k rank)
  have hc := cnt.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (3*a) bound) _)
  by_contra! hk
  rw [pow_succ] at hs'
  have h8' : (8:ℕ)^a=2^a*4^a := by rw [←mul_pow]; norm_num
  rw [h8'] at hc
  have hg := Nat.mul_le_mul_right (4^a) (power_dominates_linear a ha)
  have hpos : 0 < (4:ℕ)^a := by positivity
  have last : k + m.minFac ≤ 5*4^a-1 := by omega
  have hu := Nat.mul_le_mul_left (3*a) last
  have cancel : 5*4^a-1+1=5*4^a := by omega
  nlinarith [hc, hg, hu, congrArg (3*a * ·) cancel]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/oeis-a247834.R2.lean#L219-L236 (via LTS Wiki)
theorem rank_eq {m : ℕ} (h : m.minFac≤ m.sqrt) :
    ((Nat.primesLE m.sqrt).filter fun p => m.minFac≤p).card =
      m.sqrt.primeCounting-(m.minFac-1).primeCounting := by
  let s := Nat.primesLE m.sqrt
  have left : (s.filter fun p => ¬ m.minFac≤p) = Nat.primesBelow m.minFac := by
    ext p
    simp only [s,mem_filter,Nat.mem_primesLE,Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨_,hp⟩,hn⟩
      exact ⟨lt_of_not_ge hn,hp⟩
    · rintro ⟨hn,hp⟩
      exact ⟨⟨hn.le.trans h,hp⟩,not_le.mpr hn⟩
  have both := s.card_filter_add_card_filter_not (fun p => m.minFac≤p)
  rw [left,Nat.primesBelow_card_eq_primeCounting'] at both
  rw [Nat.primeCounting_sub_one]
  change (s.filter _).card = m.sqrt.primeCounting - m.minFac.primeCounting'
  have right : s.card = m.sqrt.primeCounting := Nat.primesLE_card_eq_primeCounting _
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/oeis-a247834.R2.lean#L238-L253 (via LTS Wiki)
theorem semiprime_iff {m : ℕ} (hm : 1 < m) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m=p*q) ↔ (m/m.minFac).Prime := by
  constructor
  · rintro ⟨p,q,hp,hq,rfl⟩
    have hd : (p*q).minFac.Prime := Nat.minFac_prime (by
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      nlinarith)
    rcases hd.dvd_mul.mp (Nat.minFac_dvd _) with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hd hp).mp h,Nat.mul_div_cancel_left _ hp.pos]
      exact hq
    · rw [(Nat.prime_dvd_prime_iff_eq hd hq).mp h,Nat.mul_div_cancel _ hq.pos]
      exact hp
  · intro h
    exact ⟨m.minFac,m/m.minFac,Nat.minFac_prime (by omega), h, by
      rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.minFac_dvd _)]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/oeis-a247834.R2.lean#L255-L259 (via LTS Wiki)
theorem class_positive {m k : ℕ} (hm : m ∈ candidates k) : 1≤k := by
  rw [←hm.2.2.2.1]
  apply card_pos.mpr
  exact ⟨m.minFac,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hm.2.2.1,
    Nat.minFac_prime (by have h := hm.1; omega)⟩,le_rfl⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/oeis-a247834.R2.lean#L261-L264 (via LTS Wiki)
theorem cube_minimum {p : ℕ} (hp : p.Prime) : (p^3).minFac=p := by
  have hpbig : 1<p^3 := one_lt_pow₀ hp.one_lt (by decide)
  have hl := Nat.minFac_prime (show p^3≠1 by omega)
  exact (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow (Nat.minFac_dvd _))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/oeis-a247834.R2.lean#L266-L279 (via LTS Wiki)
theorem cube_class {p : ℕ} (hp : p.Prime) :
    p^3 ∈ candidates ((p^3).sqrt.primeCounting-(p-1).primeCounting) := by
  have big : 1<p^3 := one_lt_pow₀ hp.one_lt (by decide)
  have sq : 1<p^2 := one_lt_pow₀ hp.one_lt (by decide)
  have lo := cube_minimum hp
  have comp : ¬(p^3).Prime := by
    rw [pow_succ]
    exact Nat.not_prime_mul sq.ne' hp.ne_one
  have root : (p^3).minFac ≤ (p^3).sqrt := by
    rw [lo]
    exact Nat.le_sqrt'.2 (Nat.pow_le_pow_right hp.pos (by decide : 2≤3))
  refine ⟨big,comp,root,(rank_eq root).trans (by rw [lo]),?_⟩
  rw [semiprime_iff big,lo,pow_succ,Nat.mul_div_cancel _ hp.pos,pow_two]
  exact Nat.not_prime_mul hp.ne_one hp.ne_one

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/oeis-a247834.R2.lean#L281-L284 (via LTS Wiki)
theorem count_before_lt {s p : ℕ} (hs : s.Prime) (h : s<p) :
    (s-1).primeCounting < (p-1).primeCounting := by
  rw [Nat.primeCounting_sub_one,Nat.primeCounting_sub_one]
  exact (Nat.count_lt_count_succ_iff.2 hs).trans_le (Nat.monotone_primeCounting' h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/oeis-a247834.R2.lean#L286-L292 (via LTS Wiki)
lemma next_prime_bounded {p : ℕ} (hp : p.Prime) :
    ∃ q, q.Prime ∧ p<q ∧ q≤p^2 ∧ ∀ r, r.Prime → p<r → q≤r := by
  obtain ⟨r,hr,hpr,hr2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  let existsQ : ∃ q : ℕ, q.Prime ∧ p<q := ⟨r,hr,hpr⟩
  obtain ⟨prime,large⟩ := Nat.find_spec existsQ
  refine ⟨Nat.find existsQ,prime,large,?_,fun x hx hx' => Nat.find_min' existsQ ⟨hx,hx'⟩⟩
  exact (Nat.find_min' existsQ ⟨hr,hpr⟩).trans (hr2.trans (by nlinarith [Nat.mul_le_mul_right p hp.two_le]))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/oeis-a247834.R2.lean#L296-L333 (via LTS Wiki)
theorem next_at_fixed_factor {n k p q : ℕ} (hm : n ∈ candidates k) (hp : n.minFac=p)
    (qsmall : q≤p^2) (next : ∀ r, r.Prime → p<r → q≤r) (large : p^3<n) : p^2*q≤n := by
  have hn := hm.1
  have pr : p.Prime := hp ▸ Nat.minFac_prime (by omega : n≠1)
  obtain ⟨u,hu⟩ := Nat.minFac_dvd n
  rw [hp] at hu
  have pu : p^2 < u := by
    have eqp : p^3 = p*p^2 := by ring
    rw [eqp,hu] at large
    exact Nat.lt_of_mul_lt_mul_left large
  have us : 1<u := (one_lt_pow₀ pr.one_lt (by decide : (2:ℕ)≠0)).trans pu
  have uc : ¬u.Prime := fun h => hm.2.2.2.2 ⟨p,u,pr,h,hu⟩
  let b := u.minFac
  have bp : b.Prime := Nat.minFac_prime (by omega)
  obtain ⟨v,hv⟩ := Nat.minFac_dvd u
  change u=b*v at hv
  have ud : u ∣ n := hu ▸ dvd_mul_left u p
  have bv : b ≤ v := by
    have bs := Nat.minFac_sq_le_self (by omega : 0<u) uc
    change b^2 ≤ u at bs
    rw [pow_two,hv] at bs
    exact Nat.le_of_mul_le_mul_left bs bp.pos
  have pb : p ≤ b := hp ▸ Nat.minFac_le_of_dvd bp.two_le ((Nat.minFac_dvd u).trans ud)
  have pv : p < v := by
    by_contra! bad
    have cmp := Nat.mul_le_mul (bv.trans bad) bad
    rw [←hv,←pow_two] at cmp
    omega
  have vd : v ∣ n := (show v ∣ u from hv ▸ dvd_mul_left v b).trans ud
  have qv : q ≤ v := by
    by_cases vp : v.Prime
    · exact next v vp pv
    · have vbig : 1<v := pr.one_lt.trans pv
      have vl : p ≤ v.minFac := hp ▸ Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
        ((Nat.minFac_dvd v).trans vd)
      exact qsmall.trans ((Nat.pow_le_pow_left vl 2).trans (Nat.minFac_sq_le_self (by omega : 0<v) vp))
  rw [hu,hv,pow_two]
  nlinarith [Nat.mul_le_mul_left p (Nat.mul_le_mul pb qv)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/oeis-a247834.R2.lean#L367-L373 (via LTS Wiki)
private lemma rank_one_gap {m q : ℕ} (hm : m ∈ candidates 1) (hq : q.Prime)
    (bigger : m.minFac < q) (upper : q ≤ m.sqrt) : False := by
  let f := (Nat.primesLE m.sqrt).filter (fun t => m.minFac≤t)
  have a : m.minFac ∈ f := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hm.2.2.1,
    Nat.minFac_prime (by have h := hm.1; omega)⟩,le_rfl⟩
  have b : q ∈ f := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨upper,hq⟩,bigger.le⟩
  exact bigger.ne (card_le_one_iff.mp hm.2.2.2.1.le a b)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/oeis-a247834.R2.lean#L375-L399 (via LTS Wiki)
theorem smallest_class : IsGreatest (candidates 1) 8 := by
  have eight := cube_class Nat.prime_two
  have eq : (2^3:ℕ).sqrt.primeCounting-(2-1:ℕ).primeCounting=1 := by decide +kernel
  rw [eq] at eight
  refine ⟨eight,?_⟩
  intro m hm
  by_contra! hi
  let p := m.minFac
  have pr : p.Prime := Nat.minFac_prime (by have h := hm.1; omega)
  have cube := minFac_cube hm.1 hm.2.1 hm.2.2.2.2
  change p^3 ≤ m at cube
  have small : p<4 := by
    by_contra! large
    obtain ⟨q,hq,hpq,hu⟩ := Nat.exists_prime_lt_and_le_two_mul p pr.ne_zero
    have hs : q^2 ≤ p^3 := (Nat.pow_le_pow_left hu 2).trans (by nlinarith [Nat.mul_le_mul_right (p^2) large])
    exact rank_one_gap hm hq hpq (Nat.le_sqrt'.2 (hs.trans cube))
  have lower := pr.two_le
  rcases (show p=2 ∨ p=3 by omega) with e|e
  · apply rank_one_gap (q:=3) hm Nat.prime_three (by change p<3; omega)
    apply Nat.le_sqrt'.2
    omega
  · apply rank_one_gap (q:=5) hm (by decide) (by change p<5; omega)
    apply Nat.le_sqrt'.2
    rw [e] at cube
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/oeis-a247834.R2.lean#L335-L365 (via LTS Wiki)
-- Specialization to a fixed starting prime.
theorem occurs_of_bounds {p : ℕ} (hp : p.Prime)
    (gap : ∀ q : ℕ, q.Prime → p < q →
      (p^3).sqrt.primeCounting < (p^2*q).sqrt.primeCounting)
    (order : ∀ s : ℕ, s.Prime → p < s →
      (p^3).sqrt.primeCounting-(p-1).primeCounting < (s^3).sqrt.primeCounting-(s-1).primeCounting) :
    occurs (p^3) := by
  have cube := cube_class hp
  refine ⟨_,class_positive cube,cube,?_⟩
  intro n hn
  by_contra! large
  let s := n.minFac
  have sp : s.Prime := Nat.minFac_prime (by have h := hn.1; omega)
  have ranking := (rank_eq hn.2.2.1).symm.trans hn.2.2.2.1
  change n.sqrt.primeCounting-(s-1).primeCounting = (p^3).sqrt.primeCounting-(p-1).primeCounting at ranking
  have proot := cube.2.2.1
  rw [cube_minimum hp] at proot
  have base := Nat.monotone_primeCounting (show p-1 ≤ (p^3).sqrt by omega)
  have monotone := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt large.le)
  rcases lt_trichotomy s p with low|equal|high
  · have strict := count_before_lt sp low
    omega
  · obtain ⟨q,qp,qbig,qsmall,qnext⟩ := next_prime_bounded hp
    have big := next_at_fixed_factor hn equal qsmall qnext large
    have beyond := (gap q qp qbig).trans_le
      (Nat.monotone_primeCounting (Nat.sqrt_le_sqrt big))
    rw [equal] at ranking
    omega
  · have s3 : s^3 ≤ n := minFac_cube hn.1 hn.2.1 hn.2.2.2.2
    have sm := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt s3)
    have cmp := order s sp high
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/oeis-a247834.R2.lean#L454-L492 (via LTS Wiki)
-- Restrict the chain of adjacent comparisons to the certified interval.
theorem bounded_chain
    (step : ∀ p q : ℕ, p.Prime → q.Prime → 5≤p → p<650 → p<q →
      (∀ r : ℕ, r.Prime → p<r → q≤r) → (p^3).sqrt.primeCounting+2 ≤ (q^3).sqrt.primeCounting)
    {p s : ℕ} (hp : p.Prime) (hs : s.Prime) (h5 : 5≤p) (hps : p<s) (hu : s < 650) :
    (p^3).sqrt.primeCounting-(p-1).primeCounting < (s^3).sqrt.primeCounting-(s-1).primeCounting := by
  let P (i : ℕ) := Nat.nth Nat.Prime i
  let K (i : ℕ) := ((P i)^3).sqrt.primeCounting-i
  have mono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have next (i : ℕ) : ∀ r : ℕ, r.Prime → P i<r → P (i+1)≤r := by
    intro r hr large
    have eql : P r.primeCounting'=r := Nat.nth_count hr
    rw [←eql] at large ⊢
    exact mono.monotone (mono.lt_iff_lt.mp large)
  have adjacent (i : ℕ) (low : 5≤P i) (small : P i < 650) : K i < K (i+1) := by
    have pi := Nat.prime_nth_prime i
    have qi := Nat.prime_nth_prime (i+1)
    have enough := step (P i) (P (i+1)) pi qi low small (mono (Nat.lt_succ_self _)) (next i)
    have root : P i ≤ ((P i)^3).sqrt := by
      apply Nat.le_sqrt'.2
      exact Nat.pow_le_pow_right pi.pos (by decide : 2≤3)
    have count₀ := Nat.monotone_primeCounting (show P i-1 ≤ ((P i)^3).sqrt by omega)
    rw [Nat.primeCounting_sub_one] at count₀
    have idx : (P i).primeCounting'=i := Nat.primeCounting'_nth_eq i
    dsimp only [K]
    omega
  let i := p.primeCounting'
  let j := s.primeCounting'
  have ei : P i=p := Nat.nth_count hp
  have ej : P j=s := Nat.nth_count hs
  have ij : i<j := mono.lt_iff_lt.mp (by rwa [ei,ej])
  have start : 5≤P i := ei ▸ h5
  have chain (t : ℕ) (hit : i+1≤t) : P t < 650 → K i<K t := by
    induction t,hit using Nat.le_induction with
    | base => exact fun u => adjacent i start ((mono (Nat.lt_succ_self _)).trans u)
    | succ t ht ih =>
      intro u
      have h := (mono (Nat.lt_succ_self t)).trans u
      exact (ih h).trans (adjacent t (start.trans (mono.monotone (by omega))) h)
  have result := chain j ij (by rwa [ej])
  dsimp only [K] at result
  rw [ei,ej] at result
  rwa [Nat.primeCounting_sub_one,Nat.primeCounting_sub_one]

-- Columns are p, a lower bound on the next prime, and two primes
-- just above the square root of the cube.
def valid (r : ℕ × ℕ × ℕ × ℕ) : Prop :=
    (∀ u ∈ List.range' (r.1 + 1) (r.2.1 - r.1 - 1), ¬ Nat.Prime u) ∧
    r.2.2.1.Prime ∧ r.2.2.2.Prime ∧ r.1^3 < r.2.2.1^2 ∧
    r.2.2.1^2 ≤ r.1^2 * r.2.1 ∧ r.2.2.1 < r.2.2.2 ∧ r.2.2.2^2 ≤ r.2.1^3

lemma join_valid {l r : List (ℕ × ℕ × ℕ × ℕ)}
    (hl : ∀ t ∈ l, valid t) (hr : ∀ t ∈ r, valid t) : ∀ t ∈ l ++ r, valid t := by
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · exact hl t h
  · exact hr t h

def rows0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(5, 7, 13, 17), (7, 11, 19, 23), (11, 13, 37, 41),
   (13, 17, 47, 53), (17, 19, 71, 73), (19, 23, 83, 89),
   (23, 29, 113, 127), (29, 31, 157, 163), (31, 37, 173, 179),
   (37, 41, 227, 229), (41, 43, 263, 269), (43, 47, 283, 293)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma valid0 : ∀ t ∈ rows0, valid t := by
  simp only [valid, Nat.prime_def_minFac]
  decide +kernel

def rows12 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(47, 53, 331, 337), (53, 59, 389, 397), (59, 61, 457, 461),
   (61, 67, 479, 487), (67, 71, 557, 563), (71, 73, 599, 601),
   (73, 79, 631, 641), (79, 83, 709, 719), (83, 89, 757, 761),
   (89, 97, 853, 857), (97, 101, 967, 971), (101, 103, 1019, 1021)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma valid12 : ∀ t ∈ rows12, valid t := by
  simp only [valid, Nat.prime_def_minFac]
  decide +kernel

def rows24 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(103, 107, 1049, 1051), (107, 109, 1109, 1117), (109, 113, 1151, 1153),
   (113, 127, 1213, 1217), (127, 131, 1433, 1439), (131, 137, 1511, 1523),
   (137, 139, 1607, 1609), (139, 149, 1657, 1663), (149, 151, 1823, 1831),
   (151, 157, 1861, 1867), (157, 163, 1973, 1979), (163, 167, 2083, 2087)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma valid24 : ∀ t ∈ rows24, valid t := by
  simp only [valid, Nat.prime_def_minFac]
  decide +kernel

def rows36 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(167, 173, 2161, 2179), (173, 179, 2281, 2287), (179, 181, 2399, 2411),
   (181, 191, 2437, 2441), (191, 193, 2647, 2657), (193, 197, 2683, 2687),
   (197, 199, 2767, 2777), (199, 211, 2819, 2833), (211, 223, 3067, 3079),
   (223, 227, 3331, 3343), (227, 229, 3433, 3449), (229, 233, 3467, 3469)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma valid36 : ∀ t ∈ rows36, valid t := by
  simp only [valid, Nat.prime_def_minFac]
  decide +kernel

def rows48 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(233, 239, 3557, 3559), (239, 241, 3697, 3701), (241, 251, 3761, 3767),
   (251, 257, 3989, 4001), (257, 263, 4127, 4129), (263, 269, 4271, 4273),
   (269, 271, 4421, 4423), (271, 277, 4463, 4481), (277, 281, 4621, 4637),
   (281, 283, 4721, 4723), (283, 293, 4783, 4787), (293, 307, 5021, 5023)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma valid48 : ∀ t ∈ rows48, valid t := by
  simp only [valid, Nat.prime_def_minFac]
  decide +kernel

def rows60 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(307, 311, 5381, 5387), (311, 313, 5501, 5503), (313, 317, 5557, 5563),
   (317, 331, 5647, 5651), (331, 337, 6029, 6037), (337, 347, 6197, 6199),
   (347, 349, 6469, 6473), (349, 353, 6521, 6529), (353, 359, 6637, 6653),
   (359, 367, 6803, 6823), (367, 373, 7039, 7043), (373, 379, 7207, 7211)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma valid60 : ∀ t ∈ rows60, valid t := by
  simp only [valid, Nat.prime_def_minFac]
  decide +kernel

def rows72 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(379, 383, 7393, 7411), (383, 389, 7499, 7507), (389, 397, 7673, 7681),
   (397, 401, 7919, 7927), (401, 409, 8039, 8053), (409, 419, 8273, 8287),
   (419, 421, 8581, 8597), (421, 431, 8641, 8647), (431, 433, 8951, 8963),
   (433, 439, 9011, 9013), (439, 443, 9199, 9203), (443, 449, 9337, 9341)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma valid72 : ∀ t ∈ rows72, valid t := by
  simp only [valid, Nat.prime_def_minFac]
  decide +kernel

def rows84 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(449, 457, 9521, 9533), (457, 461, 9781, 9787), (461, 463, 9901, 9907),
   (463, 467, 9967, 9973), (467, 479, 10093, 10099), (479, 487, 10487, 10499),
   (487, 491, 10753, 10771), (491, 499, 10883, 10889), (499, 503, 11149, 11159),
   (503, 509, 11287, 11299), (509, 521, 11489, 11491), (521, 523, 11897, 11903)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma valid84 : ∀ t ∈ rows84, valid t := by
  simp only [valid, Nat.prime_def_minFac]
  decide +kernel

def rows96 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(523, 541, 11969, 11971), (541, 547, 12589, 12601), (547, 557, 12799, 12809),
   (557, 563, 13147, 13151), (563, 569, 13367, 13381), (569, 571, 13577, 13591),
   (571, 577, 13649, 13669), (577, 587, 13873, 13877), (587, 593, 14243, 14249),
   (593, 599, 14447, 14449), (599, 601, 14669, 14683), (601, 607, 14737, 14741)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma valid96 : ∀ t ∈ rows96, valid t := by
  simp only [valid, Nat.prime_def_minFac]
  decide +kernel

def rows108 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(607, 613, 14957, 14969), (613, 617, 15187, 15193), (617, 619, 15329, 15331),
   (619, 631, 15401, 15413), (631, 641, 15859, 15877), (641, 643, 16229, 16231),
   (643, 647, 16319, 16333), (647, 653, 16477, 16481)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma valid108 : ∀ t ∈ rows108, valid t := by
  simp only [valid, Nat.prime_def_minFac]
  decide +kernel

def rows : List (ℕ × ℕ × ℕ × ℕ) :=
  (((((((((rows0 ++ rows12) ++ rows24) ++ rows36) ++ rows48) ++ rows60) ++ rows72) ++ rows84) ++ rows96) ++ rows108)

lemma checked : ∀ t ∈ rows, valid t :=
  (join_valid (join_valid (join_valid (join_valid (join_valid (join_valid (join_valid (join_valid (join_valid valid0 valid12) valid24) valid36) valid48) valid60) valid72) valid84) valid96) valid108)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma coverage :
    (List.range' 5 645).filter (fun p => decide (2 ≤ p ∧ p.minFac = p)) =
      rows.map Prod.fst := by
  decide +kernel

lemma covered : ∀ p ∈ List.range 650, p.Prime → 5 ≤ p → p ∈ rows.map Prod.fst := by
  intro p h hp h5
  rw [← coverage]
  apply List.mem_filter.mpr
  exact ⟨List.mem_range'_1.mpr ⟨h5, List.mem_range.mp h⟩,
    decide_eq_true (Nat.prime_def_minFac.mp hp)⟩

lemma strict_count {x y a : ℕ} (ha : a.Prime) (hx : x < a) (hy : a ≤ y) :
    x.primeCounting < y.primeCounting := by
  have h : (a-1).primeCounting < a.primeCounting := by
    simpa using count_before_lt ha (Nat.lt_succ_self a)
  exact lt_of_le_of_lt (Nat.monotone_primeCounting (show x ≤ a-1 by omega))
    (h.trans_le (Nat.monotone_primeCounting hy))

lemma windows (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (hu : p < 650)
    (hlt : p < q) :
    (p^3).sqrt.primeCounting < (p^2*q).sqrt.primeCounting ∧
    (p^3).sqrt.primeCounting + 2 ≤ (q^3).sqrt.primeCounting := by
  obtain ⟨⟨p',r,a,b⟩,hr,he⟩ := List.mem_map.mp (covered p (List.mem_range.mpr hu) hp h5)
  change p' = p at he
  subst p'
  have data : (∀ u ∈ List.range' (p+1) (r-p-1), ¬ Nat.Prime u) ∧
      a.Prime ∧ b.Prime ∧ p^3 < a^2 ∧ a^2 ≤ p^2*r ∧ a < b ∧ b^2 ≤ r^3 := checked _ hr
  obtain ⟨hn,ha,hb,h1,h2,hab,h3⟩ := data
  have hrq : r ≤ q := by
    by_contra! h
    exact hn q (List.mem_range'_1.mpr ⟨hlt, by omega⟩) hq
  have hA : (p^3).sqrt < a := Nat.sqrt_lt'.mpr h1
  have hmix : a ≤ (p^2*q).sqrt := Nat.le_sqrt'.mpr (h2.trans (Nat.mul_le_mul_left _ hrq))
  have hB : b ≤ (q^3).sqrt := Nat.le_sqrt'.mpr (h3.trans (Nat.pow_le_pow_left hrq 3))
  have left := strict_count ha hA le_rfl
  have right := strict_count hb hab hB
  exact ⟨strict_count ha hA hmix, by omega⟩

-- Use minimum factors in the closed interval checks. A separate proof
-- per block keeps the kernel computations small.
lemma add_block {a n x y : ℕ} (left : Nat.count Nat.Prime a ≤ x)
    (right : Nat.count (fun i => 2 ≤ a+i ∧ (a+i).minFac = a+i) n ≤ y) :
    Nat.count Nat.Prime (a+n) ≤ x+y := by
  rw [Nat.count_add]
  have h : Nat.count (fun i => Nat.Prime (a+i)) n ≤
      Nat.count (fun i => 2 ≤ a+i ∧ (a+i).minFac = a+i) n :=
    Nat.count_mono_left (fun _ _ h => Nat.prime_def_minFac.mp h)
  exact Nat.add_le_add left (h.trans right)

lemma bound0 : Nat.count Nat.Prime 0 ≤ 0 := by rw [Nat.count_zero]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound256 : Nat.count Nat.Prime 256 ≤ 54 :=
  add_block (n := 256) (y := 54) bound0 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound512 : Nat.count Nat.Prime 512 ≤ 97 :=
  add_block (n := 256) (y := 43) bound256 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound768 : Nat.count Nat.Prime 768 ≤ 135 :=
  add_block (n := 256) (y := 38) bound512 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound1024 : Nat.count Nat.Prime 1024 ≤ 172 :=
  add_block (n := 256) (y := 37) bound768 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound1280 : Nat.count Nat.Prime 1280 ≤ 207 :=
  add_block (n := 256) (y := 35) bound1024 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound1536 : Nat.count Nat.Prime 1536 ≤ 242 :=
  add_block (n := 256) (y := 35) bound1280 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound1792 : Nat.count Nat.Prime 1792 ≤ 278 :=
  add_block (n := 256) (y := 36) bound1536 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound2048 : Nat.count Nat.Prime 2048 ≤ 309 :=
  add_block (n := 256) (y := 31) bound1792 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound2049 : Nat.count Nat.Prime 2049 ≤ 309 :=
  add_block (n := 1) (y := 0) bound2048 (by decide +kernel)

lemma count2048 : Nat.primeCounting 2048 ≤ 350 := bound2049.trans (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound2305 : Nat.count Nat.Prime 2305 ≤ 342 :=
  add_block (n := 256) (y := 33) bound2049 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound2561 : Nat.count Nat.Prime 2561 ≤ 375 :=
  add_block (n := 256) (y := 33) bound2305 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound2817 : Nat.count Nat.Prime 2817 ≤ 409 :=
  add_block (n := 256) (y := 34) bound2561 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound3073 : Nat.count Nat.Prime 3073 ≤ 439 :=
  add_block (n := 256) (y := 30) bound2817 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound3329 : Nat.count Nat.Prime 3329 ≤ 468 :=
  add_block (n := 256) (y := 29) bound3073 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound3585 : Nat.count Nat.Prime 3585 ≤ 502 :=
  add_block (n := 256) (y := 34) bound3329 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound3841 : Nat.count Nat.Prime 3841 ≤ 532 :=
  add_block (n := 256) (y := 30) bound3585 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound4097 : Nat.count Nat.Prime 4097 ≤ 564 :=
  add_block (n := 256) (y := 32) bound3841 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound4353 : Nat.count Nat.Prime 4353 ≤ 594 :=
  add_block (n := 256) (y := 30) bound4097 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound4609 : Nat.count Nat.Prime 4609 ≤ 623 :=
  add_block (n := 256) (y := 29) bound4353 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound4865 : Nat.count Nat.Prime 4865 ≤ 651 :=
  add_block (n := 256) (y := 28) bound4609 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound5121 : Nat.count Nat.Prime 5121 ≤ 685 :=
  add_block (n := 256) (y := 34) bound4865 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bound5201 : Nat.count Nat.Prime 5201 ≤ 692 :=
  add_block (n := 80) (y := 7) bound5121 (by decide +kernel)

lemma count5200 : Nat.primeCounting 5200 ≤ 700 := bound5201.trans (by decide)

lemma from_bin {s lo : ℕ} (h : ℕ) (hs : lo ≤ s) (hlo : (2^h)^2 ≤ lo^3) :
    2^h ≤ h+1+h*(s^3).sqrt.primeCounting := by
  have monot := Nat.monotone_primeCounting (Nat.le_sqrt'.mpr (hlo.trans (Nat.pow_le_pow_left hs 3)))
  exact (count_dyadic h).trans (Nat.add_le_add_left (Nat.mul_le_mul_left h monot) _)

-- For all larger least prime factors, a uniform lower bound on the
-- rank of the cube suffices. Only the first four dyadic estimates
-- need separate treatment before the general height bound takes over.
lemma large_rank {s : ℕ} (hs : s.Prime) (h650 : 650 ≤ s) :
    700 < (s^3).sqrt.primeCounting - (s-1).primeCounting := by
  by_cases t : s < 2048
  · have b := from_bin 14 h650 (by decide)
    have u := (Nat.monotone_primeCounting (show s-1 ≤ 2048 by omega)).trans count2048
    norm_num at b
    omega
  by_cases v : s < 4096
  · have b := from_bin 16 (show 2048 ≤ s by omega) (by decide)
    have u := (Nat.monotone_primeCounting (show s-1 ≤ 5200 by omega)).trans count5200
    norm_num at b
    omega
  have w := count_le_rank_add _ _ (cube_class hs).2.2.2.1
  rw [cube_minimum hs] at w
  by_cases y : s < 8192
  · have b := from_bin 18 (show 4096 ≤ s by omega) (by decide)
    norm_num at b
    omega
  by_cases z : s < 16384
  · have b := from_bin 19 (show 8192 ≤ s by omega) (by decide)
    norm_num at b
    omega
  let a := Nat.log 8 (s^3).sqrt
  have low7 : 8^7 ≤ (s^3).sqrt := Nat.le_sqrt'.mpr
    ((by decide : (8^7)^2 ≤ (16384:ℕ)^3).trans (Nat.pow_le_pow_left (show 16384 ≤ s by omega) 3))
  have low : 8^a ≤ (s^3).sqrt := Nat.pow_log_le_self _ (by omega)
  have high : (s^3).sqrt < 8^(a+1) := Nat.lt_pow_succ_log_self (by decide) _
  have ha : 7 ≤ a := by
    by_contra! h
    exact (not_lt_of_ge low7) (high.trans_le (Nat.pow_le_pow_right (by decide) h))
  exact (show 700 < (4:ℕ)^7 by decide).trans_le
    ((Nat.pow_le_pow_right (by decide) ha).trans (height_bound (cube_class hs) low high ha))

end A247834Small

open A247834Small OMA.S_oeis_a247834 in
theorem OMA.solution : OMA.R_oeis_a247834_R1_H2_R1.H1 := by
  intro p hmax hp h3
  by_cases h : p = 2
  · subst p
    exact ⟨1, by decide, smallest_class⟩
  have h4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
  have h5 : 5 ≤ p := by have := hp.two_le; omega
  refine occurs_of_bounds hp (fun q hq hlt => (windows p q hp hq h5 (by omega) hlt).1) ?_
  intro s hs hps
  by_cases hu : s < 650
  · exact bounded_chain (fun p q hp hq h5 hu hlt _ => (windows p q hp hq h5 hu hlt).2)
      hp hs h5 hps hu
  have top : (p^3).sqrt < 5200 := Nat.sqrt_lt'.mpr
    ((Nat.pow_le_pow_left hmax 3).trans_lt (by decide))
  have cnt := (Nat.monotone_primeCounting top.le).trans count5200
  exact ((Nat.sub_le _ _).trans cnt).trans_lt (large_rank hs (by omega))
