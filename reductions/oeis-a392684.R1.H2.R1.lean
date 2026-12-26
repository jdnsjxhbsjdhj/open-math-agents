import OMAReductions.R_oeis_a392684_R1
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A factorial interval in Sun's LCM problem

Descending factorial radices fill positive divisor-sum intervals. Starting with
the maximal prime powers of the factorial, merging factors gives overlapping
intervals with the same least common multiple. This reaches every integer from
the minimum feasible sum through the integer one below the floor of e times k!.

The comparison of the minimum with the exponential threshold is adapted from
YizhiJiao's upstream reduction of MathOverflow 507228, PR 130710. The use of
maximal prime powers to enforce the LCM is also documented there and in the
large-k endpoint work by balacccpbule-ux. The factorial-radix and merging
arguments, including the resulting upper endpoint, are independent of those
earlier interval constructions.
-/

namespace OMA.R_oeis_a392684_R1_H2_R1

/-- Ordinary bounded positive parts fill their entire sum interval. -/
private theorem bounded_parts (k m n : ℕ) (hk : 0 < k) (lo : m ≤ n) (hi : n ≤ k*m) :
    ∃ x : Fin m → ℕ, (∀ i, 0 < x i ∧ x i ≤ k) ∧ ∑ i, x i = n := by
  induction m generalizing n with
  | zero =>
    have : n=0 := by simpa using hi
    subst n
    exact ⟨Fin.elim0, (fun i => i.elim0), by simp⟩
  | succ m ih =>
    let d := min k (n-m)
    have dm : 0 < d ∧ d ≤ k ∧ d ≤ n-m := by
      dsimp [d]
      omega
    have rem : n-d ≤ k*m := by
      rw [Nat.mul_succ] at hi
      dsimp [d]
      have : m ≤ k*m := by nlinarith
      omega
    obtain ⟨x,hx,hs⟩ := ih (n-d) (by omega) rem
    exact ⟨Fin.cons d x, Fin.cases (by exact ⟨dm.1,dm.2.1⟩) hx,
      by rw [Fin.sum_univ_succ]; simpa [hs] using (show d+(n-d)=n by omega)⟩

/-- Descending factorial radices fill a full interval with exactly m divisors. -/
theorem radix_wide (k m n : ℕ) (hm : 0 < m) (mk : m ≤ k)
    (lo : m ≤ n) (hi : n ≤ ∑ j ∈ Finset.range m, k.descFactorial (j+1)) :
    ∃ x : Fin m → ℕ, (∀ i, 0 < x i ∧ x i ∣ k.factorial) ∧ ∑ i, x i = n := by
  induction m generalizing k n with
  | zero => omega
  | succ m ih =>
    by_cases small : n ≤ k*(m+1)
    · obtain ⟨x,hx,hs⟩ := bounded_parts k (m+1) n (by omega) lo small
      exact ⟨x,fun i => ⟨(hx i).1,Nat.dvd_factorial (hx i).1 (hx i).2⟩,hs⟩
    cases k with
    | zero => omega
    | succ k =>
      simp_rw [Nat.succ_descFactorial_succ] at hi
      rw [← Finset.mul_sum,Finset.sum_range_succ' (fun j => k.descFactorial j)] at hi
      simp only [Nat.descFactorial_zero] at hi
      have mpos : 0 < m := by
        by_contra hm
        have : m=0 := by omega
        subst m
        simp at hi
        simp only [Nat.mul_one,Nat.zero_add] at small
        omega
      let d := (n-1)%(k+1)+1
      let q := (n-1)/(k+1)
      have dpos : 0<d := by dsimp [d]; omega
      have dle : d ≤ k+1 := by
        have hlt : (n-1)%(k+1)<k+1 := Nat.mod_lt _ (by omega)
        dsimp [d]
        omega
      have he : d+(k+1)*q=n := by
        have := Nat.mod_add_div (n-1) (k+1)
        dsimp [d,q]
        omega
      have qlo : m ≤ q := by
        apply (Nat.le_div_iff_mul_le (Nat.succ_pos k)).2
        rw [Nat.mul_succ] at small
        change m*(k+1) ≤ n-1
        rw [Nat.mul_comm]
        omega
      have qhi : q ≤ ∑ j ∈ Finset.range m, k.descFactorial (j+1) := by
        by_contra! h
        have hh : (k+1)*((∑ j ∈ Finset.range m, k.descFactorial (j+1))+1) ≤ (k+1)*q := Nat.mul_le_mul_left _ h
        omega
      obtain ⟨x,hx,hs⟩ := ih k q mpos (by omega) qlo qhi
      let y : Fin (m+1) → ℕ := Fin.cons d (fun i => (k+1)*x i)
      refine ⟨y,?_,?_⟩
      · intro i
        refine Fin.cases ⟨dpos,Nat.dvd_factorial dpos dle⟩ (fun i => ?_) i
        change 0 < (k+1)*x i ∧ (k+1)*x i ∣ (k+1).factorial
        rw [Nat.factorial_succ]
        exact ⟨Nat.mul_pos (Nat.succ_pos _) (hx i).1,Nat.mul_dvd_mul_left _ (hx i).2⟩
      · simpa [y,Fin.sum_univ_succ,← Finset.mul_sum,hs] using he

theorem radix (k m n : ℕ) (hm : 0 < m) (mk : m≤k) (lo : m≤n) (hi : n≤k.descFactorial m) :
    ∃ x : Fin m → ℕ, (∀ i, 0 < x i ∧ x i ∣ k.factorial) ∧ ∑ i, x i = n :=
  radix_wide k m n hm mk lo (by
    have h := Finset.single_le_sum (s:=Finset.range m) (f:=fun j => k.descFactorial (j+1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show m-1 < m by omega))
    rw [show m-1+1=m by omega] at h
    exact hi.trans h)

/-- A block of factorial sums with its exact least common multiple. -/
theorem factorial_band_wide (k n : ℕ) (hk : 2 ≤ k)
    (lo : k.factorial + (k-1) ≤ n) (hi : n ≤ k.factorial + ∑ j ∈ Finset.range (k-1), k.descFactorial (j+1)) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧ Finset.univ.lcm x = k.factorial := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_sub_one] at lo hi
    have hprod := Nat.factorial_mul_descFactorial (n:=k+1) (k:=k) (by omega)
    simp only [Nat.add_sub_cancel_left,Nat.factorial_one,Nat.one_mul] at hprod
    obtain ⟨x,hx,hs⟩ := radix_wide (k+1) k (n-(k+1).factorial) (by omega) (by omega)
      (by omega) (by omega)
    let y : Fin (k+1) → ℕ := Fin.cons (k+1).factorial x
    refine ⟨y,Fin.cases (Nat.factorial_pos _) (fun i => (hx i).1),?_,Nat.dvd_antisymm ?_ ?_⟩
    · rw [Fin.sum_univ_succ]
      change (k+1).factorial+∑ i, x i=n
      rw [hs]; omega
    · exact Finset.lcm_dvd (fun i _ => Fin.cases (dvd_refl _) (fun j => (hx j).2) i)
    · exact Finset.dvd_lcm (f:=y) (Finset.mem_univ (0 : Fin (k+1)))

theorem factorial_band (k n : ℕ) (hk : 2 ≤ k)
    (lo : k.factorial + (k-1) ≤ n) (hi : n ≤ 2*k.factorial) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧ Finset.univ.lcm x = k.factorial := by
  have hp := Nat.factorial_mul_descFactorial (n:=k) (k:=k-1) (Nat.sub_le ..)
  rw [show k-(k-1)=1 by omega,Nat.factorial_one,Nat.one_mul] at hp
  have h := Finset.single_le_sum (s:=Finset.range (k-1)) (f:=fun j => k.descFactorial (j+1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show k-2<k-1 by omega))
  rw [show k-2+1=k-1 by omega,hp] at h
  exact factorial_band_wide k n hk lo (by omega)


open Finset
private theorem from_anchors (k n : ℕ) (L : List ℕ) (len : L.length < k)
    (lo : L.sum + (k-L.length) ≤ n) (hi : n ≤ L.sum + k.descFactorial (k-L.length))
    (nonzero : ∀ a ∈ L, a ∣ k.factorial)
    (cover : ∀ z, z ∣ k.factorial → (∀ a ∈ L, a ∣ z) → z = k.factorial) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧ univ.lcm x = k.factorial := by
  obtain ⟨x,hx,hs⟩ := radix k (k-L.length) (n-L.sum) (by omega) (Nat.sub_le ..)
    (by omega) (by omega)
  let M := L ++ List.ofFn x
  have hlen : M.length = k := by simp [M]; omega
  have hsum : M.sum = n := by simp [M,List.sum_ofFn,hs]; omega
  have hd : ∀ a ∈ M, a ∣ k.factorial := by
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact nonzero _ h
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h; exact (hx i).2
  obtain ⟨y,hy,hySum,hyLcm⟩ : ∃ y : Fin M.length → ℕ, (∀ i, 0<y i) ∧
      ∑ i,y i=n ∧ univ.lcm y=k.factorial := by
    refine ⟨M.get,fun i => Nat.pos_of_dvd_of_pos (hd _ (M.get_mem i)) k.factorial_pos,?_,?_⟩
    · rw [← List.sum_ofFn,List.ofFn_get,hsum]
    · apply cover _ (Finset.lcm_dvd (fun i _ => hd _ (M.get_mem i)))
      intro a ha
      have ham : a ∈ M := List.mem_append_left _ ha
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ham
      exact Finset.dvd_lcm (Finset.mem_univ i)
  exact hlen ▸ ⟨y,hy,hySum,by simpa only [hlen] using hyLcm⟩

private theorem factorial_under (A H : ℕ) (T : List ℕ) (hA : 6 ≤ A)
    (hs : T.length+3 ≤ H) (hT : ∀ t ∈ T, H ≤ t) : (T.length+3).factorial ≤ A*T.prod := by
  induction T with
  | nil => simpa [show (3:ℕ).factorial=6 by decide] using hA
  | cons t T ih =>
    have ht := hT t (by simp)
    have h := ih (by simp at hs; omega) (fun x hx => hT x (by simp [hx]))
    have h' := Nat.mul_le_mul (show T.length+3+1 ≤ t by simp at hs; omega) h
    simpa [Nat.factorial_succ (T.length+3),Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h'

private theorem anchor_chain (k n A C : ℕ) (T : List ℕ) (hk : 7 ≤ k)
    (hA : k ≤ A) (ha : 2 ∣ A) (hC : k ≤ C)
    (hs : T.length+2 ≤ (k+1)/2) (hT : ∀ t ∈ T, (k+1)/2 ≤ t)
    (prod : A*(C*T.prod)=k.factorial)
    (cover : ∀ z, z ∣ k.factorial → A ∣ z → C ∣ z → (∀ a ∈ T, a ∣ z) → z=k.factorial)
    (lo : A+C+T.sum + (k-(T.length+2)) ≤ n) (hi : n ≤ 2*k.factorial) :
    ∃ x : Fin k → ℕ, (∀ i,0<x i) ∧ ∑ i,x i=n ∧ univ.lcm x=k.factorial := by
  induction T generalizing C with
  | nil =>
    simp only [List.length_nil,List.sum_nil,List.prod_nil,Nat.mul_one,Nat.add_zero] at *
    have half : k.descFactorial (k-2) * 2 = k.factorial := by
      have h := Nat.factorial_mul_descFactorial (n:=k) (k:=k-2) (Nat.sub_le ..)
      rwa [show k-(k-2)=2 by omega, show Nat.factorial 2 = 2 by decide,Nat.mul_comm] at h
    let F := k.factorial
    have hF : 2*(F/2)=F := by dsimp [F]; omega
    have hrad : k.descFactorial (k-2)= F/2 := by dsimp [F]; omega
    have dA : A ∣ F := ⟨C,prod.symm⟩
    have dC : C ∣ F := ⟨A,by simpa [Nat.mul_comm] using prod.symm⟩
    by_cases small : n ≤ A+C+F/2
    · apply from_anchors k n [A,C] (by simp; omega) (by simpa using lo) (by simpa [hrad] using small)
      · simpa using (And.intro dA dC)
      · intro z dz hz
        exact cover z dz (hz _ (by simp)) (hz _ (by simp)) (by simp)
    have dH : F/2 ∣ F := ⟨2,by omega⟩
    have CH : C ∣ F/2 := by
      obtain ⟨u,hu⟩ := ha
      refine ⟨u,?_⟩
      have he : 2*(C*u)=F := by dsimp [F]; rw [← prod,hu]; ac_rfl
      omega
    by_cases above : n ≤ A+F/2+F/2
    · apply from_anchors k n [A,F/2] (by simp; omega) (by simp; omega)
        (by simpa [hrad,Nat.add_assoc] using above)
      · simpa using (And.intro dA dH)
      · intro z dz hz
        exact cover z dz (hz _ (by simp)) (CH.trans (hz _ (by simp))) (by simp)
    · exact factorial_band k n (by omega) (by change F+(k-1)≤n; omega) hi
  | cons t T ih =>
    simp only [List.length_cons,List.sum_cons,List.prod_cons] at *
    let s := T.length+3
    have hlen : s<k := by dsimp [s]; omega
    have ht := hT t (by simp)
    have htpos : 0 < t := by omega
    have ht' : ∀ a ∈ T, (k+1)/2≤a := fun a ha => hT a (by simp [ha])
    have hrem := factorial_under A ((k+1)/2) T (by omega) (by omega) ht'
    have hf := Nat.factorial_mul_descFactorial (n:=k) (k:=k-s) (Nat.sub_le ..)
    rw [show k-(k-s)=s by omega] at hf
    have merge : C*t ≤ k.descFactorial (k-s) := by
      apply Nat.le_of_mul_le_mul_left (c:=s.factorial) _ (Nat.factorial_pos s)
      rw [hf]
      calc s.factorial * (C*t) ≤ (A*T.prod)*(C*t) := Nat.mul_le_mul_right _ hrem
           _ = k.factorial := by rw [← prod]; ac_rfl
    by_cases small : n ≤ A+C+t+T.sum+k.descFactorial (k-s)
    · apply from_anchors k n (A::C::t::T) (by simpa [s] using hlen)
        (by simpa [Nat.add_assoc] using lo) (by simpa [s,Nat.add_assoc] using small)
      · intro a ham
        have hm : a ∣ (A::C::t::T).prod := List.dvd_prod ham
        simpa [prod] using hm
      · intro z dz hz
        exact cover z dz (hz _ (by simp)) (hz _ (by simp))
          (fun a ha => hz _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))
    · apply ih (C*t) (Nat.le_trans hC (Nat.le_mul_of_pos_right C htpos)) (by omega) ht'
        (by rw [← prod]; ac_rfl)
      · intro z dz dA dCt rest
        apply cover z dz dA (dvd_trans (dvd_mul_right ..) dCt)
        intro a ha
        rcases List.mem_cons.mp ha with rfl|h
        · exact (dvd_mul_left ..).trans dCt
        · exact rest _ h
      · dsimp [s] at merge small
        omega

private theorem prime_card (k : ℕ) : k.factorial.primeFactors.card ≤ (k+1)/2 := by
  classical
  let P := k.factorial.primeFactors
  let f := fun p : ℕ => if p=2 then 0 else p/2
  have inj : Set.InjOn f P := by
    intro p hp q hq h
    have pp := Nat.prime_of_mem_primeFactors hp
    have pq := Nat.prime_of_mem_primeFactors hq
    have hp' := pp.two_le
    have hq' := pq.two_le
    dsimp [f] at h
    by_cases a : p=2 <;> by_cases b : q=2 <;> simp [a,b] at h ⊢
    · omega
    · omega
    · obtain ⟨u,hu⟩ := pp.odd_of_ne_two a
      obtain ⟨v,hv⟩ := pq.odd_of_ne_two b
      omega
  have sub : P.image f ⊆ range ((k+1)/2) := by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    have pp := Nat.prime_of_mem_primeFactors hp
    have pk := pp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)
    apply mem_range.mpr
    by_cases a : p=2
    · simp [f,a]; omega
    · obtain ⟨u,hu⟩ := pp.odd_of_ne_two a
      simp [f,a]; omega
  have := card_le_card sub
  simpa [card_image_of_injOn inj,P] using this

private theorem prime_exp_floor {k p : ℕ} (hp : p.Prime) : k/p ≤ k.factorial.factorization p := by
  have hm := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero (p*(k/p))) k.factorial_ne_zero).2
    (Nat.factorial_dvd_factorial (Nat.mul_div_le k p))
  have hh := hm p
  rw [Nat.factorization_factorial_mul hp] at hh
  omega

private theorem multiple_le_pow {p : ℕ} (hp : 2≤p) (j : ℕ) : p*j ≤ p^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hj : p≤p*(j+1) := by nlinarith
      rw [Nat.mul_succ,pow_succ]
      nlinarith

private theorem large_piece {k p : ℕ} (hp : p.Prime) (hpk : p≤k) :
    (k+1)/2 ≤ p^k.factorial.factorization p := by
  have pq : 1≤k/p := (Nat.le_div_iff_mul_le hp.pos).2 (by simpa)
  have big := multiple_le_pow hp.two_le (k/p)
  have mult := Nat.div_add_mod k p
  have rem := Nat.mod_lt k hp.pos
  have small : p≤p*(k/p) := by nlinarith
  have exp := Nat.pow_le_pow_right hp.pos (prime_exp_floor (k:=k) hp)
  omega

private theorem two_big (k : ℕ) (hk : 7≤k) : k ≤ 2^k.factorial.factorization 2 := by
  have exp := Nat.pow_le_pow_right (by decide : 0<2) (prime_exp_floor (k:=k) Nat.prime_two)
  suffices h : ∀ a : ℕ, 3≤a → 2*a+1 ≤ 2^a by
    have := h (k/2) (by omega); omega
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

private theorem three_big (k : ℕ) (hk : 7≤k) : k ≤ 3^k.factorial.factorization 3 := by
  have exp := Nat.pow_le_pow_right (by decide : 0<3) (prime_exp_floor (k:=k) Nat.prime_three)
  suffices h : ∀ a : ℕ, 2≤a → 3*a+2 ≤ 3^a by
    have := h (k/3) (by omega); omega
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

/-- Every total from the minimum feasible sum through twice the factorial is obtained
with the first block of consecutive factors alone. -/
theorem full_band (k n : ℕ) (hk : 7≤k)
    (lo : k + ∑ p ∈ k.factorial.primeFactors, (p^k.factorial.factorization p-1) ≤ n)
    (hi : n≤2*k.factorial) :
    ∃ x : Fin k → ℕ, (∀ i,0<x i) ∧ ∑ i,x i=n ∧ univ.lcm x=k.factorial := by
  classical
  let P := k.factorial.primeFactors
  let R := (P.erase 2).erase 3
  let w := fun p : ℕ => p^k.factorial.factorization p
  let T := R.toList.map w
  have h2 : 2∈P := Nat.prime_two.mem_primeFactors
    (Nat.prime_two.dvd_factorial.mpr (by omega)) k.factorial_ne_zero
  have h3 : 3∈P.erase 2 := mem_erase.mpr ⟨by decide,Nat.prime_three.mem_primeFactors
    (Nat.prime_three.dvd_factorial.mpr (by omega)) k.factorial_ne_zero⟩
  have rep : insert 2 (insert 3 R)=P := by
    dsimp [R]
    rw [insert_erase h3,insert_erase h2]
  have h3R : 3∉R := Finset.notMem_erase _ _
  have h2R : 2∉insert 3 R := by rw [show insert 3 R=P.erase 2 from insert_erase h3];simp
  have len : T.length+2=P.card := by
    rw [← rep,card_insert_of_notMem h2R,card_insert_of_notMem h3R]
    simp [T]
  have ze (p : ℕ) (hp : p∈P) : 0<w p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have HS : w 2+w 3+T.sum = ∑ p ∈ P,w p := by
    rw [←rep,sum_insert h2R,sum_insert h3R]
    dsimp [T]; rw [Finset.sum_map_toList]; exact Nat.add_assoc ..
  have total : ∑ p ∈ P,w p = (∑ p ∈ P,(w p-1))+P.card := by
    calc ∑ p ∈ P,w p = ∑ p ∈ P,((w p-1)+1) := sum_congr rfl (fun p hp => by have := ze p hp; omega)
         _ = _ := by simp [sum_add_distrib]
  have HP : w 2*(w 3*T.prod)=k.factorial := by
    calc _ = ∏ p ∈ P, w p := by
           rw [←rep,prod_insert h2R,prod_insert h3R]
           dsimp [T]; rw [Finset.prod_map_toList]
         _ = k.factorial := (Nat.prod_primeFactors_pow_factorization k.factorial_ne_zero).symm
  have he : 2∣w 2 := by
    have exp := prime_exp_floor (k:=k) Nat.prime_two
    have pos : 0<k.factorial.factorization 2 := by omega
    exact dvd_pow_self _ pos.ne'
  have card := prime_card k
  change P.card ≤ _ at card
  change k + ∑ p ∈ P, (w p-1) ≤ n at lo
  apply anchor_chain k n (w 2) (w 3) T hk (two_big k hk) he (three_big k hk) (by omega) _ HP _ (by omega) hi
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    have hpP : p∈P := mem_of_mem_erase (mem_of_mem_erase (Finset.mem_toList.mp hp))
    have pp := Nat.prime_of_mem_primeFactors hpP
    exact large_piece pp (pp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hpP))
  · intro d hd d2 d3 dT
    apply Nat.dvd_antisymm hd
    have dn : d≠0 := fun h => k.factorial_ne_zero (by simpa [h] using hd)
    apply (Nat.factorization_le_iff_dvd k.factorial_ne_zero dn).1
    intro p
    by_cases hp : p∈P
    · apply ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization dn).1
      rw [← rep,mem_insert,mem_insert] at hp
      rcases hp with rfl|rfl|hp
      · exact d2
      · exact d3
      · exact dT _ (List.mem_map.mpr ⟨p,Finset.mem_toList.mpr hp,rfl⟩)
    · have h : p∉k.factorial.factorization.support := by rwa [Nat.support_factorization]
      simp [Finsupp.notMem_support_iff.mp h]
/-- The lower comparison and its three elementary estimates are adapted from
YizhiJiao's reduction of MathOverflow 507228. -/
private lemma odd_le_three_pow (m : ℕ) : 2*m+1 ≤ 3^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ]
    omega

private lemma odd_prime_power_bound {p k : ℕ} (pp : p.Prime) (h : p ≠ 2) :
    p ^ k.factorial.factorization p ≤ 3^(k/2) := by
  obtain ⟨u, hu⟩ := pp.odd_of_ne_two h
  let e := k.factorial.factorization p
  have hval := Nat.sub_one_mul_factorization_factorial (n := k) pp
  have h₀ : (p-1)*e ≤ k := by dsimp [e]; omega
  have h₁ : p-1 = 2*u := by omega
  rw [h₁, Nat.mul_assoc] at h₀
  calc
    p ^ e ≤ (3^u)^e := Nat.pow_le_pow_left (by have := odd_le_three_pow u; omega) _
    _ = 3^(u*e) := (pow_mul _ _ _).symm
    _ ≤ 3^(k/2) := Nat.pow_le_pow_right (by decide) (by omega)

private lemma exponential_bound (m : ℕ) (hm : 20 ≤ m) :
    (2*m+4)*3^m ≤ 2^(2*m-1) := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    have ht : 2*(m+1)-1 = (2*m-1)+2 := by omega
    rw [pow_succ (3:ℕ), ht, pow_add]
    have hc : (2*(m+1)+4)*3 ≤ 4*(2*m+4) := by omega
    calc
      _ = ((2*(m+1)+4)*3)*3^m := by ring
      _ ≤ (4*(2*m+4))*3^m := Nat.mul_le_mul_right _ hc
      _ = 4*((2*m+4)*3^m) := by ring
      _ ≤ 4*2^(2*m-1) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- The least feasible sum never exceeds the proposed exponential threshold. -/
private theorem minimum_le_threshold (k : ℕ) (hk : 2 < k) :
    k + ∑ p ∈ k.factorial.primeFactors, (p^k.factorial.factorization p-1) ≤ 2^k-2 := by
  classical
  by_cases hsmall : k < 40
  · have table : ∀ j : Fin 40, 2 < j.val →
        j.val + ∑ p ∈ j.val.factorial.primeFactors, (p^j.val.factorial.factorization p-1) ≤ 2^j.val-2 := by
      decide +kernel
    exact table ⟨k,hsmall⟩ hk
  let m := k/2
  have hm : 20 ≤ m := by dsimp [m]; omega
  have hkm : 2*m ≤ k ∧ k ≤ 2*m+1 := by dsimp [m]; omega
  have binpos : 0 < ((2:ℕ).digits k).sum := by
    have hn : k ≠ 0 := by omega
    have hn' : (2:ℕ).digits k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
    exact (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hn)).trans_le
      (List.le_sum_of_mem (List.getLast_mem (l := (2:ℕ).digits k) (h := hn')))
  have twoExp := Nat.sub_one_mul_factorization_factorial (n := k) Nat.prime_two
  simp only [Nat.reduceSub, one_mul] at twoExp
  have twoBound := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show k.factorial.factorization 2 ≤ k-1 by omega)
  have inP : 2 ∈ k.factorial.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.prime_two.dvd_factorial.mpr (by omega),k.factorial_ne_zero⟩
  let S := k.factorial.primeFactors.erase 2
  have oddSum : (∑ p ∈ S, (p^k.factorial.factorization p-1)) ≤ k * 3^m := by
    calc
      _ ≤ ∑ _p ∈ S, 3^m := by
        apply sum_le_sum
        intro p hp
        have h := odd_prime_power_bound (k := k) (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp))
          (ne_of_mem_erase hp)
        dsimp only [m]
        omega
      _ = S.card * 3^m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ((show S.card ≤ k.factorial.primeFactors.card from card_erase_le).trans (show k.factorial.primeFactors.card ≤ k by have := prime_card k; omega))
  have full := add_sum_erase k.factorial.primeFactors (fun p => p^k.factorial.factorization p-1) inP
  change _ + (∑ p ∈ S, (p^k.factorial.factorization p-1)) = _ at full
  have hm3 := odd_le_three_pow m
  have h₀ : k + 2 ≤ 2*3^m := by omega
  have h₁ := Nat.mul_le_mul_right (3^m) (show k ≤ 2*m+2 by omega)
  have h₂ : k+k*3^m+2 ≤ (2*m+4)*3^m := by nlinarith only [h₀,h₁]
  have h₃ := (h₂.trans (exponential_bound m hm)).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2*m-1 ≤ k-1 by omega))
  have endpow : (2:ℕ)^k = 2^(k-1)*2 := by
    conv_lhs => rw [show k=k-1+1 by omega, pow_succ]
  omega


/-- All sums up to the factorial-radix endpoint have witnesses in the first block. -/
theorem complete_factorial_interval (k n : ℕ) (hk : 7≤k)
    (lo : k + ∑ p ∈ k.factorial.primeFactors, (p^k.factorial.factorization p-1) ≤ n)
    (hi : n ≤ k.factorial + ∑ i ∈ Finset.range (k-1), k.descFactorial (i+1)) :
    ∃ x : Fin k → ℕ, (∀ i,0<x i) ∧ ∑ i,x i=n ∧ univ.lcm x=k.factorial := by
  by_cases small : n ≤ 2*k.factorial
  · exact full_band k n hk lo small
  · have hfk : k≤k.factorial := Nat.self_le_factorial _
    exact factorial_band_wide k n (by omega) (by omega) hi

/-- The remaining bounded range in which the first block of k consecutive integers can still supply the LCM. -/
def H1 : Prop := ∀ k : ℕ, 7 ≤ k → ∀ n : ℕ, 2^k-2 < n →
  k.factorial + (∑ i ∈ Finset.range (k-1), k.descFactorial (i+1)) < n → n ≤ k*k.factorial →
  (¬ ∃ (t q : ℕ) (x : Fin k → ℕ), 0 < t ∧ 0<q ∧ (∀ i, 0<x i) ∧
    2^k-2 ≤ ∑ i, x i ∧ (∑ i, x i) < n ∧
    Finset.univ.lcm x = ∏ j ∈ Finset.range k, (t+j) ∧
    (let P := ∏ j ∈ Finset.range k, (t+j)
     n = (∑ i, x i) + (∑ i, x i * (k.factorial*P*(P/(t+i.val))))*q)) →
  ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
    ∃ t : ℕ, 0 < t ∧ Finset.univ.lcm x = ∏ j ∈ Finset.range k, (t+j)

/-- The unbounded range beyond the largest possible sum of k divisors of k!. -/
def H2 : Prop := ∀ k : ℕ, 7 ≤ k → ∀ n : ℕ, 2^k-2 < n → k*k.factorial < n →
  (¬ ∃ (t q : ℕ) (x : Fin k → ℕ), 0 < t ∧ 0<q ∧ (∀ i, 0<x i) ∧
    2^k-2 ≤ ∑ i, x i ∧ (∑ i, x i) < n ∧
    Finset.univ.lcm x = ∏ j ∈ Finset.range k, (t+j) ∧
    (let P := ∏ j ∈ Finset.range k, (t+j)
     n = (∑ i, x i) + (∑ i, x i * (k.factorial*P*(P/(t+i.val))))*q)) →
  ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
    ∃ t : ℕ, 0 < t ∧ Finset.univ.lcm x = ∏ j ∈ Finset.range k, (t+j)
theorem main : H1 → H2 → OMA.R_oeis_a392684_R1.H2 := by
  intro bounded tail k hk n hn hs
  by_cases h : n ≤ k.factorial + ∑ i ∈ Finset.range (k-1), k.descFactorial (i+1)
  · obtain ⟨x,hx,he,hL⟩ := complete_factorial_interval k n hk
      ((minimum_le_threshold k (by omega)).trans hn.le) h
    exact ⟨x,hx,he,1,by decide,hL.trans (by simpa only [Nat.add_comm 1] using Nat.factorial_eq_prod_range_add_one k)⟩
  · by_cases low : n≤k*k.factorial
    · exact bounded k hk n hn (by omega) low hs
    · exact tail k hk n hn (by omega) hs

end OMA.R_oeis_a392684_R1_H2_R1
