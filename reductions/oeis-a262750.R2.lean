import OMAStatements.S_oeis_a262750

-- Credit: @StarrySky123123
-- Source: https://oeis.org/A262750
-- Source: https://oeis.org/A262747

/-!
# A262750 by descent from an oversized representation

The finite range through 2^20 - 1 is discharged here by shifting
sets of squares. The four exceptional minima are proved separately.

Both remaining problems ask for any strictly smaller admissible index,
without a square-root bound on that index. This keeps the zero fallback
in the definition and never assumes that every input is represented.
For residue 3, comparison modulo four forces an odd prime power, giving
a thin interval for the sum of two squares.
-/

namespace OMA.R_oeis_a262750_R2
open OMA.S_oeis_a262750

/-- Descent between prime powers for the residue-three tail.
The immediate representation at 2 has already been excluded. -/
def H1 : Prop :=
  ∀ p e x y : ℕ, p.Prime → p%4=3 → x^2+y^2 < p^(2*e+1) →
    let n := p^(2*e+1)*(p-1)+x^2+y^2
    1048576 ≤ n → n%4=3 →
    (∀ k : ℕ, 0<k → k<p^(e+1) → k*k.totient<n) →
    (¬∃ r s : ℕ, n=2+r^2+s^2) →
    ∃ q j r s : ℕ, q.Prime ∧ q%4=3 ∧ q^(j+1)<p^(e+1) ∧
      n=q^(2*j+1)*(q-1)+r^2+s^2

/-- In the other three residues, descend only when the complementary
sum is smaller than z times the totient deficit of z. -/
def H2 : Prop :=
  ∀ z x y : ℕ, 2<z → Even (x*y*z) → x^2+y^2 < z*(z-z.totient) →
    let n := z*z.totient+x^2+y^2
    1048576 ≤ n → n%4≠3 →
    (∀ k : ℕ, 0<k → k<z → k*k.totient<n) →
    ∃ v r s : ℕ, 0<v ∧ v<z ∧ n=v*v.totient+r^2+s^2 ∧ Even (r*s*v)

theorem square_phi (z : ℕ) : (z^2).totient=z*z.totient := by
  have a := Nat.totient_mul_prod_primeFactors (z^2)
  rw [Nat.primeFactors_pow z (by decide : (2:ℕ)≠0)] at a
  apply Nat.mul_right_cancel (show 0 < ∏ p ∈ z.primeFactors, p from
    Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos)
  rw [a,mul_assoc z z.totient, Nat.totient_mul_prod_primeFactors]
  ring

private lemma sq_rem (u : ℕ) : u^2%4=0 ∨ u^2%4=1 := by
  rw [Nat.pow_mod]
  have : u%4≤3 := by omega
  interval_cases u%4 <;> decide

theorem sparse {n z x y : ℕ} (hz : 2 < z) (hn : n%4=3)
    (h : n=z*z.totient+x^2+y^2) :
    ∃ p e : ℕ, p.Prime ∧ p%4=3 ∧ z=p^(e+1) := by
  have no : ¬4 ∣ z*z.totient := by
    have sx := sq_rem x
    have sy := sq_rem y
    omega
  have odd : ¬2 ∣ z := by
    intro he
    exact no (Nat.mul_dvd_mul he (Nat.totient_even hz).two_dvd)
  have key : ¬4 ∣ ∏ p ∈ z.primeFactors, (p-1) := by
    intro bad
    apply no
    rw [Nat.totient_eq_div_primeFactors_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right bad _) _
  let p := z.minFac
  have pr : p.Prime := Nat.minFac_prime (by omega)
  have dv : p ∣ z := Nat.minFac_dvd z
  have pm : p ∈ z.primeFactors := Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩
  have parity (d : ℕ) (hd : d.Prime) (vd : d ∣ z) : d%2=1 := by
    exact hd.eq_two_or_odd.resolve_left (fun e => odd (e ▸ vd))
  have h4 : p%4=3 := by
    have b := parity p pr dv
    by_contra bad
    exact key (dvd_trans (show 4 ∣ p-1 by omega)
      (Finset.dvd_prod_of_mem (fun v : ℕ => v-1) pm))
  have uq : ∀ {d : ℕ}, Nat.Prime d → d ∣ z → d=p := by
    intro d hd vd
    by_contra ne
    have dm := Nat.mem_primeFactors.mpr ⟨hd,vd,show z≠0 by omega⟩
    have em := Finset.mem_erase.mpr ⟨ne,dm⟩
    have pd := parity d hd vd
    apply key
    rw [← Finset.mul_prod_erase _ (fun v : ℕ => v-1) pm]
    exact Nat.mul_dvd_mul (show 2 ∣ p-1 by omega)
      (dvd_trans (show 2 ∣ d-1 by omega) (Finset.dvd_prod_of_mem (fun v => v-1) em))
  have pow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : z≠0) uq
  cases hlen : z.primeFactorsList.length with
  | zero => rw [hlen,pow_zero] at pow;omega
  | succ e => exact ⟨p,e,pr,h4,by rw [hlen] at pow;exact pow⟩

theorem pshift {p : ℕ} (hp : p.Prime) (e : ℕ) :
    let z := p^(e+1)
    z*z.totient=p^(2*e+1)*(p-1) ∧ z^2=z*z.totient+p^(2*e+1) := by
  intro z
  have sqz : z^2=p^(2*e+1+1) := by
    unfold z
    rw [← pow_mul,show (e+1)*2=2*e+1+1 by omega]
  rw [← square_phi,sqz,Nat.totient_prime_pow_succ hp]
  exact ⟨rfl,by rw [pow_succ p (2*e+1),← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_lt.le]⟩

private theorem extract (n : ℕ) (h : 0 < a n) :
    (∃ x y : ℕ, n=a n*(a n).totient+x^2+y^2 ∧ Even (x*y*a n)) ∧
    ∀ k : ℕ, 0<k → k<a n → k*k.totient < n := by
  let S := {z : ℕ | 0 < z ∧
    (∃ x y : ℤ, (n : ℤ) - (Nat.totient (z ^ 2) : ℤ) = x ^ 2 + y ^ 2 ∧ Even (x * y * z)) ∧
    ∀ k : ℕ, 0 < k → k < z → Nat.totient (k ^ 2) < n}
  change 0 < sInf S at h
  have ne : S.Nonempty := by
    by_contra ht
    rw [Set.not_nonempty_iff_eq_empty.mp ht] at h
    simp at h
  have mem : a n ∈ S := Nat.sInf_mem ne
  obtain ⟨_,⟨x,y,eq,ev⟩,c⟩ := mem
  refine ⟨⟨x.natAbs,y.natAbs,?_,?_⟩,fun k hk kt => by rw [← square_phi];exact c k hk kt⟩
  · rw [square_phi] at eq
    have nat : (n:ℤ)=↑(a n*(a n).totient) + (x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2 := by
      rw [Int.natCast_natAbs,Int.natCast_natAbs,sq_abs,sq_abs]
      omega
    exact_mod_cast nat
  · obtain ⟨w,hw⟩ := ev
    rw [← two_mul] at hw
    have g := congrArg Int.natAbs hw
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul] at g
    exact ⟨w.natAbs,by rw [← two_mul];exact g⟩

theorem offer {n z x y : ℕ} (hz : 0<z) (eq : n=z*z.totient+x^2+y^2) (ev : Even (x*y*z))
    (before : ∀ k : ℕ, 0<k → k<z → k*k.totient<n) : 0 < a n ∧ a n ≤ z := by
  let S := {z : ℕ | 0 < z ∧
    (∃ x y : ℤ, (n : ℤ) - (Nat.totient (z ^ 2) : ℤ) = x ^ 2 + y ^ 2 ∧ Even (x * y * z)) ∧
    ∀ k : ℕ, 0 < k → k < z → Nat.totient (k ^ 2) < n}
  have mem : z ∈ S := by
    refine ⟨hz,⟨x,y,?_,?_⟩,fun k hk kt => by rw [square_phi];exact before k hk kt⟩
    · rw [square_phi,sub_eq_iff_eq_add]
      exact_mod_cast (show n=x^2+y^2+z*z.totient by omega)
    · exact_mod_cast ev
  have h : sInf S ∈ S := Nat.sInf_mem ⟨z,mem⟩
  exact ⟨h.1,Nat.sInf_le mem⟩

theorem small_bound {n z x y : ℕ} (hz : 0<z) (zu : z^2 ≤ n)
    (eq : n=z*z.totient+x^2+y^2) (ev : Even (x*y*z)) : 0<a n ∧ a n ^ 2 ≤ n := by
  have t := offer hz eq ev (by
    intro k _ hk
    rw [← square_phi]
    exact (Nat.totient_le _).trans_lt (by nlinarith))
  exact ⟨t.1,(Nat.pow_le_pow_left t.2 2).trans zu⟩

private theorem exact_small (n z x y : ℕ) (hn : n≤32) (hz : z≤6) (hp : 0<z)
    (he : n=z*z.totient+x^2+y^2) (ev : Even (x*y*z))
    (early : ∀ k : Fin 6, 0<k.val → k.val<z → k.val*k.val.totient<n)
    (cert : ∀ u v w : Fin 6, 0<u.val → u.val<z →
      n=u.val*u.val.totient+v.val^2+w.val^2 → ¬ Even (v.val*w.val*u.val)) :
    a n=z := by
  have t := offer hp he ev (fun k h l => early ⟨k,by omega⟩ h l)
  apply le_antisymm t.2
  by_contra! bad
  obtain ⟨⟨r,s,g,b⟩,_⟩ := extract n t.1
  have au : a n < 6 := by omega
  have ru : r < 6 := by nlinarith
  have su : s < 6 := by nlinarith
  exact cert ⟨_,au⟩ ⟨_,ru⟩ ⟨_,su⟩ t.1 bad g b

theorem exceptions : a 3=2 ∧ a 8=4 ∧ a 13=4 ∧ a 32=6 := by
  refine ⟨exact_small 3 2 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_,exact_small 8 4 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    exact_small 13 4 1 2 ?_ ?_ ?_ ?_ ?_ ?_ ?_,exact_small 32 6 2 4 ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    decide +kernel

private theorem fold_hit (f : ℕ → ℕ) (l : List ℕ) (q : ℕ) :
    (l.foldr (fun j m => f j ||| m) 0).testBit q=true ↔ ∃ i∈l, (f i).testBit q=true := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,ih]
    simp

private theorem shifted {a b q : ℕ} (h : (a <<< b).testBit q=true) :
    b ≤ q ∧ a.testBit (q-b)=true := by
  rwa [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h

private theorem at_pos {a n : ℕ} (h : ((1:ℕ) <<< a).testBit n=true) : n=a := by
  obtain ⟨le,eq⟩ := shifted h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at eq
  omega

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8500000 in
theorem initial_range (n : ℕ) (hn : 1 ≤ n) (hi : n < 1048576)
    (ho : n ∉ ({3,8,13,32} : Finset ℕ)) :
    ∃ z x y : ℕ, 0 < z ∧ z^2 ≤ n ∧ n=z*z.totient+x^2+y^2 ∧ Even (x*y*z) := by
  let un := fun (f : ℕ → ℕ) (l : List ℕ) => l.foldr (fun i a => f i ||| a) 0
  let mask := ((1:ℕ) <<< 1048576)-1
  let sqBits := un (fun x => 1 <<< (x*x)) (List.range 1024)
  let sumBits := fun d : ℕ => un (fun y => sqBits <<< ((d*y)*(d*y))) (List.range (1024/d))
  let row := fun z : ℕ =>
    let s := if z%2=0 then sumBits 1 else sumBits 2
    ((s <<< (z*z.totient)) >>> (z*z)) <<< (z*z)
  let table := un (fun i => row (i+1)) (List.range 163)
  let skip := un (fun n => 1 <<< n) [0,3,8,13,32]
  have cert : (table ||| skip) &&& mask = mask := by
    dsimp only [table,skip,row,sumBits,sqBits,un,mask]
    decide +kernel
  have bit : mask.testBit n=true := by
    have reach (w j : ℕ) (lt : j < w) : (((1:ℕ) <<< w)-1).testBit j=true := by
      rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      exact lt
    exact reach _ n hi
  have no : skip.testBit n≠true := by
    intro t
    obtain ⟨a,ha,hit⟩ := (fold_hit _ _ n).mp t
    simp only [Finset.mem_insert,Finset.mem_singleton] at ho
    have h := at_pos hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    omega
  have step := congrArg (fun x : ℕ => x.testBit n) cert
  change ((table ||| skip) &&& mask).testBit n = mask.testBit n at step
  rw [Nat.testBit_and,Nat.testBit_or,bit,Bool.and_true,Bool.or_eq_true] at step
  obtain ⟨i,_,hit⟩ := (fold_hit _ _ _).mp (step.resolve_right no)
  let z := i+1
  let d := if z%2=0 then 1 else 2
  change (row z).testBit n=true at hit
  have eq : (if z%2=0 then sumBits 1 else sumBits 2)=sumBits d := by unfold d;split <;> rfl
  unfold row at hit
  dsimp only at hit
  rw [eq] at hit
  obtain ⟨lo,h⟩ := shifted hit
  rw [Nat.testBit_shiftRight,Nat.add_sub_of_le lo] at h
  obtain ⟨r,v⟩ := shifted h
  obtain ⟨y,_,q⟩ := (fold_hit _ _ _).mp v
  obtain ⟨u,w⟩ := shifted q
  obtain ⟨x,_,a⟩ := (fold_hit _ _ _).mp w
  have b := at_pos a
  refine ⟨z,x,d*y,by unfold z;omega,by rw [sq];exact lo,?_,?_⟩
  · simp only [sq]
    omega
  · by_cases hz : z%2=0
    · exact (Nat.even_iff.mpr hz).mul_left _
    · have hd : d=2 := if_neg hz
      exact (((show Even d by rw [hd];decide).mul_right y).mul_left x).mul_right z

private theorem automatic_parity {z x y n : ℕ} (hz : 2<z) (hn : n%4=3)
    (h : n=z*z.totient+x^2+y^2) : Even (x*y*z) := by
  have h0 := ((Nat.totient_even hz).mul_left z)
  have h1 : Odd n := Nat.odd_iff.mpr (by omega)
  by_cases a : Even x
  · exact ((a.mul_right y).mul_right z)
  by_cases b : Even y
  · exact ((b.mul_left x).mul_right z)
  have o : Even (x^2+y^2) := ((Nat.not_even_iff_odd.mp a).pow).add_odd
    (Nat.not_even_iff_odd.mp b).pow
  have v : Even n := by
    rw [h,add_assoc]
    exact h0.add o
  exact (Nat.not_even_iff_odd.mpr h1 v).elim

private theorem descend_three (H : H1) {z n x y : ℕ} (hn : 1048576 ≤ n) (hr : n%4=3)
    (hz : 2<z) (bad : n < z^2) (eq : n=z*z.totient+x^2+y^2)
    (pre : ∀ k : ℕ, 0<k → k<z → k*k.totient<n) : a n < z := by
  by_cases fast : ∃ r s : ℕ, n=2+r^2+s^2
  · obtain ⟨r,s,e⟩ := fast
    have t := offer (z:=2) (x:=r) (y:=s) (by decide)
      (by rw [show 2*Nat.totient 2=2 by decide];exact e)
      ((show Even (2:ℕ) by decide).mul_left _) (fun k h l => pre k h (by omega))
    exact t.2.trans_lt hz
  obtain ⟨p,e,hp,h4,rfl⟩ := sparse hz hr eq
  obtain ⟨a1,a2⟩ := pshift hp e
  have small : x^2+y^2 < p^(2*e+1) := by omega
  have E : n=p^(2*e+1)*(p-1)+x^2+y^2 := by omega
  obtain ⟨q,j,r,s,hq,q4,ql,qu⟩ :=
    H p e x y hp h4 small (by omega) (by omega) (fun k h l => (pre k h l).trans_eq E)
      (by rwa [← E])
  have ql' : 2 < q^(j+1) :=
    lt_of_lt_of_le (by omega : 2 < q) (Nat.le_self_pow (by omega) q)
  have ne : n=q^(j+1)*(q^(j+1)).totient+r^2+s^2 := by rw [(pshift hq j).1,E]; exact qu
  exact (offer (by omega) ne (automatic_parity ql' hr ne)
    (fun k h l => pre k h (l.trans ql))).2.trans_lt ql

theorem finite_part (n : ℕ) (hn : 1 ≤ n) (hi : n < 1048576) :
    a n ^ 2 ≤ n ↔ n ∉ ({3,8,13,32} : Finset ℕ) := by
  constructor
  · intro h mem
    obtain ⟨h3,h8,h13,h32⟩ := exceptions
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> first
      | rw [h3] at h; exact (by decide : ¬ (2:ℕ)^2 ≤ 3) h
      | rw [h8] at h; exact (by decide : ¬ (4:ℕ)^2 ≤ 8) h
      | rw [h13] at h; exact (by decide : ¬ (4:ℕ)^2 ≤ 13) h
      | rw [h32] at h; exact (by decide : ¬ (6:ℕ)^2 ≤ 32) h
  · intro ho
    obtain ⟨_,_,_,p,q,e,v⟩ := initial_range n hn hi ho
    exact (small_bound p q e v).2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262750.main := by
  intro h1 h2 n hn
  by_cases hi : n<1048576
  · exact finite_part n hn hi
  rw [iff_true_intro (show n ∉ ({3,8,13,32} : Finset ℕ) by
    simp only [Finset.mem_insert,Finset.mem_singleton];omega),iff_true]
  by_contra! bad
  have hz : 2 < a n := by
    by_contra! le
    have := Nat.pow_le_pow_left le 2
    omega
  obtain ⟨⟨x,y,e,v⟩,pre⟩ := extract n (by omega)
  by_cases hr : n%4=3
  · exact (lt_irrefl _ (descend_three h1 (by omega) hr hz bad e pre))
  · have t : x^2+y^2 < a n*(a n-(a n).totient) := by
      rw [Nat.mul_sub,← sq]
      omega
    obtain ⟨w,r,s,p,l,u,b⟩ := h2 _ _ _ hz v t (by omega) (by omega)
      (fun k h g => (pre k h g).trans_eq e)
    rw [← e] at u
    exact l.not_ge (offer p u b (fun k h g => pre k h (g.trans l))).2

end OMA.R_oeis_a262750_R2
