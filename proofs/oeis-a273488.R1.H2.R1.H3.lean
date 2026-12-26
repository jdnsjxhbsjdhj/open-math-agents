import OMAReductions.R_oeis_a273488_R1_H2_R1

/-!
# A273488. A progression of admissible cube roots

For @AlbertYe2's mixed-modulus reduction, sift a block of consecutive
terms b + di. Each relevant prime strikes one residue class of indices.
Through 16 primes, compare the direct union bound with a list of the
smallest possible divisors. From 17 onwards the product of the primes
grows by at least 67 at each step, faster than the cube of the trial
count. The surviving density is at least (4/5)^k, up to an absolute
counting error below 2^k, by induction on the set of primes.

Below 168³, the large analytic factor is out of reach of the trial
roots. In the central window the factor 16 supplies the extra room
needed for the shorter interval. All estimates are uniform in the
prescribed residue modulo d.
-/

namespace CubeAvoid

open Finset

def lower (i : ℕ) : ℕ :=
  ([5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] : List ℕ).getD i 67

private theorem lower_tail (i : ℕ) (h : 16 ≤ i) : lower i = 67 := by
  unfold lower
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none] <;> first | rfl | exact h

private theorem lower_step (i p : ℕ) (hp : p.Prime) (h : lower i < p) :
    lower (i + 1) ≤ p := by
  by_cases hi : i < 16
  · by_cases h67 : p < 67
    · have gap : ∀ q : Fin 67, q.val.Prime → ∀ j : Fin 16,
          lower j.val < q.val → lower (j.val + 1) ≤ q.val := by decide +kernel
      exact gap ⟨p,h67⟩ hp ⟨i,hi⟩ h
    · have small : ∀ j : Fin 16, lower (j.val + 1) ≤ 67 := by decide +kernel
      exact (small ⟨i,hi⟩).trans (le_of_not_gt h67)
  · rw [lower_tail i (by omega)] at h
    rw [lower_tail (i + 1) (by omega)]
    exact h.le

theorem order_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p)
    (i : Fin s.card) : lower i.val ≤ s.orderEmbOfFin rfl i := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact (hs _ (s.orderEmbOfFin_mem rfl ⟨0,hi⟩)).2
  | succ i ih =>
    have hj : i < s.card := Nat.lt_of_succ_lt hi
    have hlt : (⟨i,hj⟩ : Fin s.card) < ⟨i+1,hi⟩ := Nat.lt_succ_self i
    exact lower_step i _ (hs _ (s.orderEmbOfFin_mem rfl ⟨i+1,hi⟩)).1
      (lt_of_le_of_lt (ih hj) ((s.orderEmbOfFin rfl).strictMono hlt))

end CubeAvoid

namespace CubeAvoid
open Finset

/-- Number of successive trials needed for k distinct forbidden primes. -/
def trials (k : ℕ) : ℕ :=
  if k ≤ 16 then ([1,2,3,4,5,7,9,10,64] : List ℕ).getD k 128
  else 5^k / 2^k + 1

def baseProd (k : ℕ) := ∏ i ∈ range k, lower i

theorem safe_count (k : ℕ) (hk : k ≤ 16) :
    (∑ i ∈ range k, ((trials k-1)/lower i + 1)) < trials k := by
  interval_cases k <;> decide +kernel

theorem three_growth (k : ℕ) (hk : 17 ≤ k) : trials (k+1) ≤ 3 * trials k := by
  have h : 5^k < (5^k / 2^k + 1) * 2^k :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
  rw [trials,trials,if_neg (by omega),if_neg (by omega), Nat.succ_le_iff]
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  rw [pow_succ, pow_succ]
  nlinarith only [h, Nat.zero_le (5^k)]

theorem base_large (k : ℕ) (hk : 7 ≤ k) :
    2304 * (trials k)^3 ≤ baseProd k := by
  by_cases h : k ≤ 16
  · interval_cases k <;> decide +kernel
  have start : 17 ≤ k := by omega
  clear hk h
  induction k, start using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    have v : lower k = 67 := by
      unfold lower
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none]
      · rfl
      · change 16 ≤ k
        omega
    rw [baseProd, prod_range_succ, v]
    calc
      _ ≤ 2304*(3*trials k)^3 := by gcongr; exact three_growth k hk
      _ = (2304*(trials k)^3)*27 := by ring
      _ ≤ _ := Nat.mul_le_mul ih (by decide)

theorem lower_pos (i : ℕ) : 0 < lower i := by
  by_cases h : i < 16
  · interval_cases i <;> decide
  unfold lower
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none]
  · decide
  · change 16 ≤ i
    omega

theorem compare_all (s : Finset ℕ)
    (ho : ∀ i : Fin s.card, lower i.val ≤ s.orderEmbOfFin rfl i) :
    baseProd s.card ≤ ∏ p ∈ s, p ∧
    (s.card ≤ 16 → (∑ p ∈ s, ((trials s.card-1)/p + 1)) < trials s.card) := by
  constructor
  · calc
      _ = ∏ i : Fin s.card, lower i.val := (Fin.prod_univ_eq_prod_range lower s.card).symm
      _ ≤ ∏ i : Fin s.card, s.orderEmbOfFin rfl i :=
        Finset.prod_le_prod' (fun i _ => ho i)
      _ = _ := by
        simpa only [map_orderEmbOfFin_univ] using!
          (Finset.prod_map univ (s.orderEmbOfFin rfl).toEmbedding (fun p : ℕ => p)).symm
  · intro h
    let g := fun p : ℕ => (trials s.card - 1)/p + 1
    calc
      _ = ∑ i : Fin s.card, g (s.orderEmbOfFin rfl i) := by
        simpa only [map_orderEmbOfFin_univ] using!
          (Finset.sum_map univ (s.orderEmbOfFin rfl).toEmbedding g)
      _ ≤ ∑ i : Fin s.card, g (lower i.val) := by
        refine Finset.sum_le_sum fun i _ => Nat.add_le_add_right ?_ 1
        exact Nat.div_le_div_left (ho i) (lower_pos _)
      _ = ∑ i ∈ range s.card, g (lower i) := Fin.sum_univ_eq_sum_range (g ∘ lower) s.card
      _ < _ := safe_count _ h

end CubeAvoid

namespace CubeAvoid
open Finset

theorem wide_of (d n L : ℕ) (hd : d ≤ 6) (h : d*(2095*L^3) ≤ n) :
    (31*d*L)^3 ≤ 8^3*n := by
  have e : d^2 ≤ 36 := (Nat.pow_le_pow_left hd 2).trans (by decide)
  calc
    _ = d^2*(31^3*d*L^3) := by ring
    _ ≤ 36*(31^3*d*L^3) := Nat.mul_le_mul_right _ e
    _ ≤ 8^3*(d*(2095*L^3)) := by nlinarith only [Nat.zero_le (d*L^3)]
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem central_of (d n L : ℕ) (hd : d ≤ 6) (h : 8*d*(2304*L^3) ≤ n) :
    (8*d*L)^3 ≤ n := by
  have e : d^2 ≤ 36 := (Nat.pow_le_pow_left hd 2).trans (by decide)
  calc
    _ = d^2*(8^3*d*L^3) := by ring
    _ ≤ 36*(8^3*d*L^3) := Nat.mul_le_mul_right _ e
    _ = 8*d*(2304*L^3) := by ring
    _ ≤ _ := h

theorem fits (d n k : ℕ) (hd : d ≤ 6)
    (h : d * baseProd k ≤ n)
    (hs : n < 168^3 → d * baseProd k * 10000 ≤ n)
    (hc : 16 ∣ n → 8*d * baseProd k ≤ n)
    (hb : ∀ j, 7 ≤ j → 2304 * (trials j)^3 ≤ baseProd j) :
    (31*d*trials k)^3 ≤ 8^3*n ∧
      (432^3 ≤ n → 16 ∣ n → (8*d*trials k)^3 ≤ n) := by
  by_cases hk : 7 ≤ k
  · have e := hb k hk
    exact ⟨wide_of d n _ hd ((Nat.mul_le_mul_left d
        ((Nat.mul_le_mul_right _ (by decide : 2095 ≤ 2304)).trans e)).trans h),
      fun _ hv => central_of d n _ hd ((Nat.mul_le_mul_left (8*d) e).trans (hc hv))⟩
  constructor
  · by_cases hn : 168^3 ≤ n
    · by_cases six : k = 6
      · subst k
        exact wide_of d n _ hd ((Nat.mul_le_mul_left d (by decide +kernel :
          2095 * (trials 6)^3 ≤ baseProd 6)).trans h)
      · have le : trials k ≤ 7 := by
          have : k ≤ 5 := by omega
          interval_cases k <;> decide
        calc
          _ ≤ (31*6*7)^3 := by gcongr
          _ ≤ 8^3*168^3 := by decide
          _ ≤ _ := Nat.mul_le_mul_left _ hn
    · apply wide_of d n _ hd
      have b := hs (by omega)
      rw [mul_assoc] at b
      apply le_trans _ b
      apply Nat.mul_le_mul_left
      interval_cases k <;> decide +kernel
  · intro hn _
    have le : trials k ≤ 9 := by interval_cases k <;> decide
    calc
      _ ≤ (8*6*9)^3 := by gcongr
      _ = 432^3 := by decide
      _ ≤ _ := hn

end CubeAvoid

namespace CubeAvoid
open Finset

theorem clean {p d : ℕ} (hp : p.Prime) (h : 5 ≤ p)
    (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6) : p.Coprime (8*d) := by
  have p2 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))
  have p3 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega))
  have p8 : p.Coprime 8 := p2.pow_right 3
  apply p8.mul_right
  rcases hd with rfl|rfl|rfl|rfl
  · simp
  · exact p2
  · exact p3
  · exact p2.mul_right p3

/-- The large base of a small input is invisible to the interval sieve.
Its prime divisors exceed every possible trial, but its size guarantees
room for the trials needed for the remaining primes. -/
theorem big_part {k : ℕ}
    (base : (k.Prime ∧ 10000 ≤ k) ∨
      ∃ s : Finset ℕ, (∏ q ∈ s, q) = k ∧ (∀ q ∈ s, q.Prime) ∧
      ((s.card = 2 ∧ ∀ q ∈ s, 1024 ≤ q) ∨
       (s.card = 3 ∧ ∀ q ∈ s, 400 ≤ q) ∨
       (s.card = 4 ∧ ∀ q ∈ s, 256 ≤ q))) :
    10000 ≤ k ∧ ∀ p : ℕ, p.Prime → p ∣ k → 256 ≤ p := by
  rcases base with ⟨hp, big⟩|⟨s,rfl,hs,size⟩
  · exact ⟨big, fun p prime div => by
      have := (Nat.prime_dvd_prime_iff_eq prime hp).mp div
      omega⟩
  have ge : ∀ q ∈ s, 256 ≤ q := by
    intro q hq
    rcases size with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩ <;> have := e q hq <;> omega
  constructor
  · calc
      _ ≤ 256^s.card := by
        rcases size with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> decide
      _ = ∏ _q ∈ s, 256 := by rw [prod_const]
      _ ≤ _ := Finset.prod_le_prod' ge
  · intro p hp hd
    obtain ⟨q,hq,dvd⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
    have e := (Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp dvd
    exact e.symm ▸ ge q hq

theorem pack (n d : ℕ) (S : Finset ℕ) (hn : 0 < n)
    (hd : d=1 ∨ d=2 ∨ d=3 ∨ d=6) (dv : d ∣ n)
    (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ p ∣ n)
    (sm : n < 168^3 → ∀ p ∈ S, p < 256)
    (hb : n < 168^3 → ∃ k : ℕ, k ∣ n ∧ 10000 ≤ k ∧ ∀ p : ℕ, p.Prime → p ∣ k → 256 ≤ p) :
    d * (∏ p ∈ S, p) ≤ n ∧
    (n < 168^3 → d * (∏ p ∈ S, p) * 10000 ≤ n) ∧
    (16 ∣ n → 8*d * (∏ p ∈ S, p) ≤ n) := by
  have cp : (∏ p ∈ S, p).Coprime (8*d) :=
    Nat.coprime_prod_left_iff.mpr fun p h => clean (hs p h).1 (hs p h).2.1 hd
  have sub : S ⊆ n.primeFactors := fun p h =>
    Nat.mem_primeFactors.mpr ⟨(hs p h).1, (hs p h).2.2, hn.ne'⟩
  have fact : (∏ p ∈ S, p) ∣ n :=
    (prod_dvd_prod_of_subset _ _ (fun p => p) sub).trans (Nat.prod_primeFactors_dvd n)
  have full := (Nat.Coprime.of_dvd_left (dvd_mul_left d 8) cp.symm).mul_dvd_of_dvd_of_dvd dv fact
  refine ⟨Nat.le_of_dvd hn full, ?_, ?_⟩
  · intro low
    obtain ⟨k,hk,big,pr⟩ := hb low
    have h2 : d.Coprime k := by
      have l : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h => by have := pr 2 Nat.prime_two h; omega)
      have r : Nat.Coprime 3 k := Nat.prime_three.coprime_iff_not_dvd.mpr
        (fun h => by have := pr 3 Nat.prime_three h; omega)
      rcases hd with rfl|rfl|rfl|rfl
      · simp
      · exact l
      · exact r
      · exact l.mul_left r
    have h3 : (∏ p ∈ S, p).Coprime k := by
      apply Nat.coprime_prod_left_iff.mpr
      intro p h
      exact (hs p h).1.coprime_iff_not_dvd.mpr (fun f => (sm low p h).not_ge (pr p (hs p h).1 f))
    exact (Nat.mul_le_mul_left _ big).trans
      (Nat.le_of_dvd hn ((h2.mul_left h3).mul_dvd_of_dvd_of_dvd full hk))
  · intro h16
    have h : 8*d ∣ n := by rcases hd with rfl|rfl|rfl|rfl <;> omega
    exact Nat.le_of_dvd hn (cp.symm.mul_dvd_of_dvd_of_dvd h fact)
end CubeAvoid

namespace CubeAvoid

private theorem grid (d a L : ℕ) (hd : 0 < d) (ha : a < d) (x : ℝ) (start : (a:ℝ) ≤ x) :
    ∃ b : ℕ, ∀ i < L, x ≤ (b+d*i:ℕ) ∧ ((b+d*i:ℕ):ℝ) < x+d*L ∧ (b+d*i)%d=a := by
  let z : ℝ := (x-a)/d
  let t : ℕ := ⌈z⌉₊
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have h1 : x-a ≤ (t:ℝ)*d := (div_le_iff₀ dp).mp (Nat.le_ceil z)
  have h2 : (t:ℝ)*d < x-a+d := calc
    _ < (z+1)*d := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0 ≤ z from div_nonneg (sub_nonneg.mpr start) dp.le)) dp
    _ = x-a+d := by dsimp [z]; field_simp
  refine ⟨t*d+a,fun i hi => ?_⟩
  have hi' : (i:ℝ)+1 ≤ L := by exact_mod_cast (show i+1≤L by omega)
  have step := mul_le_mul_of_nonneg_left hi' dp.le
  have plus : (0:ℝ) ≤ (d:ℝ)*i := by positivity
  constructor
  · push_cast; linarith
  constructor
  · push_cast; nlinarith only [h2,step]
  · simp [Nat.add_mod, Nat.mod_eq_of_lt ha]

theorem window (n d a L : ℕ) (hd : 0 < d) (ha : a < d) (hn : 0 < n)
    (wide : (31*d*L)^3 ≤ 8^3*n)
    (narrow : 432^3 ≤ n → 16∣n → (8*d*L)^3 ≤ n) :
    ∃ b : ℕ, ∀ i < L, n ≤ (b+d*i)^3 ∧ (b+d*i)^3 < 2*n ∧ (b+d*i)%d=a ∧
      (432^3 ≤ n → 16∣n → 5*n ≤ 4*(b+d*i)^3 ∧ 4*(b+d*i)^3 < 7*n) := by
  by_cases zero : L=0
  · exact ⟨0,fun i hi => False.elim (by omega)⟩
  let R : ℝ := (n:ℝ) ^ ((3:ℝ)⁻¹)
  have r0 : 0 < R := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have rc : R^3=(n:ℝ) := Real.rpow_inv_natCast_pow (by positivity) (by decide : (3:ℕ)≠0)
  have wd : 31*(d:ℝ)*L ≤ 8*R := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (by positivity)
    rw [mul_pow (8:ℝ) R,rc]
    exact_mod_cast wide
  have l1 : d ≤ d*L := Nat.le_mul_of_pos_right _ (by omega)
  have ll : (d:ℝ) ≤ d*(L:ℝ) := by exact_mod_cast l1
  have aa : (a:ℝ) ≤ d := by exact_mod_cast ha.le
  have ar : (a:ℝ) ≤ R := by nlinarith only [wd,ll,aa,r0.le]
  by_cases cond : 432^3 ≤ n ∧ 16∣n
  · have nd : 8*(d:ℝ)*L ≤ R := by
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) r0.le
      rw [rc]
      exact_mod_cast narrow cond.1 cond.2
    obtain ⟨b,hb⟩ := grid d a L hd ha (27/25*R) (by linarith)
    refine ⟨b,fun i hi => ?_⟩
    obtain ⟨lo,up,mod⟩ := hb i hi
    let y : ℝ := ((b+d*i:ℕ):ℝ)
    change 27/25*R ≤ y at lo
    change y < 27/25*R+(d:ℝ)*L at up
    have yn : 0 ≤ y := by dsimp [y]; positivity
    have c1 := pow_le_pow_left₀ (by positivity : 0 ≤ (27/25:ℝ)*R) lo 3
    have c2 := pow_lt_pow_left₀ (show y < 241/200*R by linarith) yn (by decide : (3:ℕ)≠0)
    have nn : (0:ℝ) < n := by exact_mod_cast hn
    have hlow : 5*(n:ℝ) ≤ 4*y^3 := by nlinarith only [c1,rc,nn]
    have hhigh : 4*y^3 < 7*(n:ℝ) := by nlinarith only [c2,rc,nn]
    change 5*(n:ℝ) ≤ 4*((b+d*i:ℕ):ℝ)^3 at hlow
    change 4*((b+d*i:ℕ):ℝ)^3 < 7*(n:ℝ) at hhigh
    have low : 5*n ≤ 4*(b+d*i)^3 := by exact_mod_cast hlow
    have high : 4*(b+d*i)^3 < 7*n := by exact_mod_cast hhigh
    exact ⟨by omega,by omega,mod,fun _ _ => ⟨low,high⟩⟩
  · obtain ⟨b,hb⟩ := grid d a L hd ha R ar
    refine ⟨b,fun i hi => ?_⟩
    obtain ⟨lo,up,mod⟩ := hb i hi
    let y : ℝ := ((b+d*i:ℕ):ℝ)
    change R ≤ y at lo
    change y < R+(d:ℝ)*L at up
    have c1 := pow_le_pow_left₀ r0.le lo 3
    have c2 := pow_lt_pow_left₀ (show y < 39/31*R by linarith) (r0.le.trans lo) (by decide : (3:ℕ)≠0)
    have nn : (0:ℝ) < n := by exact_mod_cast hn
    have hlow : (n:ℝ) ≤ ((b+d*i:ℕ):ℝ)^3 := rc ▸ c1
    have hhigh : ((b+d*i:ℕ):ℝ)^3 < 2*(n:ℝ) := by
      change y^3 < _
      nlinarith only [c2,rc,nn]
    exact ⟨by exact_mod_cast hlow,by exact_mod_cast hhigh,mod,fun h k => (cond ⟨h,k⟩).elim⟩

end CubeAvoid

namespace CubeAvoid

theorem small (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (b d L : ℕ)
    (hd : ∀ p ∈ S, p.Coprime d) (hL : (∑ p ∈ S, ((L-1)/p+1)) < L) :
    ∃ i < L, ∀ p ∈ S, ¬ p ∣ b+d*i := by
  let bad (p : ℕ) := (Finset.range L).filter fun i => p ∣ b + d*i
  have bound (p : ℕ) (hp : p ∈ S) : (bad p).card ≤ (L-1)/p+1 := by
    suffices h : (bad p).card ≤ (Finset.range ((L-1)/p+1)).card by
      rwa [Finset.card_range] at h
    refine Finset.card_le_card_of_injOn (fun i => i / p) ?_ ?_
    · intro i hi
      have hiL := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      refine Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (hs p hp).1.pos).mpr ?_)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((L-1)/p)]
      have := Nat.mod_lt (L-1) (hs p hp).1.pos
      have := Nat.mod_add_div (L-1) p
      omega
    · intro i hi j hj hq
      change i / p = j / p at hq
      have hij : b + d*i ≡ b + d*j [MOD p] :=
        (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hi).2).trans
          (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hj).2).symm
      have hr : i % p = j % p :=
        Nat.ModEq.cancel_left_of_coprime (hd p hp) (Nat.ModEq.add_left_cancel' b hij)
      calc
        i = i % p + p * (i / p) := (Nat.mod_add_div i p).symm
        _ = j % p + p * (j / p) := by rw [hr, hq]
        _ = j := Nat.mod_add_div j p
  by_contra! h
  have cover : Finset.range L ⊆ S.biUnion bad := by
    intro i hi
    obtain ⟨p, hp, hpi⟩ := h i (Finset.mem_range.mp hi)
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hi, hpi⟩⟩
  apply hL.not_ge
  calc
    L = (Finset.range L).card := Finset.card_range L |>.symm
    _ ≤ (S.biUnion bad).card := Finset.card_le_card cover
    _ ≤ ∑ p ∈ S, (bad p).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum bound

end CubeAvoid

namespace CubeAvoid

/-- Removing multiples of p from an arithmetic progression deletes a single
    progression of step d*p, even when the original progression is empty. -/
theorem removeCount {p : ℕ} (hp : p.Prime) (b d L : ℕ)
    (hd : p.Coprime d) (P : ℕ → Prop) [DecidablePred P] :
    ∃ b' M : ℕ, |(M : ℚ) - (L : ℚ) / (p : ℚ)| ≤ 1 ∧
      ((Finset.range L).filter (fun i => P (b+d*i))).card =
      ((Finset.range L).filter (fun i => P (b+d*i) ∧ ¬p ∣ b+d*i)).card +
      ((Finset.range M).filter (fun i => P (b' + (d*p)*i))).card := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd' : (d : ZMod p) ≠ 0 := fun h =>
    (hp.coprime_iff_not_dvd.mp hd) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  let r := (-(b : ZMod p) / d).val
  have hr : r < p := ZMod.val_lt _
  have hit (i : ℕ) : p ∣ b + d*i ↔ i % p = r := by
    have he : i % p = r ↔ (i : ZMod p) = -(b : ZMod p) / d := by
      have h := ZMod.natCast_eq_natCast_iff i r p
      rw [show (r : ZMod p) = -(b : ZMod p) / d from ZMod.natCast_zmod_val _] at h
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using h.symm
    rw [he, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, eq_div_iff hd',
      eq_neg_iff_add_eq_zero, mul_comm (i : ZMod p), add_comm]
  let M := (L + (p - 1 - r)) / p
  have inside (j : ℕ) : j < M ↔ r + p*j < L := by
    dsimp [M]
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hp.pos, Nat.succ_mul, Nat.mul_comm j]
    omega
  refine ⟨b + d*r, M, ?_, ?_⟩
  · have h₁ : M*p ≤ L+p := by
      have e : M*p ≤ L + (p-1-r) := (Nat.le_div_iff_mul_le hp.pos).mp le_rfl
      omega
    have h₂ : L ≤ M*p+p := by
      have e := mt (inside M).mpr (Nat.lt_irrefl M)
      rw [Nat.mul_comm p M] at e
      omega
    have u : (M : ℚ)*p ≤ L+(p : ℚ) := by exact_mod_cast h₁
    have v : (L : ℚ) ≤ (M : ℚ)*p+p := by exact_mod_cast h₂
    have pp : (0 : ℚ) < p := by exact_mod_cast hp.pos
    rw [abs_le]
    constructor <;> field_simp <;> linarith
  · let S := (Finset.range L).filter (fun i => P (b+d*i))
    have matchCount :
        ((Finset.range M).filter (fun i => P (b + d*r + (d*p)*i))).card =
        (S.filter (fun i => p ∣ b+d*i)).card := by
      apply Finset.card_bij (fun j _ => r + p*j)
      · intro j hj
        obtain ⟨hL, hP⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          ((inside j).mp (Finset.mem_range.mp hL)), ?_⟩, (hit _).mpr ?_⟩
        · rwa [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      · intro j _ k _ e
        exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel e)
      · intro i hi
        obtain ⟨hs, hdiv⟩ := Finset.mem_filter.mp hi
        obtain ⟨hiL, hP⟩ := Finset.mem_filter.mp hs
        have he := Nat.mod_add_div i p
        rw [(hit i).mp hdiv] at he
        refine ⟨i / p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          ((inside _).mpr (by rw [he]; exact Finset.mem_range.mp hiL)), ?_⟩, he⟩
        rwa [Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, he]
    rw [matchCount, Nat.add_comm]
    simpa only [S, Finset.filter_filter] using
      (Finset.card_filter_add_card_filter_not (s := S) (fun i => p ∣ b+d*i)).symm

end CubeAvoid

namespace CubeAvoid

private def density (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1 - 1 / (p : ℚ))

private def count (S : Finset ℕ) (b d L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun i => ∀ p ∈ S, ¬p ∣ b + d*i)).card

private lemma errorStep {u v r δ E : ℚ} (hu : |u| ≤ E) (hv : |v| ≤ E)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hδ : |δ| ≤ 1) :
    |u - v - r*δ| ≤ 2*E + 1 := by
  calc
    |u-v-r*δ| ≤ |u-v| + |r*δ| := abs_sub _ _
    _ ≤ (|u| + |v|) + r*|δ| := by
      rw [abs_mul, abs_of_nonneg hr]
      exact add_le_add (abs_sub u v) (le_refl (r*|δ|))
    _ ≤ (E+E) + 1 := add_le_add (add_le_add hu hv) (by
      simpa using mul_le_mul hr' hδ (abs_nonneg _) (by norm_num : (0:ℚ) ≤ 1))
    _ = 2*E+1 := by ring

/-- The error doubles, with at most one more term from rounding the deleted progression. -/
private theorem estimate (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) :
    (4/5 : ℚ)^S.card ≤ density S ∧ density S ≤ 1 ∧
    ∀ b d L : ℕ, (∀ p ∈ S, p.Coprime d) →
      |(count S b d L : ℚ) - density S * L| ≤ 2^S.card - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [density, count]
  | @insert p S hpS ih =>
    have hp := hs p (Finset.mem_insert_self p S)
    have hs' := fun q (hq : q ∈ S) => hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨rhoLo,rhoHi,tail⟩ := ih hs'
    have rhoPos : 0 ≤ density S := (by positivity : (0 : ℚ) ≤ (4/5)^S.card).trans rhoLo
    have p5 : (5 : ℚ) ≤ p := by exact_mod_cast hp.2
    have ppos : (0 : ℚ) < p := by linarith
    have factorLo : (4/5 : ℚ) ≤ 1 - 1 / (p : ℚ) := by
      have h := (div_le_iff₀ ppos).mpr (show (1 : ℚ) ≤ (1/5)*p by linarith)
      linarith
    have factorHi : 1 - 1 / (p : ℚ) ≤ 1 := by
      exact sub_le_self _ (by positivity)
    have dens : density (insert p S) = (1 - 1/(p:ℚ))*density S := Finset.prod_insert hpS
    rw [dens, Finset.card_insert_of_notMem hpS, pow_succ, pow_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_comm ((4/5 : ℚ)^_)]
      exact mul_le_mul factorLo rhoLo (by positivity) (by linarith)
    · simpa using mul_le_mul factorHi rhoHi rhoPos (by norm_num : (0:ℚ) ≤ 1)
    · intro b d L hd
      have hd' := fun q (hq : q ∈ S) => hd q (Finset.mem_insert_of_mem hq)
      have hdp (q : ℕ) (hq : q ∈ S) : q.Coprime (d*p) :=
        (hd' q hq).mul_right ((Nat.coprime_primes (hs' q hq).1 hp.1).mpr
          (fun h => hpS (h ▸ hq)))
      obtain ⟨b', M, hδ, hcount⟩ := removeCount hp.1 b d L (hd p (Finset.mem_insert_self _ _))
        (fun t => ∀ q ∈ S, ¬q ∣ t)
      have hc : count S b d L = count (insert p S) b d L + count S b' (d*p) M := by
        simpa only [count, Finset.forall_mem_insert, and_comm] using hcount
      have hcQ : (count S b d L : ℚ) =
          (count (insert p S) b d L : ℚ) + (count S b' (d*p) M : ℚ) := by exact_mod_cast hc
      have split : (count (insert p S) b d L : ℚ) - (1 - 1/(p:ℚ))*density S*L =
          ((count S b d L : ℚ) - density S*L) -
          ((count S b' (d*p) M : ℚ) - density S*M) -
          density S*((M : ℚ)-(L : ℚ)/p) := by
        rw [hcQ]
        ring
      rw [split]
      exact (errorStep (tail b d L hd') (tail b' (d*p) M hdp) rhoPos rhoHi hδ).trans
        (by linarith)

theorem large (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p)
    (b d L : ℕ) (hd : ∀ p ∈ S, p.Coprime d)
    (hL : 5^S.card < 2^S.card * L) :
    ∃ i < L, ∀ p ∈ S, ¬p ∣ b+d*i := by
  obtain ⟨rhoLo, _, tail⟩ := estimate S hs
  have hQ : (5 : ℚ)^S.card < 2^S.card * (L : ℚ) := by exact_mod_cast hL
  have hgood : (2 : ℚ)^S.card < (4/5 : ℚ)^S.card * L := by
    calc
      (2 : ℚ)^S.card = (2/5 : ℚ)^S.card * 5^S.card := by rw [← mul_pow]; norm_num
      _ < (2/5 : ℚ)^S.card * (2^S.card * (L : ℚ)) := mul_lt_mul_of_pos_left hQ (by positivity)
      _ = (4/5 : ℚ)^S.card * L := by rw [← mul_assoc, ← mul_pow]; norm_num
  have hlo := (abs_le.mp (tail b d L hd)).1
  have hh := hgood.trans_le (mul_le_mul_of_nonneg_right rhoLo (by positivity : (0:ℚ) ≤ L))
  have posQ : (0:ℚ) < count S b d L := by linarith
  have pos : 0 < count S b d L := by exact_mod_cast posQ
  obtain ⟨i, hi⟩ := Finset.card_pos.mp pos
  exact ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩

end CubeAvoid

open CubeAvoid Finset

theorem OMA.solution : OMA.R_oeis_a273488_R1_H2_R1.H3 := by
  intro n hn hsize d a hd dv ha
  have d6 : d ≤ 6 := by rcases hd with rfl|rfl|rfl|rfl <;> decide
  let S := n.primeFactors.filter fun p => 5 ≤ p ∧ (168^3 ≤ n ∨ p < 256)
  have hs (p : ℕ) (h : p ∈ S) : p.Prime ∧ 5 ≤ p ∧ p ∣ n := by
    obtain ⟨u,hg,_⟩ := mem_filter.mp h
    exact ⟨(Nat.mem_primeFactors.mp u).1,hg,(Nat.mem_primeFactors.mp u).2.1⟩
  have sm (low : n < 168^3) (p : ℕ) (h : p ∈ S) : p < 256 :=
    (mem_filter.mp h).2.2.resolve_left (by omega)
  have hb : n < 168^3 → ∃ k : ℕ, k ∣ n ∧ 10000 ≤ k ∧
      ∀ p : ℕ, p.Prime → p ∣ k → 256 ≤ p := by
    intro low
    obtain ⟨k,m,e,_,base,_⟩ := hsize.resolve_left (by omega)
    exact ⟨k, by rw [e]; exact dvd_mul_right k m, big_part base⟩
  obtain ⟨mass,heavy,central⟩ := pack n d S hn hd dv hs sm hb
  have primes (p : ℕ) (h : p ∈ S) : p.Prime ∧ 5 ≤ p :=
    ⟨(hs p h).1,(hs p h).2.1⟩
  have cp (p : ℕ) (h : p ∈ S) : p.Coprime d :=
    Nat.Coprime.of_dvd_right (dvd_mul_left d 8) (clean (hs p h).1 (hs p h).2.1 hd)
  obtain ⟨prodMin, countMax⟩ := compare_all S (order_bound S primes)
  obtain ⟨wide,narrow⟩ := fits d n S.card d6
    ((Nat.mul_le_mul_left _ prodMin).trans mass)
    (fun low => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ prodMin)).trans (heavy low))
    (fun h => (Nat.mul_le_mul_left _ prodMin).trans (central h)) base_large
  obtain ⟨b,box⟩ := window n d a (trials S.card) (Nat.zero_lt_of_lt ha) ha hn wide narrow
  have good : ∃ i < trials S.card, ∀ p ∈ S, ¬p ∣ b+d*i := by
    by_cases k : S.card ≤ 16
    · exact small S primes b d _ cp (countMax k)
    refine large S primes b d _ cp ?_
    rw [trials, if_neg k, mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  obtain ⟨i,hi,free⟩ := good
  obtain ⟨lo,up,res,inside⟩ := box i hi
  refine ⟨b+d*i,lo,up,res,?_,inside⟩
  intro p hp hg hpn hpt
  refine free p ?_ hpt
  refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.ne'⟩,hg,?_⟩
  by_cases big : 168^3 ≤ n
  · exact Or.inl big
  right
  have pos : 0 < b+d*i := by
    by_contra! h
    rw [show b+d*i = 0 by omega] at lo
    norm_num at lo
    omega
  by_contra! high
  have bound := Nat.pow_le_pow_left (high.trans (Nat.le_of_dvd pos hpt)) 3
  omega
