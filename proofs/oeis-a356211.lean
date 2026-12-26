import OMAStatements.S_oeis_a356211

-- Credit: @RoaringRagnar (original classification and product certificates, PR #64177)
-- Credit: @StarrySky123123 (variable starting exponents and a new period-360 cover)
-- Source: https://oeis.org/A356211
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/64177

/-!
Hugo Pfoertner and Markus Sigg's product problem. First bound and search
the products that could realize an exception. For the converse, reduce
n = C * 2^e + 1 by strong induction. An exceptional odd core C uses a
short row of explicit certificates, followed by one period of patterns.

A pattern uses m = C * 2^(e-h) - offset. Check its size at the least
exponent of the residue class. Monotonicity then gives the size bound
for every exponent in that class. This allows the starting exponent
to vary with C and the choice of pattern to depend on the size bound.
-/

namespace OddProductCheck
open OMA.S_oeis_a356211

private def factor (t : ℕ) : ℚ := 2+1/(t:ℚ)
private def value (ds : List ℕ) : ℚ := (ds.map factor).prod

private theorem cross (ds : List ℕ) (h : ∀ t ∈ ds, 1 < t) :
    value ds * (ds.prod:ℚ) = ((ds.map (fun t => 2*t+1)).prod : ℕ) := by
  induction ds with
  | nil => simp [value]
  | cons t ds ih =>
    have ht : 1 < t := h _ (by simp)
    have hi := ih (fun x hx => h x (by simp [hx]))
    change factor t * value ds * ↑(t*ds.prod) = ↑((2*t+1)*(ds.map (fun x => 2*x+1)).prod)
    have hfac : factor t * (t:ℚ) = (2*t+1:ℕ) := by
      unfold factor
      push_cast
      field_simp
    rw [Nat.cast_mul,Nat.cast_mul]
    calc
      _ = (factor t*(t:ℚ))*(value ds*(ds.prod:ℚ)) := by ring
      _ = _ := by rw [hfac,hi]

private theorem numerator_odd (ds : List ℕ) : Odd (ds.map (fun t => 2*t+1)).prod := by
  induction ds with
  | nil => decide
  | cons t ds ih => exact (show Odd (2*t+1) from ⟨t,rfl⟩).mul ih

private theorem factor_odd {ds : List ℕ} (h : Odd ds.prod) : ∀ t ∈ ds, Odd t := by
  induction ds with
  | nil => simp
  | cons x ds ih =>
    have ho := Nat.odd_mul.mp h
    simpa using And.intro ho.1 (ih ho.2)

private theorem bounds (lo : ℕ) (hl : 0 < lo) (ds : List ℕ) (h : ∀ t ∈ ds, lo ≤ t) :
    (2:ℚ)^ds.length ≤ value ds ∧ value ds ≤ (factor lo)^ds.length ∧
      (ds ≠ [] → (2:ℚ)^ds.length < value ds) := by
  induction ds with
  | nil => simp [value]
  | cons t ds ih =>
    obtain ⟨hmin,hmax,_⟩ := ih (fun x hx => h x (by simp [hx]))
    have ht := h t (by simp)
    have htpos : 0 < (t:ℚ) := by exact_mod_cast lt_of_lt_of_le hl ht
    have hf : (2:ℚ) < factor t := by unfold factor; linarith [one_div_pos.mpr htpos]
    have hfm : factor t ≤ factor lo := by
      unfold factor
      exact add_le_add_right (one_div_le_one_div_of_le (by exact_mod_cast hl) (by exact_mod_cast ht)) _
    have hlower := mul_lt_mul_of_pos_right hf (show 0 < (2:ℚ)^ds.length by positivity)
    have hpos := (show 0 < (2:ℚ) by decide).trans hf
    have hstrict := hlower.trans_le (mul_le_mul_of_nonneg_left hmin hpos.le)
    change 2^(ds.length+1) ≤ factor t * value ds ∧
      factor t * value ds ≤ factor lo^(ds.length+1) ∧ _
    rw [pow_succ',pow_succ']
    exact ⟨hstrict.le,mul_le_mul hfm hmax ((pow_nonneg (by decide : (0:ℚ)≤2) ds.length).trans hmin) (hpos.le.trans hfm),fun _ => by simpa [value, pow_succ'] using hstrict⟩

private def possible : ℕ → ℕ → ℚ → Bool
  | 0, _, q => decide (q=1)
  | 1, lo, q =>
    let t := ⌊1/(q-2)⌋₊
    decide (lo ≤ t ∧ Odd t ∧ q = factor t)
  | k+2, lo, q =>
    if q ≤ 2^(k+2) ∨ factor lo^(k+2) < q then false
    else if q ≤ factor 144^(k+2) then true
    else (List.range 144).any fun t =>
      decide (lo ≤ t ∧ Odd t) && possible (k+1) t (q / factor t)

private theorem sound (ds : List ℕ) (hs : ds.Pairwise (· ≤ ·)) (lo : ℕ) (hl : 0 < lo)
    (hmem : ∀ t ∈ ds, lo ≤ t ∧ Odd t) : possible ds.length lo (value ds) = true := by
  induction ds generalizing lo with
  | nil => rfl
  | cons t ds ih =>
    have ht := hmem t (by simp)
    have htpos := lt_of_lt_of_le hl ht.1
    have htail := List.pairwise_cons.mp hs
    have hw : ∀ u ∈ ds, t ≤ u ∧ Odd u := fun u hu => ⟨htail.1 u hu,(hmem u (by simp [hu])).2⟩
    cases ds with
    | nil =>
      change decide _ = true
      simp only [decide_eq_true_eq]
      have hv : value [t] = factor t := by simp [value]
      have hh : 1/(value [t]-2)= (t:ℚ) := by rw [hv]; simp [factor]
      change lo ≤ ⌊1/(value [t]-2)⌋₊ ∧ Odd ⌊1/(value [t]-2)⌋₊ ∧ _
      rw [hh,Nat.floor_natCast]
      exact ⟨ht.1,ht.2,hv⟩
    | cons u ds =>
      have hh := bounds lo hl (t::u::ds) (fun x hx => (hmem x hx).1)
      change possible (ds.length+2) lo _ = true
      rw [possible]
      have hn : ¬(value (t::u::ds) ≤ 2^(ds.length+2) ∨ factor lo^(ds.length+2) < value (t::u::ds)) :=
        not_or.mpr ⟨not_le.mpr (hh.2.2 (by simp)),not_lt.mpr hh.2.1⟩
      rw [if_neg hn]
      split
      · rfl
      next hcut =>
        have hsmall : t < 144 := by
          by_contra! htbig
          have high := bounds 144 (by decide) (t::u::ds) (by
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact htbig; exact htbig.trans (hw _ hx).1)
          exact hcut high.2.1
        apply List.any_eq_true.mpr
        refine ⟨t,List.mem_range.mpr hsmall,?_⟩
        have hv : value (t::u::ds) / factor t = value (u::ds) := by
          change factor t * _ / factor t = _
          exact mul_div_cancel_left₀ _ (by unfold factor; positivity)
        simpa [ht.1,ht.2,hv] using ih htail.2 t htpos hw

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem none_of_list (n : ℕ) (hn : n ∈ exceptions) : ¬ Represented (n:ℚ) := by
  rintro ⟨ds,hmem,hprod⟩
  have agree (ys : List ℕ) : value ys = ((ys : List ℚ).map (fun t => 2+1/t)).prod := by
    induction ys with
    | nil => rfl
    | cons x xs ih => change factor x * value xs = (2+1/(x:ℚ))*_; rw [ih]; rfl
  have hval := (agree ds).trans hprod
  have hx := cross ds hmem
  rw [hval] at hx
  have hnumeq : n*ds.prod=(ds.map (fun t=>2*t+1)).prod := by exact_mod_cast hx
  have ho := Nat.odd_mul.mp (hnumeq ▸ numerator_odd ds : Odd (n*ds.prod))
  let xs := ds.mergeSort (· ≤ ·)
  have hperm : xs.Perm ds := List.mergeSort_perm _ _
  have hxv : value xs = n := ((hperm.map factor).prod_eq).trans hval
  have hm : ∀ t ∈ xs, 3 ≤ t ∧ Odd t := by
    intro t ht
    have h := hperm.mem_iff.mp ht
    have hodd := factor_odd ho.2 t h
    exact ⟨by obtain ⟨a,ha⟩ := hodd; have := hmem t h; omega,hodd⟩
  have hw := sound xs (List.pairwise_mergeSort' (· ≤ ·) _) 3 (by decide) hm
  rw [hxv] at hw
  have hnle : n ≤ 127 := by simp [exceptions] at hn; omega
  have hk : xs.length < 7 := by
    by_contra! hlen
    have hpow := pow_le_pow_right₀ (by decide : (1:ℚ) ≤ 2) hlen
    have hb := (bounds 3 (by decide) xs (fun t ht => (hm t ht).1)).1
    rw [hxv] at hb
    norm_num at hpow
    exact (by omega : ¬128 ≤ n) (by exact_mod_cast (show (128:ℚ) ≤ n from hpow.trans hb))
  have chk : ∀ i : Fin 15, ∀ k : Fin 7, possible k.val 3 (exceptions[i.val]'(by exact i.isLt) : ℚ) = false := by
    decide +kernel
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hn
  have hc := chk ⟨i,hi⟩ ⟨xs.length,hk⟩
  change possible xs.length 3 (exceptions[i] : ℚ) = false at hc
  rw [he] at hc
  simp_all
end OddProductCheck

namespace RationalProducts
open OMA.S_oeis_a356211

theorem append {q r : ℚ} (hq : Represented q) (hr : Represented r) :
    Represented (q*r) := by
  obtain ⟨xs,hxs,rfl⟩ := hq
  obtain ⟨ys,hys,rfl⟩ := hr
  refine ⟨xs ++ ys,?_,by simp⟩
  exact fun t ht => (List.mem_append.mp ht).elim (hxs t) (hys t)

theorem single {t : ℕ} (ht : 1 < t) : Represented (2+1/(t:ℚ)) :=
  ⟨[t],by simpa using ht,by simp⟩

/-- Splitting the excess 1/m gives a factor and a smaller exponent. -/
theorem power_unit (k m : ℕ) (hm : 0 < m) (h : 1 < m ∨ 0 < k) :
    Represented ((2:ℚ)^(k+1)+1/(m:ℚ)) := by
  induction k generalizing m with
  | zero =>
    simpa using single (t:=m) (by omega)
  | succ k ih =>
    let a := 2^(k+1)
    let t := a*m+1
    let M := m*(2*t+1)
    have ha : 1 ≤ a := Nat.one_le_pow _ _ (by decide)
    have ht : 1 < t := by dsimp [t]; have := Nat.mul_pos ha hm; omega
    have hM : 1 < M := by dsimp [M]; nlinarith [Nat.mul_le_mul_left (2*t+1) (show 1 ≤ m by omega)]
    have hi := ih M (by omega) (Or.inl hM)
    convert append (single ht) hi using 1
    have hA : (a:ℚ)=(2:ℚ)^(k+1) := by simp [a]
    rw [pow_succ, ← hA]
    have hm' : (m:ℚ) ≠ 0 := by positivity
    have ht' : (t:ℚ) ≠ 0 := by positivity
    have hM' : (M:ℚ) ≠ 0 := by positivity
    field_simp
    push_cast [M,t] at *
    ring

theorem lifted {m : ℕ} (hr : Represented (m:ℚ)) (hm : 0 < m)
    (k : ℕ) (h : 1 < m ∨ 0 < k) : Represented ((2:ℚ)^(k+1)*m+1) := by
  convert append hr (power_unit k m hm h) using 1
  field_simp

/-- A rational prefix can move the induction to a different, smaller integer m. -/
theorem prefixed {n a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (k : ℕ) (h : 1 < a*m ∨ 0 < k) (he : b*n = a*m*2^(k+1)+1)
    (hp : Represented ((a:ℚ)/b)) (hr : Represented (m:ℚ)) : Represented (n:ℚ) := by
  have hi := append (append hp hr) (power_unit k (a*m) (Nat.mul_pos ha hm) h)
  have he' : (b:ℚ)*n = a*m*(2:ℚ)^(k+1)+1 := by exact_mod_cast he
  convert hi using 1
  push_cast
  field_simp
  linear_combination he'

private theorem peel {A c r m t : ℕ} (hm : 0 < m) (ht : 1 < t)
    (he : c*t = A*m+r)
    (hr : Represented ((A:ℚ)+(r:ℚ)/(m*(2*t+1)))) :
    Represented ((2:ℚ)*A+(c:ℚ)/m) := by
  have hq : (c:ℚ)*t = A*m+r := by exact_mod_cast he
  convert append (single ht) hr using 1
  have h1 : (m:ℚ) ≠ 0 := by positivity
  have h2 : (t:ℚ) ≠ 0 := by positivity
  have h3 : (2*(t:ℚ)+1) ≠ 0 := by positivity
  field_simp
  linear_combination hq

/-- Check divisibility at each factor split, retaining residues modulo the remaining product. -/
private def passes (h c z : ℕ) : List ℕ → Bool
  | [] => decide (0<h ∧ 0<c ∧ c≤285 ∧ c ∣ z)
  | r::rs =>
    let a := 2^(h-1)
    let v := a*z+r
    let w := r*rs.prod
    decide (1<h ∧ 0<c ∧ c≤285 ∧ c ∣ v) &&
      passes (h-1) r ((z*(2*(v/c)+1))%w) rs

private theorem sound_path (rs : List ℕ) (h c z m : ℕ) (hm : 286 ≤ m)
    (hz : m ≡ z [MOD c*rs.prod]) (pass : passes h c z rs = true) :
    Represented ((2:ℚ)^h+(c:ℚ)/m) := by
  induction rs generalizing h c z m with
  | nil =>
    simp only [passes,decide_eq_true_eq] at pass
    obtain ⟨hh,hc,hc',hd⟩ := pass
    simp only [List.prod_nil,mul_one] at hz
    have hd' : c ∣ m := Nat.dvd_of_mod_eq_zero (Eq.trans hz (Nat.mod_eq_zero_of_dvd hd))
    obtain ⟨u,hu⟩ := hd'
    have hupos : 1 < u := by
      by_contra! hu1
      have := Nat.mul_le_mul_left c hu1
      omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    rw [hk,hu]
    convert power_unit k u (by omega) (Or.inl hupos) using 1
    push_cast
    field_simp
  | cons r rs ih =>
    simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨hh,hc,hc',hd⟩,hr⟩ := pass
    let a := 2^(h-1)
    let t := (a*m+r)/c
    let u := (a*z+r)/c
    let w := r*rs.prod
    change m ≡ z [MOD c*w] at hz
    have hv : a*m+r ≡ a*z+r [MOD c*w] := (hz.mul_left a).add_right r
    have hd' : c ∣ a*m+r := Nat.dvd_of_mod_eq_zero
      (Eq.trans (hv.of_dvd (dvd_mul_right c w)) (Nat.mod_eq_zero_of_dvd hd))
    have he : c*t = a*m+r := Nat.mul_div_cancel' hd'
    have ht : 1 < t := by
      by_contra! hsmall
      have h1 := Nat.mul_le_mul_left c hsmall
      have h2 : 1 ≤ a := Nat.one_le_pow _ _ (by decide)
      have h3 := Nat.mul_le_mul_right m h2
      omega
    have htu : t ≡ u [MOD w] := by
      have hdiv := congrArg (fun x : ℕ => x/c) (show (a*m+r)%(c*w)=(a*z+r)%(c*w) from hv)
      simpa [Nat.ModEq,t,u,Nat.mod_mul_right_div_self] using hdiv
    have hnew := (hz.of_dvd (dvd_mul_left w c)).mul ((htu.mul_left 2).add_right 1)
    have hz' : m*(2*t+1) ≡ (z*(2*u+1))%w [MOD w] := by
      simpa [Nat.ModEq] using hnew
    have hM : 286 ≤ m*(2*t+1) := by
      have hl := Nat.mul_le_mul_left m (show 1 ≤ 2*t+1 by omega)
      omega
    have hi := ih (h-1) r _ (m*(2*t+1)) hM hz' hr
    have hA : (a:ℚ)=(2:ℚ)^(h-1) := by simp [a]
    have hcast : ((m*(2*t+1):ℕ):ℚ) = (m:ℚ)*(2*t+1) := by push_cast; rfl
    rw [←hA,hcast] at hi
    have hpeel := peel (by omega : 0 < m) ht he hi
    have hpow : (2:ℚ)^h = 2*(a:ℚ) := by
      conv_lhs => rw [show h=h-1+1 by omega,pow_succ']
      rw [hA]
    rw [hpow]; exact hpeel

private structure Pattern where
  h : ℕ
  offset : ℕ
  remainders : List ℕ

private def Pattern.first (p : Pattern) := 2^p.h*p.offset+1
private def Pattern.modulus (p : Pattern) := p.first*p.remainders.prod
private def Pattern.seed (p : Pattern) (C K e : ℕ) := C*2^(K-p.h)*2^e-p.offset
private def Pattern.valid (p : Pattern) : Bool := decide
  (0<p.h ∧ p.h≤5 ∧ Odd p.offset ∧ 2^360 % p.modulus=1%p.modulus)
private def Pattern.works (p : Pattern) (C K e : ℕ) : Bool :=
  passes p.h p.first (p.seed C K e % p.modulus) p.remainders &&
  decide (286 ≤ p.seed C K e)

set_option maxRecDepth 10000 in
private theorem Pattern.sound (p : Pattern) (C K e : ℕ) (hK : 5 < K)
    (hv : p.valid = true) (hw : p.works C K (e%360) = true)
    (ih : ∀ m < C*2^(K+e)+1, Odd m → m ∉ exceptions → Represented (m:ℚ)) :
    Represented ((C*2^(K+e)+1:ℕ):ℚ) := by
  obtain ⟨hh,hh',ho,hwmod⟩ : 0<p.h ∧ p.h≤5 ∧ Odd p.offset ∧
      2^360 % p.modulus=1%p.modulus := of_decide_eq_true hv
  simp only [Pattern.works,Bool.and_eq_true,decide_eq_true_eq] at hw
  let B := C*2^(K-p.h)
  have base : 286 ≤ B*2^(e%360)-p.offset := hw.2
  have ge := Nat.mul_le_mul_left B
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mod_le e 360))
  have hp : 2^e ≡ 2^(e%360) [MOD p.modulus] := by
    have h : 2^360 ≡ 1 [MOD p.modulus] := hwmod
    have z := (h.pow (e/360)).mul_left (2^(e%360))
    rw [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at z
    exact z
  let m := p.seed C K e
  have hm : 286 ≤ m := by change 286 ≤ B*2^e-p.offset; omega
  have low : p.offset ≤ B*2^(e%360) := by omega
  have hseed : m ≡ p.seed C K (e%360) [MOD p.modulus] :=
    (hp.mul_left B).sub_right (low.trans ge) low
  have hstep := sound_path p.remainders p.h p.first _ m hm
    (show m ≡ p.seed C K (e%360)%p.modulus [MOD p.modulus] by simpa [Nat.ModEq] using hseed) hw.1
  have hb : m+p.offset=B*2^e := Nat.sub_add_cancel (low.trans ge)
  have hpow : 2^p.h * (B*2^e) = C*2^(K+e) := by
    have hj : (2:ℕ)^p.h * 2^(K-p.h) = 2^K := by
      rw [←pow_add,show p.h+(K-p.h)=K by omega]
    calc
      _ = C*(2^p.h*2^(K-p.h))*2^e := by dsimp [B]; ac_rfl
      _ = _ := by rw [hj,pow_add]; ac_rfl
  have he : 2^p.h*m+p.first = C*2^(K+e)+1 := by
    unfold Pattern.first
    rw [←hpow,←hb,Nat.mul_add]
    omega
  have hlt : m < C*2^(K+e)+1 := by
    have hz := Nat.mul_le_mul_right m (Nat.one_le_pow p.h 2 (by decide))
    have hfirst : 0 < p.first := Nat.succ_pos _
    omega
  have hodd : Odd m := by
    have heven : 2 ∣ B*2^e := by
      have heq : K-p.h = (K-1-p.h)+1 := by omega
      dsimp [B]
      rw [heq,pow_succ]
      exact ⟨C*2^(K-1-p.h)*2^e,by ring⟩
    obtain ⟨v,hv⟩ := ho
    rw [Nat.odd_iff]; omega
  have notmem : m ∉ exceptions := by simp [exceptions]; omega
  have hrep := append (ih m hlt hodd notmem) hstep
  rw [←he]
  convert hrep using 1
  push_cast
  have hq : (m:ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  field_simp

/-- The height, odd offset and successive remainders for each large-exponent pattern. -/
private def patterns : List Pattern := [
  ⟨2,1,[]⟩,
  ⟨2,1,[1]⟩,
  ⟨2,1,[3]⟩,
  ⟨3,1,[1]⟩,
  ⟨2,1,[9]⟩,
  ⟨3,1,[3]⟩,
  ⟨3,1,[7]⟩,
  ⟨2,5,[1]⟩,
  ⟨3,1,[13]⟩,
  ⟨4,1,[1]⟩,
  ⟨2,3,[1]⟩,
  ⟨2,11,[7]⟩,
  ⟨4,1,[3,5]⟩,
  ⟨2,1,[19]⟩,
  ⟨2,3,[]⟩,
  ⟨4,1,[15]⟩,
  ⟨3,1,[31]⟩,
  ⟨2,3,[3]⟩,
  ⟨4,1,[5]⟩,
  ⟨2,29,[5]⟩,
  ⟨3,3,[3]⟩,
  ⟨4,1,[3]⟩,
  ⟨5,1,[1]⟩,
  ⟨4,1,[13]⟩,
  ⟨2,5,[]⟩,
  ⟨2,1,[119]⟩,
  ⟨2,3,[7]⟩,
  ⟨2,1,[13]⟩,
  ⟨4,1,[45]⟩,
  ⟨4,1,[13,45]⟩,
  ⟨2,15,[]⟩,
  ⟨3,1,[31,35]⟩,
  ⟨4,1,[45,15]⟩,
  ⟨5,1,[7,3]⟩,
  ⟨4,17,[25,3]⟩,
  ⟨2,9,[9]⟩,
  ⟨4,1,[95,15]⟩,
  ⟨3,13,[19]⟩,
  ⟨3,9,[1]⟩,
  ⟨3,1,[7,11]⟩,
  ⟨2,9,[15]⟩,
  ⟨2,33,[1]⟩,
  ⟨2,9,[3]⟩,
  ⟨3,1,[13,17]⟩,
  ⟨2,3,[11]⟩,
  ⟨3,1,[25]⟩,
  ⟨4,1,[151,285,117]⟩]

private theorem patterns_valid : ∀ p ∈ patterns, p.valid = true := by decide +kernel

private def cores (i : Fin 15) : ℕ := exceptions[i.val]'i.isLt

/-- Certificates for the remaining small exponents. -/
private inductive Short where
  | known
  | split (a b : ℕ)
  | ratio (m : ℕ) (ds : List ℕ)
  | dyadic (a b m k : ℕ) (ds : List ℕ)

private def smaller (m n : ℕ) : Bool := decide (m<n ∧ Odd m ∧ m ∉ exceptions)
private def listed (ds : List ℕ) (q : ℚ) : Bool :=
  decide ((∀ t ∈ ds, 1<t) ∧ (ds.map (fun t => 2+1/(t:ℚ))).prod=q)

private theorem from_list {ds : List ℕ} {q : ℚ} (h : listed ds q = true) : Represented q := by
  obtain ⟨hb,hq⟩ := of_decide_eq_true h
  exact ⟨ds,hb,hq⟩

private def Short.valid (n : ℕ) : Short → Bool
  | .known => decide (n ∈ exceptions)
  | .split a b => decide (n=a*b) && smaller a n && smaller b n
  | .ratio m ds => decide (0 < m) && smaller m n && listed ds ((n:ℚ)/m)
  | .dyadic a b m k ds =>
    decide (0 < a ∧ 0 < b ∧ 0 < m ∧ (1 < a*m ∨ 0 < k) ∧ b*n=a*m*2^(k+1)+1) &&
      smaller m n && listed ds ((a:ℚ)/b)

private theorem Short.sound (cert : Short) (n : ℕ) (hx : n ∉ exceptions)
    (ih : ∀ m < n, Odd m → m ∉ exceptions → Represented (m:ℚ))
    (h : cert.valid n = true) : Represented (n:ℚ) := by
  have useSmall {m} (hsmall : smaller m n = true) : Represented (m:ℚ) := by
    obtain ⟨hl,ho,he⟩ := of_decide_eq_true hsmall
    exact ih m hl ho he
  cases cert with
  | known => exact (hx (of_decide_eq_true h)).elim
  | split a b =>
    simp only [Short.valid,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨he,ha⟩,hb⟩ := h
    have hrep := append (useSmall ha) (useSmall hb)
    simpa [he] using hrep
  | ratio m ds =>
    simp only [Short.valid,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hm,hs⟩,hl⟩ := h
    convert append (useSmall hs) (from_list hl) using 1
    field_simp
  | dyadic a b m k ds =>
    simp only [Short.valid,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha,hb,hm,hk,he⟩,hs⟩,hl⟩ := h
    exact prefixed ha hb hm k hk he (from_list hl) (useSmall hs)

private def shortTable : Fin 15 → List Short := ![
  [.known,
   .known,
   .split 5 5,
   .ratio 5 [3, 11, 115],
   .dyadic 11 5 11 1 [5],
   .dyadic 15 7 45 0 [7],
   .split 5 77,
   .ratio 91 [9, 693, 342589],
   .dyadic 19 9 91 2 [9]],
  [.known,
   .known,
   .known,
   .dyadic 77 15 11 0 [3, 5],
   .split 5 45,
   .dyadic 11 5 51 1 [5],
   .split 23 39],
  [.known,
   .known,
   .split 5 21,
   .split 11 19,
   .ratio 99 [11, 69],
   .dyadic 167 83 207 0 [83]],
  [.known,
   .known,
   .split 11 11,
   .ratio 11 [3, 3, 83, 90013],
   .dyadic 7 3 103 0 [3],
   .ratio 217 [5, 77]],
  [.split 5 11,
   .dyadic 49 9 5 1 [3, 3],
   .dyadic 33 7 23 0 [3, 49],
   .dyadic 15 7 101 0 [7],
   .split 5 173],
  [.known,
   .dyadic 7 3 25 0 [3],
   .ratio 1 [3, 3, 3, 5, 13, 147, 4543],
   .split 5 93,
   .dyadic 7 3 199 0 [3]],
  [.known,
   .split 5 25,
   .ratio 11 [3, 3, 13, 539],
   .ratio 105 [3, 35],
   .ratio 225 [5, 165]],
  [.known,
   .dyadic 121 25 11 1 [5, 5],
   .split 5 85,
   .dyadic 23 11 203 0 [11],
   .dyadic 21 5 101 1 [13, 45]],
  [.split 5 23,
   .ratio 21 [3, 3, 343],
   .dyadic 27 13 55 1 [13],
   .split 11 83,
   .split 5 365],
  [.ratio 25 [3, 25],
   .ratio 25 [3, 35, 355],
   .split 11 43,
   .split 5 189,
   .dyadic 31 15 457 0 [15]],
  [.known,
   .ratio 51 [3, 17],
   .ratio 111 [5, 407],
   .dyadic 11 5 111 1 [5],
   .split 9 217],
  [.known,
   .split 11 23,
   .split 5 101,
   .ratio 125 [57, 2213, 3349375],
   .dyadic 57 13 115 1 [9, 13]],
  [.split 5 43,
   .split 11 39,
   .dyadic 21 5 51 1 [13, 45],
   .dyadic 7 3 367 0 [3],
   .split 5 685],
  [.ratio 25 [3, 9, 175],
   .dyadic 15 7 115 0 [7],
   .split 5 197,
   .split 11 179,
   .dyadic 39 19 959 0 [19]],
  [.split 5 51,
   .dyadic 7 3 109 0 [3],
   .split 9 113,
   .dyadic 11 5 231 1 [5],
   .split 5 813]]

private def start (i : Fin 15) := (shortTable i).length+1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem cover_check (i : Fin 15) : 5 < start i ∧ ∀ j : Fin 360,
    patterns.any (fun p => p.works (cores i) (start i) j.val) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem short_check : ∀ i : Fin 15, ∀ j : Fin (shortTable i).length,
    ((shortTable i).get j).valid (cores i*2^(j.val+1)+1) = true := by decide +kernel

theorem classified {n : ℕ} (ho : Odd n) (hx : n ∉ exceptions) : Represented (n:ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hone : n=1
    · subst n; exact ⟨[],by simp,by simp⟩
    obtain ⟨e,c,hc,he⟩ := Nat.exists_eq_two_pow_mul_odd (n:=n-1) (by obtain ⟨a,ha⟩ := ho; omega)
    cases e with
    | zero => simp only [pow_zero, one_mul] at he; obtain ⟨u,hu⟩ := ho; obtain ⟨v,hv⟩ := hc; omega
    | succ k =>
      have hn : n=c*2^(k+1)+1 := by rw [mul_comm]; obtain ⟨v,hv⟩ := ho; omega
      by_cases hexc : c ∈ exceptions
      · obtain ⟨j,hj,hc'⟩ := List.mem_iff_getElem.mp hexc
        let i : Fin 15 := ⟨j,hj⟩
        have eq : cores i = c := hc'
        subst n
        rw [← eq] at ih hx ⊢
        by_cases sm : k < (shortTable i).length
        · exact ((shortTable i)[k]).sound _ hx ih (short_check i ⟨k,sm⟩)
        · obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le (show start i ≤ k+1 by unfold start; omega)
          rw [he] at ih ⊢
          obtain ⟨hK,all⟩ := cover_check i
          obtain ⟨p,hp,hw⟩ := List.any_eq_true.mp (all ⟨e%360,Nat.mod_lt _ (by decide)⟩)
          exact p.sound _ _ e hK (patterns_valid p hp) hw ih
      · have hcp : 0 < c := by obtain ⟨v,hv⟩ := hc; omega
        have hl : c<n := by
          have h1 := Nat.mul_le_mul_left c (Nat.one_le_pow (k+1) 2 (by decide))
          omega
        have hk : 1<c ∨ 0 < k := by
          by_contra! hh
          have hck : c=1 ∧ k=0 := by omega
          obtain ⟨rfl,rfl⟩ := hck
          exact hx (hn ▸ (by decide : 3 ∈ exceptions))
        have hrep := lifted (ih c hl hc hexc) hcp k hk
        simpa [hn,mul_comm] using hrep

end RationalProducts

theorem OMA.solution : type_of% @OMA.S_oeis_a356211.main := by
  intro n ho
  constructor
  · intro hn
    by_contra hm
    exact hn (RationalProducts.classified ho hm)
  · exact OddProductCheck.none_of_list n
