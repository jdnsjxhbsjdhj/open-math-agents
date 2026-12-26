import OMAStatements.S_oeis_a359734
import Mathlib

/-!
# Synchronization in the nearest-prime digit sequence
Source: https://oeis.org/A359734
Credit: @huynd2210

The only two analytic inputs are weak forms of known prime estimates,
stated below as H1 and H2. Their proofs are not included. All other
arguments, including the passage from individual primes to the greedy
digit stream, are proved here.

After the first two terms 1, 10 the distance stream stays strictly
behind the term stream. The next unread digit can always be matched
with a one-digit distance. When the sequence first reaches 10^(120n),
it has therefore exhausted a whole one-digit distance class below that
threshold.

If m were missing, mark values with initial digit 1, then 40n zeros,
then the digits of S_oeis_a359734.dist m. Every small distance class has many such
values by H1. An aligned occurrence of the last word forces a choice
at most m. An unaligned one forces a single distance word to contain
all 40n zeros, since the only word starting with zero is the singleton
zero. Compressing this block and summing over prime gaps with H2 bounds
the exceptional values. Charging each mark to a distinct pair of a
chosen value and an offset gives a contradiction.
-/

namespace OMA.R_oeis_a359734_R1

open OMA.S_oeis_a359734 Finset

theorem single {d : ℕ} (h : d < 10) : dig d = [d] := by
  by_cases hd : d = 0
  · simp [dig,hd]
  · simp [dig,hd,Nat.digits_of_lt 10 d hd h]

theorem dig_pos (x : ℕ) : 0 < (dig x).length := by
  by_cases hx : x = 0
  · simp [hx,dig]
  simp [dig,hx,List.length_pos_iff,Nat.digits_eq_nil_iff_eq_zero]

theorem digit_bound {x d : ℕ} (h : d ∈ dig x) : d < 10 := by
  by_cases hx : x = 0
  · simp [dig,hx] at h; omega
  · simp [dig,hx] at h
    exact Nat.digits_lt_base (by decide : 1 < 10) h

theorem zero_start {x : ℕ} {l : List ℕ} (h : dig x = 0 :: l) : l = [] := by
  by_cases hx : x = 0
  · simpa [dig,hx] using h.symm
  have hn := Nat.getLast_digit_ne_zero 10 hx
  have he : (Nat.digits 10 x).reverse = 0 :: l := by simpa [dig,hx] using h
  have hne : (Nat.digits 10 x).reverse ≠ [] := by rw [he]; simp
  have hh : (Nat.digits 10 x).reverse.head hne ≠ 0 := by
    rw [List.head_reverse]; exact hn
  simp [he] at hh

theorem dist_zero : S_oeis_a359734.dist 0 = 2 := by
  let S := {k : ℕ | (0+k).Prime ∨ (k ≤ 0 ∧ (0-k).Prime)}
  have h : 2 ∈ S := by decide
  have hu := Nat.sInf_le h
  have hl := Nat.sInf_mem (show S.Nonempty from ⟨2,h⟩)
  change sInf S = 2
  have : sInf S ≠ 0 := fun e => (show 0 ∉ S by decide) (e ▸ hl)
  have : sInf S ≠ 1 := fun e => (show 1 ∉ S by decide) (e ▸ hl)
  omega

theorem dist_one_or_ten {x : ℕ} (h : x = 1 ∨ x = 10) : S_oeis_a359734.dist x = 1 := by
  let S := {k : ℕ | (x+k).Prime ∨ (k ≤ x ∧ (x-k).Prime)}
  have hh : 1 ∈ S := by rcases h with rfl|rfl <;> decide
  have hu := Nat.sInf_le hh
  have hl := Nat.sInf_mem (show S.Nonempty from ⟨1,hh⟩)
  have h0 : 0 ∉ S := by rcases h with rfl|rfl <;> decide
  have : sInf S ≠ 0 := fun e => h0 (e ▸ hl)
  change sInf S = 1
  omega

theorem dist_small {x : ℕ} (hx : 2 ≤ x) : S_oeis_a359734.dist x ≤ x-2 := by
  apply Nat.sInf_le
  exact Or.inr ⟨by omega, by rw [show x-(x-2) = 2 by omega]; exact Nat.prime_two⟩

theorem length_dist (x : ℕ) : (dig (S_oeis_a359734.dist x)).length ≤ (dig x).length := by
  by_cases h : x < 2
  · rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
    · rw [dist_zero,single (by decide : 2 < 10),single (by decide : 0 < 10)]
      exact le_rfl
    · rw [dist_one_or_ten (Or.inl rfl)]
  have he := dist_small (show 2 ≤ x by omega)
  by_cases hz : S_oeis_a359734.dist x = 0
  · rw [hz, single (by decide : 0 < 10)]
    exact dig_pos x
  simp only [dig, if_neg hz, if_neg (by omega : x ≠ 0),List.length_reverse]
  exact Nat.le_length_digits_le 10 (S_oeis_a359734.dist x) x (by omega)

/-- A weak, integral form of the prime number theorem in short intervals
in the fixed progression 1 mod 19!. The exponent 78/124 exceeds 7/12.
See Thorner and Zaman, arXiv:2108.10878, Theorem 1.1 and Remark 1.2.
Here h / 10^n is much smaller than the asymptotic main term. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ x h : ℕ, 20 < x →
    x + h ≤ 10^(124*n) → 10^(78*n) ≤ h →
    h ≤ 10^n * ((Ico x (x+h)).filter (fun p =>
      p.Prime ∧ p % (Nat.factorial 19) = 1)).card

/-- An integral mean square prime-gap bound. The exponent 154/124
exceeds 1.23. See Stadlmann, arXiv:2212.10867, Theorem 1. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    (∑ p ∈ (range (10^(124*n))).filter Nat.Prime,
      (sInf {g : ℕ | 0 < g ∧ (p+g).Prime})^2) ≤ 10^(154*n)

private theorem tenpow (i : ℕ) : 0 < (10 : ℕ)^i := by positivity

private theorem scale_factor {n : ℕ} (hn : 4 ≤ n) : 248*n < 10^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private theorem ten_mono {a b : ℕ} (h : a ≤ b) : (10 : ℕ)^a ≤ 10^b :=
  Nat.pow_le_pow_right (by decide) h

private theorem ten_shift {a b : ℕ} (h : a < b) : 10*(10 : ℕ)^a ≤ 10^b := by
  rw [← pow_succ']; exact ten_mono h

theorem width {x w : ℕ} (hw : 0 < w) (hx : x < 10^w) : (dig x).length ≤ w := by
  by_cases he : x=0
  · rw [he,single (by decide : 0 < 10)]
    exact hw
  rw [dig, if_neg he, List.length_reverse]
  exact (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hx

/-- Every prime p in this progression has a gap of at least 19 to
the next prime. For 1 ≤ i ≤ 18 the number p+i is divisible by i+1. -/
theorem progression_gap {p i : ℕ} (hp : 20 < p) (hr : p % Nat.factorial 19 = 1)
    (hi : 0 < i) (hi' : i ≤ 18) : ¬ (p+i).Prime := by
  have hh := Nat.mod_add_div p (Nat.factorial 19)
  rw [hr] at hh
  have hd : i+1 ∣ Nat.factorial 19 := Nat.dvd_factorial (by omega) (by omega)
  have he : i+1 ∣ p+i := by
    rw [show p+i = (i+1) + Nat.factorial 19 * (p/Nat.factorial 19) by omega]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_left hd _)
  intro h
  rcases (Nat.dvd_prime h).mp he with e|e <;> omega

theorem progression_distance {p d : ℕ} (hp : 20 < p) (hpr : p.Prime)
    (hr : p % Nat.factorial 19 = 1) (hd : d < 10) : S_oeis_a359734.dist (p+d) = d := by
  let S := {k : ℕ | (p+d+k).Prime ∨ (k ≤ p+d ∧ (p+d-k).Prime)}
  have hm : d ∈ S := Or.inr ⟨by omega,by simpa using hpr⟩
  have hu := Nat.sInf_le hm
  have hs := Nat.sInf_mem (show S.Nonempty from ⟨d,hm⟩)
  change sInf S = d
  by_contra he
  rcases hs with h|⟨_,h⟩
  · rw [Nat.add_assoc] at h
    exact progression_gap hp hr (by omega : 0 < d+sInf S) (by omega) h
  · rw [show p+d-sInf S = p+(d-sInf S) by omega] at h
    exact progression_gap hp hr (by omega : 0 < d-sInf S) (by omega) h

/-- Shift all the primes in a short interval by the same digit d. -/
theorem shifted_interval (h : H1) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ x w t d : ℕ, 20 < x →
      x + 10^w ≤ 10^(124*n) → 78*n ≤ w → n+t = w → d < 10 →
      ∃ V : Finset ℕ, 10^t ≤ V.card ∧
        ∀ y ∈ V, x ≤ y ∧ y < x + 10^w + 10 ∧ S_oeis_a359734.dist y = d := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,?_⟩
  intro n hn x w t d hx hw hw' ht hd
  let S := (Ico x (x+10^w)).filter (fun p => p.Prime ∧ p % (Nat.factorial 19) = 1)
  have hc : 10^w ≤ 10^n * S.card := hB n hn x (10^w) hx hw (ten_mono hw')
  refine ⟨S.image (fun p => p+d),?_,?_⟩
  · rw [card_image_of_injective _ (fun a b e => Nat.add_right_cancel e)]
    exact Nat.le_of_mul_le_mul_left (by rw [← pow_add,ht]; exact hc) (tenpow n)
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨hm,hpr,hr⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ico.mp hm
    exact ⟨by omega,by omega,progression_distance (by omega) hpr hr hd⟩

/-- A word starting with one is the decimal expansion of an integer. -/
private theorem encode_word {l : List ℕ} (h : ∀ i ∈ l, i < 10) :
    ∃ b : ℕ, 0 < b ∧ b < 10^(1+l.length) ∧ dig b = 1 :: l := by
  let u := (1::l).reverse
  have hd : ∀ i ∈ u, i < 10 := by
    intro i hi
    simp only [u,List.mem_reverse,List.mem_cons] at hi
    rcases hi with rfl|hi
    · decide
    · exact h i hi
  let b := Nat.ofDigits 10 u
  have he : Nat.digits 10 b = u := by
    apply Nat.digits_ofDigits 10 (by decide) u hd
    intro hn
    simp [u]
  have hb : b ≠ 0 := by
    intro h0
    rw [h0,Nat.digits_zero] at he
    simp [u] at he
  refine ⟨b,Nat.pos_of_ne_zero hb,?_,?_⟩
  · have := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hd
    simpa [b,u,Nat.add_comm] using this
  · simp [dig,hb,he,u]

private theorem prefix_interval {b y k : ℕ} (hb : 0 < b)
    (hlo : 10^k*b ≤ y) (hhi : y < 10^k*b + 10^k) : dig b <+: dig y := by
  let r := y - 10^k*b
  have hr : r < 10^k := by unfold r; omega
  have hr' := (Nat.digits_length_le_iff (by decide : 1 < 10) r).mpr hr
  have hh := Nat.digits_append_zeroes_append_digits
    (n:=r) (k:=k - (Nat.digits 10 r).length) (by decide : 1 < 10) hb
  rw [Nat.add_sub_of_le hr',show r+10^k*b=y by unfold r; omega] at hh
  have hy : 0 < y := lt_of_lt_of_le (Nat.mul_pos (tenpow k) hb) hlo
  rw [dig,if_neg hb.ne',dig,if_neg hy.ne',← hh,List.reverse_append]
  exact List.prefix_append _ _

private theorem scale_count {n m t : ℕ} (hn : 4 ≤ n) (hm : m+1 ≤ 10^t) :
    (m+1+10^t)*(124*n) < 10^(n+t) := by
  calc
    _ ≤ (10^t+10^t)*(124*n) := Nat.mul_le_mul_right _ (by omega)
    _ = (248*n)*10^t := by ring
    _ < _ := by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right (scale_factor hn) (tenpow t)

theorem abundance (h : H1) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ d : ℕ, d < 10 →
      ∃ V : Finset ℕ, (10^(120*n)+1)*(124*n) < V.card ∧
        ∀ x ∈ V, x < 10^(124*n) ∧ S_oeis_a359734.dist x = d := by
  obtain ⟨B,hB⟩ := shifted_interval h
  refine ⟨B+4,?_⟩
  intro n hn d hd
  have hw := ten_shift (show 122*n < 124*n by omega)
  have hg := ten_mono (show 2 ≤ 122*n by omega)
  obtain ⟨V,hV,hv⟩ := hB n (by omega) 21 (122*n) (121*n) d (by decide)
    (by omega) (by omega) (by omega) hd
  refine ⟨V,lt_of_lt_of_le ?_ hV,?_⟩
  · have hs := scale_count (m:=0) (t:=120*n) (show 4 ≤ n by omega) (tenpow _)
    rw [show n+120*n=121*n by omega,add_comm (0+1)] at hs
    exact hs
  · intro y hy
    obtain ⟨_,hu,he⟩ := hv y hy
    exact ⟨by omega,he⟩

theorem markers (h : H1) (m : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ d : ℕ, d < 10 →
      ∃ V : Finset ℕ, (m+1+10^(76*n))*(124*n) < V.card ∧
        ∀ x ∈ V, x < 10^(120*n) ∧ S_oeis_a359734.dist x = d ∧
          (1 :: (List.replicate (40*n) 0 ++ dig (S_oeis_a359734.dist m))) <+: dig x := by
  obtain ⟨B,hB⟩ := shifted_interval h
  refine ⟨B+4+m+(dig (S_oeis_a359734.dist m)).length,?_⟩
  intro n hn d hd
  let l := List.replicate (40*n) 0 ++ dig (S_oeis_a359734.dist m)
  have hl : ∀ i ∈ l, i < 10 := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · have := (List.mem_replicate.mp hi).2; omega
    · exact digit_bound hi
  obtain ⟨b,hb,hb',he⟩ := encode_word hl
  let k := 78*n + 1
  let x := 10^k*b
  have hk : k+(1+l.length) ≤ 120*n := by
    simp only [k,l,List.length_append,List.length_replicate]
    omega
  have hw : x + 10^k ≤ 10^(120*n) := by
    calc
      _ = 10^k * (b+1) := by unfold x; ring
      _ ≤ 10^k * 10^(1+l.length) := Nat.mul_le_mul_left _ hb'
      _ ≤ _ := by rw [← pow_add]; exact ten_mono hk
  have hu := ten_shift (show 78*n < k by unfold k; omega)
  have hv := ten_mono (show 2 ≤ 78*n by omega)
  have hx : 20 < x := by
    have := Nat.le_mul_of_pos_right (10^k) hb
    unfold x; omega
  have hx' : x + 10^(78*n) ≤ 10^(124*n) :=
    le_trans (show x + 10^(78*n) ≤ 10^(120*n) by omega) (ten_mono (by omega))
  obtain ⟨V,hV,hv'⟩ := hB n (by omega) x (78*n) (77*n) d hx hx' le_rfl (by omega) hd
  refine ⟨V,lt_of_lt_of_le ?_ hV,?_⟩
  · have hm : m+1 ≤ 10^(76*n) :=
      le_trans (show m+1 ≤ 76*n by omega) (Nat.lt_pow_self (by decide : 1 < 10)).le
    simpa only [show n+76*n=77*n by omega] using scale_count (show 4 ≤ n by omega) hm
  · intro y hy
    obtain ⟨hy₁,hy₂,hy₃⟩ := hv' y hy
    refine ⟨by omega,hy₃,?_⟩
    change 1 :: l <+: dig y
    rw [← he]
    exact prefix_interval hb hy₁ (show y < x+10^k by omega)

/-- Locate a number in its prime gap, retaining both possibilities in
case of a tie for the nearest endpoint. -/
theorem locate_gap {x : ℕ} (hx : 2 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧
      let g := sInf {g : ℕ | 0 < g ∧ (p+g).Prime}
      S_oeis_a359734.dist x ≤ g ∧ (x = p + S_oeis_a359734.dist x ∨ x = p+g - S_oeis_a359734.dist x) := by
  let S := (range (x+1)).filter Nat.Prime
  have hn : S.Nonempty := ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩
  let p := S.max' hn
  obtain ⟨hp,hpr⟩ := mem_filter.mp (show p ∈ S from max'_mem _ _)
  have hpx : p ≤ x := Nat.le_of_lt_succ (mem_range.mp hp)
  have top (q : ℕ) (hq : q.Prime) (hle : q ≤ x) : q ≤ p :=
    le_max' S q (mem_filter.mpr ⟨mem_range.mpr (by omega),hq⟩)
  let G := {g : ℕ | 0 < g ∧ (p+g).Prime}
  let g := sInf G
  have hg : g ∈ G := by
    obtain ⟨q,hq,hq'⟩ := Nat.exists_infinite_primes (p+1)
    exact Nat.sInf_mem ⟨q-p,by omega,by rwa [Nat.add_sub_of_le (by omega : p ≤ q)]⟩
  obtain ⟨hgp,hprime⟩ := hg
  have he : x < p+g := by
    by_contra! h
    have := top (p+g) hprime h
    omega
  let T := {k : ℕ | (x+k).Prime ∨ (k ≤ x ∧ (x-k).Prime)}
  have ha : x-p ∈ T := Or.inr ⟨by omega, by rwa [show x-(x-p)=p by omega]⟩
  have hb : p+g-x ∈ T := Or.inl (by rwa [Nat.add_sub_of_le he.le])
  have hl : S_oeis_a359734.dist x ≤ x-p := Nat.sInf_le ha
  have hu : S_oeis_a359734.dist x ≤ p+g-x := Nat.sInf_le hb
  have ht : S_oeis_a359734.dist x ∈ T := Nat.sInf_mem ⟨_,ha⟩
  refine ⟨p,hpr,hpx,?_⟩
  change S_oeis_a359734.dist x ≤ g ∧ (x = p + S_oeis_a359734.dist x ∨ x = p+g - S_oeis_a359734.dist x)
  refine ⟨by omega,?_⟩
  rcases ht with ht|⟨_,ht⟩
  · by_cases hh : x+S_oeis_a359734.dist x = p
    · left; omega
    have hd : x+S_oeis_a359734.dist x-p ∈ G :=
      ⟨by omega,by rwa [Nat.add_sub_of_le (by omega : p ≤ x+S_oeis_a359734.dist x)]⟩
    have : g ≤ x+S_oeis_a359734.dist x-p := Nat.sInf_le hd
    right; omega
  · have := top _ ht (Nat.sub_le _ _)
    left; omega

/-- Compress an internal block of z zeros. If j digits follow the
block, the distance is b + 10^j * 10^z * a with 0 < a and b < 10^j.
Store (a-1)*10^j + b in an interval of length floor(g / 10^z). -/
theorem compress {y g z w : ℕ} (hy : y ≤ g) (hz : 2 ≤ z)
    (hw : (dig y).length ≤ w)
    (he : ∃ u v : List ℕ, dig y = u ++ List.replicate z 0 ++ v) :
    ∃ j < w, ∃ r < g / 10^z,
      y = r % 10^j + 10^j * 10^z * (r / 10^j + 1) := by
  obtain ⟨u,v,hu⟩ := he
  have hh := congrArg List.length hu
  simp only [List.length_append,List.length_replicate] at hh
  have hpos : y ≠ 0 := by
    intro h
    rw [h,single (by decide : 0 < 10)] at hh
    simp at hh
    omega
  let a := Nat.ofDigits 10 u.reverse
  let b := Nat.ofDigits 10 v.reverse
  let j := v.length
  have hb : b < 10^j := by
    have hd : ∀ i ∈ v.reverse, i < 10 := by
      intro i hi
      apply digit_bound (x:=y)
      rw [hu]
      exact List.mem_append.mpr (Or.inr (List.mem_reverse.mp hi))
    simpa [b,j] using Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hd
  have hv : Nat.digits 10 y = v.reverse ++ (List.replicate z 0 ++ u.reverse) := by
    rw [dig,if_neg hpos] at hu
    simpa using congrArg List.reverse hu
  have heq : y = b + 10^j * 10^z * a := by
    have hs := Nat.ofDigits_digits 10 y
    rw [hv,Nat.ofDigits_append,Nat.ofDigits_append,Nat.ofDigits_replicate_zero,
      List.length_reverse,List.length_replicate,zero_add,← mul_assoc] at hs
    exact hs.symm
  have ha : 0 < a := by
    by_contra! h
    rw [show a=0 by omega,mul_zero,add_zero] at heq
    have hlen := (Nat.digits_length_le_iff (by decide : 1 < 10) y).mpr (heq ▸ hb : y < 10^j)
    rw [dig,if_neg hpos,List.length_reverse] at hh
    unfold j at hlen
    omega
  let r := 10^j * (a-1) + b
  refine ⟨j,by unfold j; omega,r,?_,?_⟩
  · have hr : r < 10^j * a := by
      unfold r
      rw [Nat.mul_sub, mul_one]
      have := Nat.le_mul_of_pos_right (10^j) ha
      omega
    have hs : 10^j * a ≤ g / 10^z := by
      apply (Nat.le_div_iff_mul_le (tenpow z)).mpr
      rw [mul_right_comm]
      omega
    exact hr.trans_le hs
  · unfold r
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hb,Nat.mul_add_div (tenpow j),Nat.div_eq_of_lt hb,
      Nat.add_zero,Nat.sub_add_cancel ha]
    exact heq

private theorem div_square (g Z : ℕ) : (g/Z) * Z^2 ≤ g^2 := by
  by_cases h : g < Z
  · rw [Nat.div_eq_of_lt h,zero_mul]; omega
  · rw [pow_two,pow_two,← mul_assoc]
    exact Nat.mul_le_mul (Nat.div_mul_le_self g Z) (by omega)

/-- Each compressed distance can be measured from either endpoint. -/
theorem gap_cover (p g z w : ℕ) (hz : 2 ≤ z) :
    ∃ E : Finset ℕ, E.card * (10^z)^2 ≤ (2*w) * g^2 ∧
      ∀ x : ℕ, S_oeis_a359734.dist x ≤ g → (x = p+S_oeis_a359734.dist x ∨ x = p+g-S_oeis_a359734.dist x) →
        (dig (S_oeis_a359734.dist x)).length ≤ w →
        (∃ u v : List ℕ, dig (S_oeis_a359734.dist x) = u ++ List.replicate z 0 ++ v) → x ∈ E := by
  let T := range w ×ˢ range (g/10^z)
  let f := fun t : ℕ × ℕ =>
    t.2 % 10^t.1 + 10^t.1 * 10^z * (t.2 / 10^t.1 + 1)
  let A := T.image (fun t => p+f t)
  let B := T.image (fun t => p+g-f t)
  refine ⟨A ∪ B,?_,?_⟩
  · have hc : (A ∪ B).card ≤ T.card + T.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    calc
      _ ≤ (T.card+T.card) * (10^z)^2 := Nat.mul_le_mul_right _ hc
      _ = (2*w) * ((g/10^z) * (10^z)^2) := by
        unfold T
        rw [card_product,card_range,card_range]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (div_square g _)
  · intro x hy hx hw he
    obtain ⟨j,hj,r,hr,heq⟩ := compress hy hz hw he
    have ht : (j,r) ∈ T := mem_product.mpr ⟨mem_range.mpr hj,mem_range.mpr hr⟩
    have hfx : f (j,r) = S_oeis_a359734.dist x := heq.symm
    rcases hx with hx|hx
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨(j,r),ht,by rw [hfx,← hx]⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨(j,r),ht,by rw [hfx,← hx]⟩))

/-- The gap second moment absorbs two factors 10^(40n), leaving
enough room to pay for the possible positions of the zero block. -/
theorem sparse (h : H2) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∃ E : Finset ℕ, E.card ≤ 10^(76*n) ∧
      ∀ x : ℕ, x < 10^(124*n) →
        (∃ u v : List ℕ, dig (S_oeis_a359734.dist x) = u ++ List.replicate (40*n) 0 ++ v) → x ∈ E := by
  classical
  obtain ⟨B,hB⟩ := h
  refine ⟨B+4,?_⟩
  intro n hn
  let S := (range (10^(124*n))).filter Nat.Prime
  let g := fun p : ℕ => sInf {g : ℕ | 0 < g ∧ (p+g).Prime}
  have hw : 2 ≤ 40*n := by omega
  choose F hF hmem using (fun p : ℕ => gap_cover p (g p) (40*n) (124*n) hw)
  refine ⟨S.biUnion F,?_,?_⟩
  · have hmoment : (∑ p ∈ S, (g p)^2) ≤ 10^(154*n) := hB n (by omega)
    have hscale : 2*(124*n) ≤ 10^(2*n) :=
      le_trans (by have := scale_factor (show 4 ≤ n by omega); omega : 2*(124*n) ≤ 10^n)
        (ten_mono (by omega))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < ((10 : ℕ)^(40*n))^2 by positivity)
    calc
      _ ≤ (∑ p ∈ S, (F p).card) * (10^(40*n))^2 :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ p ∈ S, (F p).card * (10^(40*n))^2 := sum_mul _ _ _
      _ ≤ ∑ p ∈ S, 2*(124*n) * (g p)^2 := sum_le_sum (fun p _ => hF p)
      _ = 2*(124*n) * ∑ p ∈ S, (g p)^2 := (mul_sum _ _ _).symm
      _ ≤ 10^(2*n) * 10^(154*n) := Nat.mul_le_mul hscale hmoment
      _ = _ := by
        rw [← pow_mul,← pow_add,← pow_add,show 2*n+154*n = 76*n+40*n*2 by omega]
  · intro x hx he
    have hh := width (show 0 < 124*n by omega) hx
    have hx2 : 2 ≤ x := by
      by_contra! hlt
      obtain ⟨u,v,hu⟩ := he
      have hl := congrArg List.length hu
      simp only [List.length_append,List.length_replicate] at hl
      have hd : S_oeis_a359734.dist x < 10 := by
        rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
        · rw [dist_zero]; decide
        · rw [dist_one_or_ten (Or.inl rfl)]; decide
      rw [single hd] at hl
      simp at hl
      omega
    obtain ⟨p,hp,hpx,hg⟩ := locate_gap hx2
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (hpx.trans_lt hx),hp⟩,
      hmem p x hg.1 hg.2 ((length_dist x).trans hh) he⟩

theorem terms_succ (n : ℕ) : terms (n+1) = terms n ++ [a n] := by
  simp only [a,terms,List.getLastD_concat]

theorem term_digits (n : ℕ) : (concatDigits (terms (n+1))) = (concatDigits (terms n)) ++ dig (a n) := by
  simp [terms_succ,concatDigits]

theorem distance_digits (n : ℕ) : (concatDigits ((terms (n+1)).map S_oeis_a359734.dist)) = (concatDigits ((terms n).map S_oeis_a359734.dist)) ++ dig (S_oeis_a359734.dist (a n)) := by
  simp [terms_succ,concatDigits]

theorem terms_len (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms_succ,ih]

theorem mem_terms {x n : ℕ} : x ∈ terms n ↔ ∃ i < n, a i = x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms_succ,List.mem_append,ih,List.mem_singleton]
    constructor
    · rintro (⟨i,hi,he⟩|he)
      · exact ⟨i,by omega,he⟩
      · exact ⟨n,by omega,he.symm⟩
    · rintro ⟨i,hi,he⟩
      by_cases h : i=n
      · exact Or.inr (h ▸ he.symm)
      · exact Or.inl ⟨i,by omega,he⟩

theorem choice_spec {n x : ℕ} (hx : x ∉ terms n)
    (he : (concatDigits ((terms n).map S_oeis_a359734.dist)) ++ dig (S_oeis_a359734.dist x) <+: (concatDigits (terms n)) ++ dig x) :
    a n ≤ x ∧ a n ∉ terms n ∧ Consistent (concatDigits (terms (n+1))) (concatDigits ((terms (n+1)).map S_oeis_a359734.dist)) := by
  let S := {m : ℕ | m ∉ terms n ∧
    Consistent (concatDigits (terms n ++ [m])) (concatDigits ((terms n ++ [m]).map S_oeis_a359734.dist))}
  have hs : x ∈ S := by
    refine ⟨hx,Or.inr ?_⟩
    simpa [concatDigits] using he
  have ha : a n = sInf S := by simp only [a,terms,List.getLastD_concat]; rfl
  have ht : a n ∈ S := ha.symm ▸ Nat.sInf_mem (show S.Nonempty from ⟨x,hs⟩)
  exact ⟨ha ▸ Nat.sInf_le hs,ht.1,by rw [terms_succ]; exact ht.2⟩

theorem choice_le {n x : ℕ} (hx : x ∉ terms n)
    (he : (concatDigits ((terms n).map S_oeis_a359734.dist)) ++ dig (S_oeis_a359734.dist x) <+: (concatDigits (terms n))) : a n ≤ x :=
  (choice_spec hx (he.trans (List.prefix_append _ (dig x)))).1

theorem tiny {x : ℕ} (hx : x < 10) (h : Consistent (dig x) (dig (S_oeis_a359734.dist x))) :
    x = 1 := by
  have hdist : S_oeis_a359734.dist x < 10 := by
    by_cases h2 : 2 ≤ x
    · have := dist_small h2; omega
    rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
    · rw [dist_zero]; decide
    · rw [dist_one_or_ten (Or.inl rfl)]; decide
  rw [single hx,single hdist] at h
  have he : x = S_oeis_a359734.dist x := by
    rcases h with h|h
    · simpa using h.eq_of_length rfl
    · simpa using (h.eq_of_length rfl).symm
  by_cases h2 : 2 ≤ x
  · have := dist_small h2; omega
  by_cases h0 : x=0
  · rw [h0,dist_zero] at he; omega
  omega

theorem first : a 0 = 1 := by
  have h := choice_spec (n:=0) (x:=1) (by simp [terms]) (by
    rw [dist_one_or_ten (Or.inl rfl)]; exact ⟨[],by simp [terms,concatDigits]⟩)
  have he := h.2.2
  rw [term_digits,distance_digits] at he
  exact tiny (by have := h.1; omega) (by simpa [terms,concatDigits] using he)

theorem second : a 1 = 10 := by
  have he : (concatDigits ((terms (1)).map S_oeis_a359734.dist)) = (concatDigits (terms (1))) := by
    rw [show 1=0+1 by rfl,term_digits,distance_digits,first,dist_one_or_ten (Or.inl rfl)]
    rfl
  have h := choice_spec (n:=1) (x:=10) (by simp [show terms 1 = [1] by
    rw [show 1=0+1 by rfl,terms_succ,first]; rfl]) (by
      rw [he, List.prefix_append_right_inj,dist_one_or_ten (Or.inr rfl)]
      exact ⟨[0],by decide⟩)
  by_contra hh
  have hs := h.2.2
  rw [term_digits,distance_digits,he] at hs
  have ht : Consistent (dig (a 1)) (dig (S_oeis_a359734.dist (a 1))) := by
    simpa only [Consistent,List.prefix_append_right_inj] using hs
  have hu := tiny (show a 1 < 10 by have := h.1; omega) ht
  exact h.2.1 (mem_terms.mpr ⟨0,by decide,first.trans hu.symm⟩)

theorem unused {n X d : ℕ} {V : Finset ℕ} (h : n < V.card)
    (hv : ∀ x ∈ V, x < X ∧ S_oeis_a359734.dist x = d) : ∃ x < X, S_oeis_a359734.dist x = d ∧ x ∉ terms n := by
  have hc : (terms n).toFinset.card < V.card :=
    lt_of_le_of_lt (List.toFinset_card_le _) ((terms_len n).symm ▸ h)
  obtain ⟨x,hx,he⟩ := exists_mem_notMem_of_card_lt_card hc
  exact ⟨x,(hv x hx).1,(hv x hx).2,by simpa using he⟩

theorem supply (h : H1) (n d : ℕ) (hd : d < 10) :
    ∃ x : ℕ, S_oeis_a359734.dist x = d ∧ x ∉ terms n := by
  obtain ⟨B,hB⟩ := abundance h
  let L := B+n+1
  obtain ⟨V,hV,hv⟩ := hB L (by unfold L; omega) d hd
  have hn : n ≤ (10^(120*L)+1)*(124*L) :=
    le_trans (show n ≤ 124*L by unfold L; omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  obtain ⟨x,_,hx⟩ := unused (hn.trans_lt hV) hv
  exact ⟨x,hx⟩

theorem next_digit {n : ℕ} (hp : (concatDigits ((terms n).map S_oeis_a359734.dist)) <+: (concatDigits (terms n)))
    (hl : (concatDigits ((terms n).map S_oeis_a359734.dist)).length < (concatDigits (terms n)).length) :
    ∃ d : ℕ, d < 10 ∧ (concatDigits ((terms n).map S_oeis_a359734.dist)) ++ [d] <+: (concatDigits (terms n)) := by
  obtain ⟨l,he⟩ := hp
  cases l with
  | nil => rw [← he,List.append_nil] at hl; omega
  | cons d l =>
    have hd : d ∈ (concatDigits (terms n)) := by rw [← he]; simp
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hd
    exact ⟨d,digit_bound hx,l,by rw [← he]; simp⟩

theorem advance (h : H1) {n : ℕ} (hp : (concatDigits ((terms n).map S_oeis_a359734.dist)) <+: (concatDigits (terms n)))
    (hl : (concatDigits ((terms n).map S_oeis_a359734.dist)).length < (concatDigits (terms n)).length) :
    a n ∉ terms n ∧ (concatDigits ((terms (n+1)).map S_oeis_a359734.dist)) <+: (concatDigits (terms (n+1))) ∧ (concatDigits ((terms (n+1)).map S_oeis_a359734.dist)).length < (concatDigits (terms (n+1))).length := by
  obtain ⟨d,hd,he⟩ := next_digit hp hl
  obtain ⟨x,hx,hu⟩ := supply h n d hd
  have hw : (concatDigits ((terms n).map S_oeis_a359734.dist)) ++ dig (S_oeis_a359734.dist x) <+: (concatDigits (terms n)) ++ dig x := by
    rw [hx,single hd]; exact he.trans (List.prefix_append _ _)
  obtain ⟨_,ha,hs⟩ := choice_spec hu hw
  have hh : (concatDigits ((terms (n+1)).map S_oeis_a359734.dist)).length < (concatDigits (terms (n+1))).length := by
    rw [term_digits,distance_digits,List.length_append,List.length_append]
    have := length_dist (a n)
    omega
  refine ⟨ha,?_,hh⟩
  rcases hs with hs|hs
  · exact False.elim ((not_le.mpr hh) hs.length_le)
  · exact hs

theorem lead (h : H1) {n : ℕ} (hn : 2 ≤ n) :
    (concatDigits ((terms n).map S_oeis_a359734.dist)) <+: (concatDigits (terms n)) ∧ (concatDigits ((terms n).map S_oeis_a359734.dist)).length < (concatDigits (terms n)).length := by
  induction n, hn using Nat.le_induction with
  | base =>
    have he : terms 2 = [1,10] := by
      rw [show 2=1+1 by rfl,terms_succ,second,show 1=0+1 by rfl,terms_succ,first]
      rfl
    simp only [he,List.map_cons,List.map_nil,dist_one_or_ten (Or.inl rfl : 1=1 ∨ 1=10),
      dist_one_or_ten (Or.inr rfl : 10=1 ∨ 10=10)]
    exact ⟨⟨[0],by decide⟩,by decide⟩
  | succ n _ ih => exact (advance h ih.1 ih.2).2

theorem fresh (h : H1) (n : ℕ) : a n ∉ terms n := by
  by_cases hn : 2 ≤ n
  · exact (advance h (lead h hn).1 (lead h hn).2).1
  rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
  · simp [terms]
  · rw [second,show terms 1 = [1] by rw [show 1=0+1 by rfl,terms_succ,first]; rfl]
    decide

theorem distinct (h : H1) : Function.Injective a := by
  intro i j he
  rcases lt_trichotomy i j with hij|hij|hij
  · exact False.elim (fresh h j (mem_terms.mpr ⟨i,hij,he⟩))
  · exact hij
  · exact False.elim (fresh h i (mem_terms.mpr ⟨j,hij,he.symm⟩))

theorem trails (h : H1) (n : ℕ) : (concatDigits ((terms n).map S_oeis_a359734.dist)) <+: (concatDigits (terms n)) := by
  by_cases hn : 2 ≤ n
  · exact (lead h hn).1
  rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
  · exact ⟨[],rfl⟩
  · rw [show 1=0+1 by rfl,distance_digits,term_digits,first,dist_one_or_ten (Or.inl rfl)]
    exact ⟨[],by rw [List.append_nil]; rfl⟩

theorem term_mono {i j : ℕ} (h : i ≤ j) : (concatDigits (terms i)) <+: (concatDigits (terms j)) := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[],List.append_nil _⟩
  | succ j _ ih =>
    rw [term_digits]
    exact ih.trans (List.prefix_append _ _)

theorem term_strict : StrictMono (fun i => (concatDigits (terms i)).length) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [term_digits,List.length_append]
  exact Nat.lt_add_of_pos_right (dig_pos _)

theorem read_length (n : ℕ) : n ≤ (concatDigits ((terms n).map S_oeis_a359734.dist)).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [distance_digits,List.length_append]
    exact Nat.add_le_add ih (dig_pos _)

/-- By time N+1, an entire one-digit distance class below N has been used. -/
theorem exhausted (h : H1) {N : ℕ} (hN : 10 < N) :
    ∃ d : ℕ, d < 10 ∧ ∀ x < N, S_oeis_a359734.dist x = d → ∃ i < N+1, a i = x := by
  have hex : ∃ n < N+1, N ≤ a n := by
    by_contra! hh
    have hc : (range (N+1)).card ≤ (range N).card :=
      card_le_card_of_injOn a
        (fun i hi => mem_range.mpr (hh i (mem_range.mp hi))) (distinct h).injOn
    simp at hc
  obtain ⟨n,hn,han⟩ := hex
  have hn2 : 2 ≤ n := by
    by_contra! hl
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
    · rw [first] at han; omega
    · rw [second] at han; omega
  obtain ⟨d,hd,he⟩ := next_digit (lead h hn2).1 (lead h hn2).2
  refine ⟨d,hd,?_⟩
  intro x hx hdist
  by_cases hu : x ∈ terms n
  · obtain ⟨i,hi,hi'⟩ := mem_terms.mp hu
    exact ⟨i,by omega,hi'⟩
  have ha := choice_le hu (by rw [hdist,single hd]; exact he)
  omega

theorem bounded_choice (h : H1) {n X : ℕ} (hX : 10 < X)
    (hv : ∀ d : ℕ, d < 10 → ∃ V : Finset ℕ, n < V.card ∧
      ∀ x ∈ V, x < X ∧ S_oeis_a359734.dist x = d) : a n < X := by
  by_cases hn : 2 ≤ n
  · obtain ⟨d,hd,he⟩ := next_digit (lead h hn).1 (lead h hn).2
    obtain ⟨V,hV,hu⟩ := hv d hd
    obtain ⟨x,hx,hx',hux⟩ := unused hV hu
    exact lt_of_le_of_lt (choice_le hux (by rw [hx',single hd]; exact he)) hx
  rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
  · rw [first]; omega
  · rw [second]; omega

theorem written_bound {w n : ℕ} (hw : 0 < w) (hb : ∀ i < n, a i < 10^w) :
    (concatDigits (terms n)).length ≤ n*w := by
  induction n with
  | zero => simp [terms,concatDigits]
  | succ n ih =>
    rw [term_digits,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => hb i (by omega))) (width hw (hb n (by omega)))

private theorem shorter_prefix {u v w : List ℕ} (hu : u <+: w) (hv : v <+: w)
    (hl : u.length ≤ v.length) : u <+: v := by
  rw [List.prefix_iff_eq_take]
  obtain ⟨l,rfl⟩ := hv
  rw [List.prefix_iff_eq_take,List.take_append_of_le_length hl] at hu
  exact hu

/-- A boundary strictly inside the run of zeros can only start a word
of length one. Thus a word reading past the run must either begin at its
end or contain the entire run. -/
theorem synchronize {P Q R : List ℕ} {z x : ℕ}
    (hp : P ++ List.replicate z 0 <+: R)
    (hq : Q ++ dig x <+: R)
    (hlo : Q.length ≤ P.length + z) (hhi : P.length + z < Q.length + (dig x).length) :
    Q = P ++ List.replicate z 0 ∨
    ∃ u v : List ℕ, dig x = u ++ List.replicate z 0 ++ v := by
  have he : P ++ List.replicate z 0 <+: Q ++ dig x :=
    shorter_prefix hp hq (by simp only [List.length_append,List.length_replicate]; omega)
  by_cases ha : Q.length = P.length + z
  · exact Or.inl ((shorter_prefix ((List.prefix_append Q _).trans hq) hp
      (by simp [ha])).eq_of_length (by simp [ha]))
  right
  by_cases hs : Q.length ≤ P.length
  · have hh := he.drop P.length
    rw [List.drop_left,List.drop_append,List.drop_eq_nil_of_le hs,List.nil_append] at hh
    obtain ⟨v,hv⟩ := hh
    refine ⟨(dig x).take (P.length-Q.length),v,?_⟩
    rw [List.append_assoc,hv,List.take_append_drop]
  have hh := he.drop Q.length
  rw [List.drop_left,List.drop_append,List.drop_eq_nil_of_le (by omega : P.length ≤ Q.length),
    List.nil_append,List.drop_replicate] at hh
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero
    (by omega : z - (Q.length-P.length) ≠ 0)
  rw [hb,List.replicate_succ] at hh
  obtain ⟨l,hl⟩ := hh
  rw [List.cons_append] at hl
  have ht := zero_start hl.symm
  rw [ht] at hl
  rw [← hl] at hhi
  simp at hhi
  omega

theorem cursor (s : ℕ) :
    ∃ j : ℕ, (concatDigits ((terms j).map S_oeis_a359734.dist)).length ≤ s ∧ s < (concatDigits ((terms (j+1)).map S_oeis_a359734.dist)).length := by
  classical
  have hex : ∃ n : ℕ, s < (concatDigits ((terms (n+1)).map S_oeis_a359734.dist)).length :=
    ⟨s,lt_of_lt_of_le (by omega) (read_length (s+1))⟩
  refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => simp [terms,concatDigits]
  | succ k =>
    by_contra! hh
    have := Nat.find_min' hex (m:=k) hh
    omega

theorem marker_prefix {i m z : ℕ}
    (hi : (1 :: (List.replicate z 0 ++ dig (S_oeis_a359734.dist m))) <+: dig (a i)) :
    (concatDigits (terms i)) ++ [1] ++ List.replicate z 0 ++ dig (S_oeis_a359734.dist m) <+: (concatDigits (terms (i+1))) := by
  rw [term_digits]
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.prefix_append_right_inj]
  exact hi

theorem marker_before_end {i m z : ℕ}
    (hi : (1 :: (List.replicate z 0 ++ dig (S_oeis_a359734.dist m))) <+: dig (a i)) :
    (concatDigits (terms i)).length + 1 + z < (concatDigits (terms (i+1))).length := by
  have hh := (marker_prefix hi).length_le
  simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil] at hh
  have := dig_pos (S_oeis_a359734.dist m)
  omega

/-- At the first position of the target word the reader is either
aligned (making m available) or reading an exceptional distance. -/
theorem marker_result (h : H1) {m i j z : ℕ} (hm : ∀ n : ℕ, a n ≠ m)
    (hi : (1 :: (List.replicate z 0 ++ dig (S_oeis_a359734.dist m))) <+: dig (a i))
    (hlo : (concatDigits ((terms j).map S_oeis_a359734.dist)).length ≤ (concatDigits (terms i)).length + 1 + z)
    (hhi : (concatDigits (terms i)).length + 1 + z < (concatDigits ((terms (j+1)).map S_oeis_a359734.dist)).length) :
    a j ≤ m ∨ ∃ u v : List ℕ, dig (S_oeis_a359734.dist (a j)) = u ++ List.replicate z 0 ++ v := by
  have hij : i ≤ j := by
    by_contra! hji
    have hu := ((trails h (j+1)).trans (term_mono (show j+1 ≤ i by omega))).length_le
    omega
  have hh := (marker_prefix hi).trans (term_mono (Nat.succ_le_succ hij))
  have hp := (List.prefix_append _ (dig (S_oeis_a359734.dist m))).trans hh
  have hq := trails h (j+1)
  rw [distance_digits] at hq hhi
  rw [List.length_append] at hhi
  rcases synchronize (P:=(concatDigits (terms i)) ++ [1]) hp hq
      (by simpa using hlo) (by simpa using hhi) with he|he
  · have hij' : i < j := by
      by_contra! hji
      have hu := ((trails h j).trans (term_mono hji)).length_le
      rw [he] at hu
      simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate] at hu
      omega
    left
    apply choice_le
    · intro hx
      obtain ⟨k,_,hk⟩ := mem_terms.mp hx
      exact hm k hk
    · rw [he]
      exact (marker_prefix hi).trans (term_mono hij')
  · exact Or.inr he

/-- Charge a marked value to the term currently read and to its
offset inside the distance word. Each pair is used at most once. -/
theorem charge (h : H1) {m z w N : ℕ} (hm : ∀ n : ℕ, a n ≠ m)
    (hw : 0 < w) (hb : ∀ j < (N+1)*w, a j < 10^w)
    {E V : Finset ℕ}
    (he : ∀ x : ℕ, x < 10^w →
      (∃ u v : List ℕ, dig (S_oeis_a359734.dist x) = u ++ List.replicate z 0 ++ v) → x ∈ E)
    (hv : ∀ x ∈ V, ∃ i < N+1, a i = x ∧
      (1 :: (List.replicate z 0 ++ dig (S_oeis_a359734.dist m))) <+: dig (a i)) :
    V.card ≤ (m+1+E.card)*w := by
  classical
  let T := (range (m+1) ∪ E) ×ˢ range w
  have hwritten : (concatDigits (terms (N+1))).length ≤ (N+1)*w :=
    written_bound hw fun i hi => hb i (hi.trans_le (Nat.le_mul_of_pos_right _ hw))
  have hall : ∀ x ∈ V, ∃ y ∈ T, ∃ i j : ℕ, a i = x ∧ a j = y.1 ∧
      y.2 + (concatDigits ((terms j).map S_oeis_a359734.dist)).length = (concatDigits (terms i)).length + 1 + z := by
    intro x hx
    obtain ⟨i,hi,hi',hmark⟩ := hv x hx
    let s := (concatDigits (terms i)).length + 1 + z
    obtain ⟨j,hlo,hhi⟩ := cursor s
    have hu : s < (N+1)*w :=
      (marker_before_end hmark).trans_le
        ((term_mono (Nat.succ_le_of_lt hi)).length_le.trans hwritten)
    have hj := hb j ((read_length j).trans hlo |>.trans_lt hu)
    have hmem : a j ∈ range (m+1) ∪ E := by
      rcases marker_result h hm hmark hlo hhi with ha|ha
      · exact mem_union.mpr (Or.inl (mem_range.mpr (by omega)))
      · exact mem_union.mpr (Or.inr (he (a j) hj ha))
    have ht : s - (concatDigits ((terms j).map S_oeis_a359734.dist)).length < w := by
      rw [distance_digits,List.length_append] at hhi
      have := (length_dist (a j)).trans (width hw hj)
      omega
    exact ⟨(a j,s - (concatDigits ((terms j).map S_oeis_a359734.dist)).length),mem_product.mpr ⟨hmem,mem_range.mpr ht⟩,
      i,j,hi',rfl,Nat.sub_add_cancel hlo⟩
  choose! f hf hspec using hall
  have hinj : Set.InjOn f (V : Set ℕ) := by
    intro x hx y hy heq
    obtain ⟨i,j,hix,hj,hs⟩ := hspec x hx
    obtain ⟨k,l,hky,hl,ht⟩ := hspec y hy
    rw [heq] at hj hs
    have hjl := distinct h (hj.trans hl.symm)
    subst l
    have hik : i = k := term_strict.injective (by omega)
    rw [← hix,← hky,hik]
  have hc : V.card ≤ T.card := card_le_card_of_injOn f (fun x hx => hf x hx) hinj
  refine hc.trans ?_
  unfold T
  rw [card_product,card_range]
  apply Nat.mul_le_mul_right
  exact (card_union_le _ _).trans (by rw [card_range])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359734.main := by
  intro h h₂ m
  by_contra! hm
  obtain ⟨B,hB⟩ := markers h m
  obtain ⟨C,hC⟩ := sparse h₂
  obtain ⟨D,hD⟩ := abundance h
  let L := B+C+D+1
  have hL : 0 < L := by unfold L; omega
  have hN : 10 < 10^(120*L) := by
    simpa using Nat.pow_lt_pow_right (by decide : 1 < 10) (show 1 < 120*L by omega)
  have hX : 10 < 10^(124*L) := by
    simpa using Nat.pow_lt_pow_right (by decide : 1 < 10) (show 1 < 124*L by omega)
  obtain ⟨d,hd,hd'⟩ := exhausted h hN
  obtain ⟨V,hV,hv⟩ := hB L (by unfold L; omega) d hd
  obtain ⟨E,hE,he⟩ := hC L (by unfold L; omega)
  have hb : ∀ j < (10^(120*L)+1)*(124*L), a j < 10^(124*L) := by
    intro j hj
    apply bounded_choice h hX
    intro d' hd''
    obtain ⟨U,hU,hu⟩ := hD L (by unfold L; omega) d' hd''
    exact ⟨U,hj.trans hU,hu⟩
  have hmark : ∀ x ∈ V, ∃ i < 10^(120*L)+1, a i = x ∧
      (1 :: (List.replicate (40*L) 0 ++ dig (S_oeis_a359734.dist m))) <+: dig (a i) := by
    intro x hx
    obtain ⟨hlt,heq,hp⟩ := hv x hx
    obtain ⟨i,hi,hi'⟩ := hd' x hlt heq
    exact ⟨i,hi,hi',by rw [hi']; exact hp⟩
  exact (not_le.mpr hV) ((charge h hm (by omega : 0 < 124*L) hb he hmark).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left hE _)))

end OMA.R_oeis_a359734_R1
