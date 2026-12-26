import OMAReductions.R_oeis_a073117_R2

-- Problem: oeis-a073117.R2.H2
-- Credit: @huangxp12
-- Source: https://oeis.org/A073117, conjecture of Benoit Cloitre
-- Statement: @Dugongue, statements/oeis-a073117.lean
-- Reduction and prior logarithmic lower bound: @Air-crypto, PR #175412
-- The same shifted quotient dynamics also appear in @theopavlove's note #2557999.
-- This proof concerns H2 only, and makes no claim of eventual stabilization.

/-!
A sparse block of increments in the shifted quotient would give many indices
with a sparse binary code in every prefix. For each index we express the
remainder as the modulus times a binary fraction, plus a bounded correction.
Dirichlet approximation assigns a reduced rational to each fraction.

In the layer of denominators between 2^(32k) and 2^(32(k+1)), equality of
the first 96(k+1) symbols makes both the fractions and the corrections close.
Two integral remainders with that code must occur at indices differing by a
multiple of the first denominator. Counting the possible sparse codes and
summing over the layers rules out a sparse block.
-/

namespace A073117Sparse
open Classical

structure Track (N : ℕ) where
  m : ℤ
  d : ℕ → ℤ
  c : ℕ → Bool
  w : ℕ → Bool
  size : (N : ℤ) ≤ m ∧ m ≤ 2*N
  bounds : ∀ i ≤ 2*N, 1 ≤ d i ∧ d i ≤ m + (i : ℤ)
  step : ∀ i < 2*N,
    d (i+1) = 2*d i - (m + (i : ℤ)) * (c i).toNat - 2*(w i).toNat

variable {N : ℕ}

def width (k : ℕ) : ℕ := 96 * (k+1)
def scale (k : ℕ) : ℕ := 2 ^ (32*k)

def load (T : Track N) (i r : ℕ) : ℕ :=
  ((Finset.range r).filter fun t => T.c (i+t+1) ≠ T.c (i+t) ∨ T.w (i+t) = true).card

def Small (T : Track N) : Prop := 2000 * load T 0 (2*N) < N
def Good (T : Track N) (i : ℕ) : Prop := ∀ r ≤ N, 192 * load T i r ≤ r

noncomputable def healthy (T : Track N) : Finset ℕ :=
  (Finset.range N).filter fun i => Good T i

def code (T : Track N) (k i : ℕ) : Bool × Finset ℕ × Finset ℕ :=
  (T.c i,
   (Finset.range (width k)).filter fun t => T.c (i+t+1) ≠ T.c (i+t),
   (Finset.range (width k)).filter fun t => T.w (i+t) = true)

def Same (T : Track N) (k i j : ℕ) : Prop :=
  ∀ t < width k, T.c (i+t) = T.c (j+t) ∧ T.w (i+t) = T.w (j+t)

end A073117Sparse

namespace A073117Sparse
namespace Orbit
open OMA.S_oeis_a073117

/- Extract a long sparse track from a dip in quadratic density. The shifted
   quotient B/(t+1) can only gain one, and a 1-to-0 transition of the first
   bit has to be paid for by a quotient increase. -/

private lemma mono {a u : ℤ} (ha : 0 ≤ a) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    b a u i ≤ b a u j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    rw [b.eq_3 _ _ _ (by omega)]
    exact ih.trans (le_add_of_nonneg_right (Int.emod_nonneg _ (by omega)))

private lemma pow_bound {s : ℕ} (hs : 4 ≤ s) : s^2 ≤ 2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ (2:ℕ) s]
    nlinarith

/-- Once an exact ray is reached it persists, contradicting the assumed
    lower growth at a sufficiently large power of two. -/
private lemma not_ray {a u p : ℤ} {N₀ k : ℕ} (ha : 0 ≤ a)
    (hlog : ∀ n ≥ N₀, (n : ℤ)^2 ≤ 288*((n.log2 : ℤ)+1)*b a u n)
    (hk : 1 ≤ k) (hk₀ : N₀ ≤ k) (hp : 0 ≤ p) (hpk : p < (k:ℤ)+a) :
    b a u k ≠ ((k:ℤ)+a+1)*p := by
  intro h
  have ray (n : ℕ) (hn : k ≤ n) : b a u n = ((n:ℤ)+a+1)*p := by
    induction n, hn using Nat.le_induction with
    | base => exact h
    | succ i hi ih =>
      rw [b.eq_3 _ _ _ (by omega), ih, add_mul, one_mul,
        Int.mul_add_emod_self_left, Int.emod_eq_of_lt hp (by omega)]
      push_cast
      ring
  let s := k+a.toNat+1152*p.toNat+4
  let n := 2^s
  have hn : s < n := Nat.lt_two_pow_self
  have hs : k+a.toNat+1152*p.toNat+4 = s := rfl
  have hn' : (0:ℤ) < n := by omega
  have hl := hlog n (by omega)
  have hnlog : n.log2 = s := Nat.log2_two_pow
  rw [hnlog,ray n (by omega)] at hl
  have hsq : (s:ℤ)^2 ≤ n := by exact_mod_cast pow_bound (s:=s) (by omega)
  have h1 := mul_le_mul_of_nonneg_right
    (show (s:ℤ)+1 ≤ 2*(s:ℤ) by omega) hp
  have h2 := mul_lt_mul_of_pos_left (show 1152*p < (s:ℤ) by omega)
    (show (0:ℤ) < s by omega)
  have h3 : 576*((s:ℤ)+1)*p < (n:ℤ) := by nlinarith only [hsq,h1,h2]
  have hu := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show (n:ℤ)+a+1 ≤ 2*n by omega) hp)
    (show (0:ℤ) ≤ 288*((s:ℤ)+1) by positivity)
  nlinarith only [hl,hu,mul_lt_mul_of_pos_left h3 hn']

private lemma div_rem {t p d B : ℤ} (hd : 0 ≤ d) (hd' : d < t)
    (he : B = t*p+d) : B / t = p ∧ B % t = d := by
  have hr : B % t = d := by
    rw [he,Int.mul_add_emod_self_left,Int.emod_eq_of_lt hd hd']
  refine ⟨?_,hr⟩
  have mul := Int.emod_add_mul_ediv B t
  rw [hr] at mul
  apply mul_left_cancel₀ (show t ≠ 0 by omega)
  omega

private def bit (t d : ℤ) : Bool := decide (t+2 ≤ 2*d)
private def gain (t d p : ℤ) : Bool := decide (p+d<t ∧ t+2 ≤ 2*d)

private lemma advance {t d p B : ℤ} (ht : 256 ≤ t) (hp : 0 ≤ p)
    (hs : 10*p < t) (hd : 1 ≤ d) (hd' : d ≤ t)
    (he : B = (t+1)*p+d + ((t+1)*p+d)%t) :
    B/(t+2) = p + (gain t d p).toNat ∧
    B%(t+2) = 2*d - t*(bit t d).toNat - 2*(gain t d p).toNat ∧
    (bit t d = true → gain t d p = false → bit (t+1) (B%(t+2)) = true) := by
  have he' : B = (t+1)*p+d + (p+d)%t := by
    conv_lhs =>
      rw [he]
      rhs
      rw [add_mul,one_mul,add_assoc,Int.mul_add_emod_self_left]
  by_cases h : p+d<t
  · rw [Int.emod_eq_of_lt (by omega) h] at he'
    by_cases hbit : t+2 ≤ 2*d
    · have hdv := div_rem (t:=t+2) (d:=2*d-(t+2)) (p:=p+1) (B:=B)
        (by omega) (by omega) (by linarith only [he'])
      rw [hdv.1,hdv.2]
      simp [bit,gain,h,hbit]
      omega
    · have hdv := div_rem (t:=t+2) (d:=2*d) (p:=p) (B:=B)
        (by omega) (by omega) (by linarith only [he'])
      rw [hdv.1,hdv.2]
      simp [bit,gain,h,hbit]
  · have hr : (p+d)%t = p+d-t := by
      have hdiv := div_rem (t:=t) (d:=p+d-t) (p:=1) (B:=p+d)
        (by omega) (by omega) (by ring)
      exact hdiv.2
    rw [hr] at he'
    have hdv := div_rem (t:=t+2) (d:=2*d-t) (p:=p) (B:=B)
      (by omega) (by omega) (by linarith only [he'])
    rw [hdv.1,hdv.2]
    have hbit : t+2 ≤ 2*d := by omega
    have hbit' : (t+1)+2 ≤ 2*(2*d-t) := by omega
    simp [bit,gain,h,hbit,hbit']

private lemma cost {N : ℕ} (T : Track N) (p : ℕ → ℤ)
    (hp : 0 ≤ p 0)
    (hs : ∀ i < 2*N, p (i+1) = p i + (T.w i).toNat ∧
      (T.c i = true → T.w i = false → T.c (i+1) = true)) :
    ∀ l ≤ 2*N, (load T 0 l : ℤ) ≤ 2*p l + (T.c l).toNat := by
  intro l hl
  induction l with
  | zero =>
    have : load T 0 0 = 0 := by simp [load]
    omega
  | succ i ih =>
    specialize ih (by omega)
    obtain ⟨inc,next⟩ := hs i hl
    have incL : load T 0 (i+1) = load T 0 i +
        (if T.c (i+1) ≠ T.c i ∨ T.w i = true then 1 else 0) := by
      simp only [load,Nat.zero_add,Finset.range_add_one,Finset.filter_insert]
      split
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    rw [incL,inc]
    cases hc : T.c i <;> cases hw : T.w i <;> cases hn : T.c (i+1) <;>
      simp [hc,hw,hn] at next ih ⊢ <;> omega


private lemma tiny {x y t n N : ℤ} (hN : 10000 ≤ N)
    (hn : 0 ≤ n) (hn' : n ≤ 5*N) (ht : N ≤ t)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 100000000*y < n^2) :
    0 ≤ x/(t+1) ∧ 100000 * (x/(t+1)) < N := by
  have hp := Int.ediv_nonneg hx (show 0 ≤ t+1 by omega)
  refine ⟨hp,?_⟩
  have hsq : n^2 ≤ (5*N)^2 := by gcongr
  have hmul : N * (x/(t+1)) ≤ x := calc
    N * (x/(t+1)) ≤ (t+1) * (x/(t+1)) := by gcongr; omega
    _ ≤ x := by
      have he := Int.emod_add_mul_ediv x (t+1)
      have hr := Int.emod_nonneg x (show t+1 ≠ 0 by omega)
      omega
  by_contra! hv
  have hlo := mul_le_mul_of_nonneg_left hv (show 0 ≤ N by omega)
  nlinarith only [hlo,hmul,hxy,hy,hsq,sq_nonneg N]


private lemma extract {a u : ℤ} {N₀ n N : ℕ} (ha : 0 ≤ a)
    (hlog : ∀ j ≥ N₀, (j : ℤ)^2 ≤ 288*((j.log2 : ℤ)+1)*b a u j)
    (hN : 10000 ≤ N) (haN : a ≤ (N:ℤ)) (hN₀ : N₀ ≤ N)
    (hn : 4*N ≤ n) (hn' : n ≤ 5*N)
    (hsmall : 100000000 * b a u n < (n:ℤ)^2) :
    ∃ T : Track N, Small T := by
  let m := (N:ℤ)+a
  let B (i : ℕ) := b a u (N+i)
  let t (i : ℕ) := m+(i:ℤ)
  let p (i : ℕ) := B i / (t i+1)
  let d (i : ℕ) := B i % (t i+1)
  have hmin (i : ℕ) : (N:ℤ) ≤ t i := by unfold t m; omega
  have tid (i : ℕ) : ((N+i : ℕ) : ℤ)+a = t i := by unfold t m; omega
  have tnext (i : ℕ) : t (i+1) = t i+1 := by unfold t; omega
  have hdiv (i : ℕ) : B i = (t i+1)*p i+d i := by
    unfold p d
    rw [add_comm,Int.emod_add_mul_ediv]
  have bp (i : ℕ) (hi : i ≤ 2*N) : 0 ≤ p i ∧ 100000 * p i < (N:ℤ) := by
    have hpos : 0 ≤ b a u (N+i) := by
      by_contra! neg
      have bad := mul_neg_of_pos_of_neg
        (show 0 < 288*((((N+i).log2):ℤ)+1) by positivity) neg
      have lb := hlog (N+i) (by omega)
      exact (not_lt_of_ge (sq_nonneg _)) (lb.trans_lt bad)
    exact tiny (by omega) (by positivity) (by omega) (hmin i) hpos
      (mono ha (by omega) (by omega)) hsmall
  have bd (i : ℕ) (hi : i ≤ 2*N) : 1 ≤ d i ∧ d i ≤ t i := by
    have hh := hmin i
    have lo : 0 ≤ d i := Int.emod_nonneg _ (by omega)
    have up : d i < t i + 1 := Int.emod_lt_of_pos _ (by omega)
    have hp := bp i hi
    have hnz : d i ≠ 0 := by
      intro e
      apply not_ray (p:=p i) (k:=N+i) ha hlog (by omega) (by omega) hp.1
        (by rw [tid]; omega)
      rw [tid]
      change B i = _
      rw [hdiv i,e,add_zero]
    omega
  let c (i : ℕ) := bit (t i) (d i)
  let w (i : ℕ) := gain (t i) (d i) (p i)
  have trans (i : ℕ) (hi : i < 2*N) :
      p (i+1) = p i + (w i).toNat ∧
      d (i+1) = 2*d i - (m+(i:ℤ))*(c i).toNat - 2*(w i).toNat ∧
      (c i = true → w i = false → c (i+1) = true) := by
    have he : B (i+1) = (t i+1)*p i+d i + ((t i+1)*p i+d i)%(t i) := by
      have step : B (i+1) = B i + B i % t i := by
        unfold B
        rw [← Nat.add_assoc, b.eq_3 _ _ _ (by omega),tid]
      rw [step,hdiv i]
    have hti := hmin i
    have hpi := bp i hi.le
    have hdi := bd i hi.le
    have r := advance (by omega) hpi.1 (by omega) hdi.1 hdi.2 he
    have tp : p (i+1) = B (i+1) / (t i+2) := by
      unfold p
      rw [tnext,add_assoc]
      rfl
    have td : d (i+1) = B (i+1) % (t i+2) := by
      unfold d
      rw [tnext,add_assoc]
      rfl
    change _ ∧ _ ∧ (_ → _ → bit (t (i+1)) (d (i+1)) = true)
    rw [tp,td,tnext]
    exact r
  let T : Track N :=
    { m := m
      d := d
      c := c
      w := w
      size := by unfold m; omega
      bounds := bd
      step := fun i hi => (trans i hi).2.1 }
  refine ⟨T,?_⟩
  have pay := cost T p (bp 0 (by omega)).1
    (fun i hi => ⟨(trans i hi).1,(trans i hi).2.2⟩) (2*N) le_rfl
  have hp := (bp (2*N) le_rfl).2
  have hc : (T.c (2*N)).toNat ≤ 1 := by cases T.c (2*N) <;> decide
  unfold Small
  omega


end Orbit

theorem makeTrack (h : ¬ OMA.R_oeis_a073117_R2.H2) :
    ∃ N : ℕ, 256 ≤ N ∧ ∃ T : Track N, Small T := by
  unfold OMA.R_oeis_a073117_R2.H2 at h
  push Not at h
  obtain ⟨a,u,ha,⟨N₀,hlog⟩,hdip⟩ := h
  obtain ⟨n,hn,hs⟩ := hdip 100000000 (4*(10000+N₀+a.toNat)) (by decide)
  refine ⟨n/4, by omega, ?_⟩
  exact Orbit.extract ha hlog (by omega) (by omega) (by omega)
    (by omega) (by omega) hs

end A073117Sparse

namespace A073117Sparse
open Finset Classical
variable {N : ℕ}

private lemma loadSplit (T : Track N) (i r : ℕ) :
    load T 0 (i+r) = load T 0 i + load T i r := by
  have eq (j m : ℕ) : load T j m =
      ∑ t ∈ range m, if T.c (j+t+1) ≠ T.c (j+t) ∨ T.w (j+t) = true then 1 else 0 := by
    simp only [load, sum_boole, Nat.cast_id]
  rw [eq, eq, eq, sum_range_add]
  simp only [zero_add]

/-- Starting at any bad index we may skip a whole interval, charging its
length to its load. A good index pays for itself. -/
theorem many (T : Track N) (hs : Small T) :
    N ≤ 2 * (healthy T).card := by
  let G (i : ℕ) := (healthy T).filter fun j => j < i
  let S := (range (2*N+1)).filter fun i => i ≤ (G i).card + 192 * load T 0 i
  have hS : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.zero_le _⟩⟩
  let i := S.max' hS
  obtain ⟨hi, hcharge⟩ := mem_filter.mp (show i ∈ S from max'_mem S hS)
  have hi' := mem_range.mp hi
  have gsub (r : ℕ) : G i ⊆ G (i+r) := by
    intro j hj
    obtain ⟨hj, lt⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj, by omega⟩
  have hreach : N ≤ i := by
    by_contra! hiN
    have step (r : ℕ) (hp : 0 < r) (hr : r ≤ N)
        (he : (G i).card + r ≤ (G (i+r)).card + 192 * load T i r) : False := by
      have mem : i+r ∈ S := by
        apply mem_filter.mpr
        refine ⟨mem_range.mpr (by omega), ?_⟩
        rw [loadSplit]
        omega
      have bounds : i+r ≤ i := le_max' S _ mem
      omega
    by_cases hg : Good T i
    · have hgood : i ∈ healthy T := mem_filter.mpr ⟨mem_range.mpr hiN, hg⟩
      have hnot : i ∉ G i := by simp [G]
      have hsub : insert i (G i) ⊆ G (i+1) :=
        insert_subset (mem_filter.mpr ⟨hgood, Nat.lt_succ_self _⟩) (gsub 1)
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hnot] at hc
      exact step 1 Nat.zero_lt_one (by omega) (by omega)
    · unfold Good at hg
      push Not at hg
      obtain ⟨r, hr, hbad⟩ := hg
      have hp : 0 < r := by
        by_contra! hn
        have : r = 0 := by omega
        simp [this, load] at hbad
      have hc := card_le_card (gsub r)
      exact step r hp hr (by omega)
  have hc : (G i).card ≤ (healthy T).card := card_le_card (filter_subset _ _)
  have hl := loadSplit T i (2*N-i)
  rw [show i + (2*N-i) = 2*N by omega] at hl
  unfold Small at hs
  omega

private def sparseMasks (k : ℕ) : Finset (Finset ℕ) :=
  (range (192*k)).powerset.filter fun s => s.card ≤ k

/-- Assign weight 128 to each unused coordinate. For masks of size at
most k the weight is at least 128^(191k), while the unrestricted sum is
129^(192k) by expanding a product. -/
private lemma sparseMasks_card (k : ℕ) : (sparseMasks k).card ≤ 2^(11*k) := by
  have total :
      ∑ s ∈ (range (192*k)).powerset, (128 : ℕ)^(192*k-s.card) = 129^(192*k) := by
    have f := prod_add (fun _ : ℕ => (1 : ℕ)) (fun _ => 128) (range (192*k))
    simp only [prod_const, one_pow, one_mul, card_range, show (1 : ℕ) + 128 = 129 by rfl] at f
    rw [f]
    apply sum_congr rfl
    intro s hs
    rw [card_sdiff_of_subset (mem_powerset.mp hs), card_range]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (128 : ℕ)^(191*k) by positivity)
  calc
    (sparseMasks k).card * 128^(191*k) =
        ∑ _s ∈ sparseMasks k, (128 : ℕ)^(191*k) :=
      (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ s ∈ sparseMasks k, (128 : ℕ)^(192*k-s.card) := by
      apply sum_le_sum
      intro s hs
      have hc := (mem_filter.mp hs).2
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ s ∈ (range (192*k)).powerset, (128 : ℕ)^(192*k-s.card) :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = 129^(192*k) := total
    _ ≤ (2^11 * 128^191)^k := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) k
    _ = 2^(11*k) * 128^(191*k) := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem few (T : Track N) (k : ℕ) (hk : 1 ≤ k) (hw : width k ≤ N) :
    ((healthy T).image (code T k)).card ≤ 2 * 2^(22*k) := by
  have hm : width k ≤ 192*k := by unfold width; omega
  have sub : (healthy T).image (code T k) ⊆
      (univ : Finset Bool) ×ˢ (sparseMasks k ×ˢ sparseMasks k) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    have hg : Good T i := (mem_filter.mp hi).2
    have hl : load T i (width k) ≤ k := by
      have h := hg (width k) hw
      omega
    have hmask (p : ℕ → Prop) [DecidablePred p]
        (him : ∀ t, p t → T.c (i+t+1) ≠ T.c (i+t) ∨ T.w (i+t) = true) :
        ((range (width k)).filter p) ∈ sparseMasks k := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr ((filter_subset _ _).trans (range_mono hm)), ?_⟩
      refine le_trans (card_le_card ?_) hl
      intro t ht
      exact mem_filter.mpr ⟨(mem_filter.mp ht).1, him t (mem_filter.mp ht).2⟩
    apply mem_product.mpr
    refine ⟨mem_univ _, mem_product.mpr ⟨?_, ?_⟩⟩
    · exact hmask _ (fun _ h => Or.inl h)
    · exact hmask _ (fun _ h => Or.inr h)
  have b := card_le_card sub
  rw [card_product, card_product, card_univ, Fintype.card_bool] at b
  refine b.trans (Nat.mul_le_mul_left _ ?_)
  have h := sparseMasks_card k
  exact (Nat.mul_le_mul h h).trans_eq (by rw [← pow_add, show 11*k+11*k=22*k by omega])

theorem sameOfCode (T : Track N) (k i j : ℕ) (he : code T k i = code T k j) :
    Same T k i j := by
  simp only [code, Prod.mk.injEq] at he
  obtain ⟨h0, hc, hw⟩ := he
  have sameBit {a b z : Bool} (h : a ≠ z ↔ b ≠ z) : a = b := by
    cases a <;> cases b <;> cases z <;> simp at h ⊢
  have bits (t : ℕ) (ht : t < width k) : T.c (i+t) = T.c (j+t) := by
    induction t with
    | zero => exact h0
    | succ t ih =>
      have ht' : t < width k := by omega
      have h := Finset.ext_iff.mp hc t
      simp only [mem_filter, mem_range, ht', true_and, ih ht'] at h
      exact sameBit h
  intro t ht
  refine ⟨bits t ht, Bool.eq_iff_iff.mpr ?_⟩
  simpa only [mem_filter, mem_range, ht, true_and] using Finset.ext_iff.mp hw t

end A073117Sparse

namespace A073117Sparse
variable {N : ℕ}

namespace Layers

private lemma scale_big {k : ℕ} (hk : 1 ≤ k) : 64 * width k ≤ scale k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    unfold width scale at *
    rw [Nat.mul_succ 32 k, pow_add, show (2:ℕ)^32 = 4294967296 by decide]
    omega

private lemma scale_fit {k : ℕ} (hk : 1 ≤ k) :
    130 * (2^(22*k) * 4^k) ≤ scale k := by
  have hp : 130 ≤ (256:ℕ)^k := le_trans (by decide : 130 ≤ (256:ℕ)^1)
    (Nat.pow_le_pow_right (by decide) hk)
  calc
    130 * (2^(22*k) * 4^k) ≤ 256^k * (2^(22*k) * 4^k) :=
      Nat.mul_le_mul_right _ hp
    _ = scale k := by
      unfold scale
      rw [show (256:ℕ) = 2^8 by decide, show (4:ℕ) = 2^2 by decide,
        ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega

private lemma near {i j d : ℕ} (hd : 0 < d) (he : i / d = j / d) : j < i + d := by
  have h := Nat.lt_div_mul_add (a := j) hd
  rw [← he] at h
  exact h.trans_le (Nat.add_le_add_right (Nat.div_mul_le_self i d) d)

private lemma product_bound {k count : ℕ} (hk : 1 ≤ k) (hN : scale k ≤ 64*N)
    (hc : count ≤ 2 * 2^(22*k) * (N / scale k + 1)) : count * 4^k ≤ N := by
  have hblocks : (N / scale k + 1) * scale k ≤ 65*N := by
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self N (scale k)
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < scale k by unfold scale; positivity)
  calc
    count * 4^k * scale k ≤ 2 * 2^(22*k) * (N / scale k + 1) * 4^k * scale k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ = 2 * (2^(22*k) * 4^k) * ((N / scale k + 1) * scale k) := by ring
    _ ≤ 2 * (2^(22*k) * 4^k) * (65*N) := Nat.mul_le_mul_left _ hblocks
    _ = N * (130 * (2^(22*k) * 4^k)) := by ring
    _ ≤ N * scale k := Nat.mul_le_mul_left _ (scale_fit hk)

private noncomputable def tail (T : Track N) (q : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (healthy T).filter fun i => scale k ≤ q i

private noncomputable def band (T : Track N) (q : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (tail T q k).filter fun i => q i < scale (k+1)

private lemma parts (T : Track N) (q : ℕ → ℕ) (k : ℕ) :
    (tail T q k).card ≤ (band T q k).card + (tail T q (k+1)).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  by_cases h : q i < scale (k+1)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,le_of_not_gt h⟩)

private lemma band_mem {T : Track N} {q : ℕ → ℕ} {k i : ℕ}
    (hi : i ∈ band T q k) : i ∈ healthy T ∧ scale k ≤ q i ∧ q i < scale (k+1) := by
  obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
  obtain ⟨hi,hl⟩ := Finset.mem_filter.mp hi
  exact ⟨hi,hl,h⟩

private lemma bound_band (T : Track N) (q : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hs : scale k ≤ 64 * N)
    (hfew : ((healthy T).image (code T k)).card ≤ 2 * 2^(22*k))
    (hsep : ∀ i ∈ band T q k, ∀ j ∈ band T q k, i < j → j < i + scale k →
      code T k i ≠ code T k j) :
    (band T q k).card * 4^k ≤ N := by
  classical
  have hpos : 0 < scale k := by unfold scale; positivity
  apply product_bound hk hs
  let codes := (healthy T).image (code T k)
  let blocks := Finset.range (N / scale k + 1)
  calc
    (band T q k).card ≤ (codes ×ˢ blocks).card := by
      apply Finset.card_le_card_of_injOn (fun i => (code T k i, i / scale k))
      · intro i hi
        have hh := (band_mem hi).1
        have hiN := Finset.mem_range.mp (Finset.mem_filter.mp hh).1
        apply Finset.mem_product.mpr
        exact ⟨Finset.mem_image_of_mem _ hh,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hiN.le))⟩
      · intro i hi j hj hh
        obtain ⟨he,hb⟩ := Prod.mk.inj hh
        rcases lt_trichotomy i j with h|h|h
        · exact (hsep i hi j hj h (near hpos hb) he).elim
        · exact h
        · exact (hsep j hj i hi h (near hpos hb.symm) he.symm).elim
    _ ≤ 2 * 2^(22*k) * (N / scale k + 1) := by
      unfold blocks
      rw [Finset.card_product, Finset.card_range]
      exact Nat.mul_le_mul_right _ hfew

private lemma width_le {k : ℕ} (hk : 1 ≤ k) (hs : scale k ≤ 64*N) : width k ≤ N :=
  Nat.le_of_mul_le_mul_left ((scale_big hk).trans hs) (by decide)

/-- As long as a layer avoids collisions its size is at most N / 4^k.
    Summing by reverse induction also covers the final partially filled layer. -/
private lemma count_tail (T : Track N) (q : ℕ → ℕ)
    (hq : ∀ i ∈ healthy T, scale 1 ≤ q i ∧ q i ≤ 64*N)
    (hband : ∀ k, 1 ≤ k → scale k ≤ 64*N → (band T q k).card * 4^k ≤ N)
    (m : ℕ) : ∀ k, 1 ≤ k → N < k+m → 3*((tail T q k).card * 4^k) ≤ 4*N := by
  have empty {k : ℕ} (h : ¬scale k ≤ 64*N) : tail T q k = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi,hl⟩ := Finset.mem_filter.mp hi
    exact h (hl.trans (hq i hi).2)
  induction m with
  | zero =>
    intro k hk hm
    have h : ¬scale k ≤ 64*N := by
      intro hs
      have h := width_le hk hs
      unfold width at h
      omega
    simp [empty h]
  | succ m ih =>
    intro k hk hm
    by_cases h : scale k ≤ 64*N
    · have ht := ih (k+1) (by omega) (by omega)
      rw [pow_succ, ← Nat.mul_assoc (tail T q (k+1)).card] at ht
      have hb := hband k hk h
      have hp := Nat.mul_le_mul_right (4^k) (parts T q k)
      rw [Nat.add_mul] at hp
      omega
    · simp [empty h]

end Layers
open Layers in

theorem collision (T : Track N) (hs : Small T)
    (hmany : N ≤ 2 * (healthy T).card)
    (hfew : ∀ k : ℕ, 1 ≤ k → width k ≤ N →
      ((healthy T).image (code T k)).card ≤ 2 * 2^(22*k))
    (q : ℕ → ℕ)
    (hq : ∀ i ∈ healthy T, scale 1 ≤ q i ∧ q i ≤ 64*N) :
    ∃ k i j : ℕ, 1 ≤ k ∧ width k ≤ N ∧ i ∈ healthy T ∧ j ∈ healthy T ∧
      i < j ∧ j < i + scale k ∧ code T k i = code T k j ∧
      scale k ≤ q i ∧ q i < scale (k+1) ∧ scale k ≤ q j ∧ q j < scale (k+1) := by
  by_contra hn
  have hb (k : ℕ) (hk : 1 ≤ k) (h : scale k ≤ 64*N) : (band T q k).card * 4^k ≤ N := by
    have hw := width_le hk h
    apply bound_band T q hk h (hfew k hk hw)
    intro i hi j hj hij hgap he
    obtain ⟨hhi,hli,hui⟩ := band_mem hi
    obtain ⟨hhj,hlj,huj⟩ := band_mem hj
    exact hn ⟨k,i,j,hk,hw,hhi,hhj,hij,hgap,he,hli,hui,hlj,huj⟩
  have h := count_tail T q hq hb N 1 (by decide) (by omega)
  have he : tail T q 1 = healthy T := Finset.filter_true_of_mem (fun i hi => (hq i hi).1)
  rw [he, pow_one] at h
  unfold Small at hs
  omega

end A073117Sparse

namespace A073117Sparse

noncomputable section
variable {N : ℕ}

/-- A finite binary projection. The terminal fraction is the signed-free remainder
divided by the current modulus. -/
def proj (T : Track N) : ℕ → ℕ → ℝ
  | i, 0 => (T.d i : ℝ) / (T.m + (i : ℝ))
  | i, r+1 => ((T.c i).toNat + proj T (i+1) r) / 2

def err (T : Track N) (i r : ℕ) : ℝ :=
  T.d i - (T.m + (i : ℝ)) * proj T i r

theorem divBounds (T : Track N) {i : ℕ} (hi : i ≤ 2*N) :
    1 ≤ (T.d i : ℝ) ∧ (T.d i : ℝ) ≤ T.m + (i : ℝ) := by
  obtain ⟨hl, hr⟩ := T.bounds i hi
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩

theorem bitBounds (b : Bool) : 0 ≤ (b.toNat : ℝ) ∧ (b.toNat : ℝ) ≤ 1 := by
  cases b <;> norm_num

theorem errStep (T : Track N) (i r : ℕ) (hi : i < 2*N) :
    2 * err T i (r+1) =
      proj T (i+1) r + 2 * (T.w i).toNat + err T (i+1) r := by
  have step := congrArg (fun z : ℤ => (z : ℝ)) (T.step i hi)
  push_cast at step
  unfold err
  rw [proj]
  push_cast
  linarith only [step]

theorem projBounds (T : Track N) (i r : ℕ) (hi : i+r ≤ 2*N) :
    0 ≤ proj T i r ∧ proj T i r ≤ 1 ∧ 0 ≤ err T i r ∧ err T i r ≤ 3 := by
  induction r generalizing i with
  | zero =>
    obtain ⟨hl, hr⟩ := divBounds T (i:=i) hi
    have hp : 0 < (T.m : ℝ) + i := by linarith
    have he : err T i 0 = 0 := by
      unfold err
      rw [proj, mul_div_cancel₀ _ hp.ne', sub_self]
    rw [he, proj]
    exact ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).mpr hr, le_rfl, by norm_num⟩
  | succ r ih =>
    obtain ⟨hx, hx', he, he'⟩ := ih (i+1) (by omega)
    have hh := errStep T i r (by omega)
    obtain ⟨hc, hc'⟩ := bitBounds (T.c i)
    obtain ⟨hw, hw'⟩ := bitBounds (T.w i)
    rw [proj]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem abs_two_mul (x : ℝ) : |2*x| = 2*|x| := by
  rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem prox (T : Track N) (i j r l : ℕ) (hi : i+r ≤ 2*N)
    (hj : j+r ≤ 2*N) (hl : l ≤ r)
    (he : ∀ t < l, T.c (i+t) = T.c (j+t) ∧ T.w (i+t) = T.w (j+t)) :
    2^l * |proj T i r - proj T j r| ≤ 1 ∧
    2^l * |err T i r - err T j r| ≤ (l : ℝ) + 3 := by
  induction l generalizing i j r with
  | zero =>
    obtain ⟨ix, ix', ie, ie'⟩ := projBounds T i r hi
    obtain ⟨jx, jx', je, je'⟩ := projBounds T j r hj
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, abs_le]
    constructor <;> constructor <;> linarith
  | succ l ih =>
    cases r with
    | zero => omega
    | succ r =>
      have hn : ∀ t < l, T.c (i+1+t) = T.c (j+1+t) ∧ T.w (i+1+t) = T.w (j+1+t) := by
        intro t ht
        rw [show i+1+t=i+(t+1) by omega,show j+1+t=j+(t+1) by omega]
        exact he (t+1) (by omega)
      obtain ⟨hcx, hcw⟩ := he 0 (by omega)
      rw [Nat.add_zero, Nat.add_zero] at hcx hcw
      obtain ⟨hx, he'⟩ := ih (i+1) (j+1) r (by omega) (by omega) (by omega) hn
      have hdx : 2 * (proj T i (r+1) - proj T j (r+1)) =
          proj T (i+1) r - proj T (j+1) r := by
        rw [proj, proj, hcx]
        ring
      have hde : 2 * (err T i (r+1) - err T j (r+1)) =
          (proj T (i+1) r - proj T (j+1) r) + (err T (i+1) r - err T (j+1) r) := by
        rw [mul_sub, errStep T i r (by omega), errStep T j r (by omega), hcw]
        ring
      rw [pow_succ, mul_assoc, mul_assoc]
      constructor
      · rw [← abs_two_mul, hdx]
        exact hx
      · rw [← abs_two_mul, hde]
        refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ (2:ℝ)^l)).trans ?_
        rw [mul_add]
        push_cast
        linarith

end

end A073117Sparse

namespace A073117Sparse

noncomputable section
variable {N : ℕ}

/-- Use the constant trajectory with digit e and no quotient changes as comparison. -/
theorem proxFlat (T : Track N) (i r l : ℕ) (e : Bool) (hi : i+r ≤ 2*N) (hl : l ≤ r)
    (he : ∀ t < l, T.c (i+t) = e ∧ T.w (i+t) = false) :
    2^l * |proj T i r - e.toNat| ≤ 1 ∧
    2^l * |err T i r - e.toNat| ≤ (l : ℝ) + 3 := by
  induction l generalizing i r with
  | zero =>
    obtain ⟨ix, ix', ie, ie'⟩ := projBounds T i r hi
    obtain ⟨ee, ee'⟩ := bitBounds e
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, abs_le]
    constructor <;> constructor <;> linarith
  | succ l ih =>
    cases r with
    | zero => omega
    | succ r =>
      have hn : ∀ t < l, T.c (i+1+t) = e ∧ T.w (i+1+t) = false := by
        intro t ht
        rw [show i+1+t=i+(t+1) by omega]
        exact he (t+1) (by omega)
      obtain ⟨hcx, hcw⟩ := he 0 (by omega)
      rw [Nat.add_zero] at hcx hcw
      obtain ⟨hx, he'⟩ := ih (i+1) r (by omega) (by omega) hn
      have hdx : 2 * (proj T i (r+1) - e.toNat) =
          proj T (i+1) r - e.toNat := by
        rw [proj, hcx]; ring
      have hde : 2 * (err T i (r+1) - e.toNat) =
          (proj T (i+1) r - e.toNat) + (err T (i+1) r - e.toNat) := by
        rw [mul_sub, errStep T i r (by omega), hcw]; norm_num; ring
      have aux (x : ℝ) : |2*x| = 2*|x| := by
        rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      rw [pow_succ, mul_assoc, mul_assoc]
      constructor
      · rw [← aux, hdx]
        exact hx
      · rw [← aux, hde]
        refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ (2:ℝ)^l)).trans ?_
        rw [mul_add]
        push_cast
        linarith

theorem startFlat (T : Track N) (hN : 256 ≤ N) (i : ℕ) (hi : Good T i) :
    ∀ t < 64, T.c (i+t) = T.c i ∧ T.w (i+t) = false := by
  have hz : load T i 64 = 0 := by have := hi 64 (by omega); omega
  have hzero (t : ℕ) (ht : t < 64) :
      T.c (i+t+1) = T.c (i+t) ∧ T.w (i+t) = false := by
    by_contra h
    have : 0 < load T i 64 := by
      apply Finset.card_pos.mpr
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ?_⟩⟩
      by_cases hc : T.c (i+t+1) = T.c (i+t)
      · right; cases hw : T.w (i+t)
        · exact (h ⟨hc,hw⟩).elim
        · rfl
      · exact Or.inl hc
    omega
  intro t ht
  refine ⟨?_,(hzero t ht).2⟩
  induction t with
  | zero => rfl
  | succ t ih => exact (hzero t (by omega)).1.trans (ih (by omega))

theorem sizeAt (T : Track N) (i : ℕ) (hi : i < N) :
    0 ≤ (T.m : ℝ) + i ∧ (T.m : ℝ) + i ≤ 3*N := by
  have hh : 0 ≤ T.m + (i:ℤ) ∧ T.m + (i:ℤ) ≤ 3*N := by have := T.size; omega
  exact ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩

theorem flatGap (T : Track N) (hN : 256 ≤ N) (i : ℕ) (hi : i < N) (hg : Good T i) :
    8 * (N : ℝ) * |proj T i N - (T.c i).toNat| ≥ 1 ∧
    2^64 * |proj T i N - (T.c i).toNat| ≤ 1 := by
  obtain ⟨hx, he⟩ := proxFlat T i N 64 (T.c i) (by omega) (by omega) (startFlat T hN i hg)
  refine ⟨?_,hx⟩
  have hE : |err T i N - (T.c i).toNat| ≤ 1/2 := by norm_num at he; linarith
  have hz : 1 ≤ |(T.d i:ℝ) - (T.m + (i:ℝ) + 1)*(T.c i).toNat| := by
    obtain ⟨hl,hu⟩ := divBounds T (i:=i) (by omega)
    cases hc : T.c i
    · norm_num; exact hl.trans (le_abs_self _)
    · norm_num; exact le_trans (by linarith : (1:ℝ) ≤ -((T.d i:ℝ) - (T.m + (i:ℝ) + 1))) (neg_le_abs _)
  obtain ⟨hp,hu⟩ := sizeAt T i hi
  have hh : (1:ℝ) ≤ 3*N * |proj T i N - (T.c i).toNat| + |err T i N - (T.c i).toNat| := by
    apply hz.trans
    rw [show (T.d i:ℝ) - (T.m + (i:ℝ) + 1)*(T.c i).toNat =
       (T.m + (i:ℝ))*(proj T i N - (T.c i).toNat) + (err T i N - (T.c i).toNat) by unfold err; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hp]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hu (abs_nonneg _)) _
  linarith only [hh,hE]

end
end A073117Sparse

namespace A073117Sparse

noncomputable section
variable {N : ℕ}

def Fits (N : ℕ) (x : ℝ) (q : ℚ) : Prop :=
  q.den ≤ 64*N ∧ 64*(N:ℝ)*|(q.den:ℝ)*x - q.num| ≤ 1

theorem existsFits (N : ℕ) (hN : 256 ≤ N) (x : ℝ) :
    ∃ q : ℚ, Fits N x q := by
  obtain ⟨q,hq,hq'⟩ := Real.exists_rat_abs_sub_le_and_den_le x
    (show 0 < 64*N by omega)
  refine ⟨q,hq',?_⟩
  have hp : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have hh := (le_div_iff₀ (by positivity)).mp hq
  push_cast at hh
  rw [show (q.den:ℝ)*x - q.num = (x-q)*q.den by
    rw [Rat.cast_def, sub_mul, div_mul_cancel₀ _ hp.ne', mul_comm]]
  rw [abs_mul, abs_of_pos hp]
  linarith only [hh, mul_nonneg (abs_nonneg (x-q)) hp.le]

private theorem tinyInt (z : ℤ) (h : |(z:ℝ)| < 1) : z = 0 :=
  Int.abs_lt_one_iff.mp (by exact_mod_cast h)

theorem approxLarge (T : Track N) (hN : 256 ≤ N) (i : ℕ) (hi : i < N) (hg : Good T i)
    (q : ℚ) (ha : Fits N (proj T i N) q) : scale 1 ≤ q.den := by
  obtain ⟨hl,hu⟩ := flatGap T hN i hi hg
  have hx := ha.2
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hq : (1:ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  by_contra! h
  have hd : (q.den:ℝ) < 2^32 := by unfold scale at h; norm_num at h ⊢; exact_mod_cast h
  have heq : q.num = (q.den:ℤ) * (T.c i).toNat := by
    apply sub_eq_zero.mp
    apply tinyInt
    push_cast
    rw [show (q.num:ℝ) - q.den * (T.c i).toNat =
      q.den * (proj T i N - (T.c i).toNat) - (q.den * proj T i N - q.num) by ring]
    apply (abs_sub _ _).trans_lt
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ q.den)]
    have h₁ := mul_le_mul_of_nonneg_right hd.le (abs_nonneg (proj T i N - (T.c i).toNat))
    have h₂ := mul_le_mul_of_nonneg_right hn (abs_nonneg (q.den * proj T i N - q.num))
    linarith only [h₁,h₂,hu,hx]
  rw [heq] at hx
  push_cast at hx
  rw [← mul_sub,abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ q.den)] at hx
  have hh := mul_le_mul_of_nonneg_right hq (show 0 ≤ 8 * (N:ℝ) * |proj T i N - (T.c i).toNat| by positivity)
  linarith only [hh,hl,hx]

private theorem closeScale (A B X R : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (had : A ≤ R) (hbd : B ≤ R) (hr : 64 ≤ R)
    (h : R^3 * |X| ≤ 1) : |64*A*B*X| ≤ 1 := by
  have hmul : 64*A*B ≤ R^3 := by
    rw [pow_succ, sq]
    gcongr
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 64*A*B)]
  exact (mul_le_mul_of_nonneg_right hmul (abs_nonneg _)).trans h

private theorem crossFits {R : ℕ} {x y : ℝ} {p q : ℚ}
    (hp : Fits N x p) (hq : Fits N y q) (hpR : p.den < R) (hqR : q.den < R)
    (hr : 64 ≤ R) (hd : (R:ℝ)^3 * |x-y| ≤ 1) :
    32 * (N:ℝ) * |p.den*y - p.num| ≤ 1 := by
  have hp' : (p.den:ℝ) ≤ R := by exact_mod_cast hpR.le
  have hq' : (q.den:ℝ) ≤ R := by exact_mod_cast hqR.le
  have hr' : (64:ℝ) ≤ R := by exact_mod_cast hr
  by_cases hRN : R ≤ N
  · have hpN : (p.den:ℝ) ≤ N := by exact_mod_cast hpR.le.trans hRN
    have hqN : (q.den:ℝ) ≤ N := by exact_mod_cast hqR.le.trans hRN
    have h1 : |64 * q.den * ((p.den:ℝ)*x - p.num)| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 64*q.den)]
      exact le_trans (by gcongr) hp.2
    have h2 : |64 * p.den * ((q.den:ℝ)*y - q.num)| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 64*p.den)]
      exact le_trans (by gcongr) hq.2
    have h3 := closeScale p.den q.den (x-y) R (by positivity) (by positivity)
      hp' hq' hr' hd
    have heq : p = q := by
      apply Rat.eq_iff_mul_eq_mul.mpr
      apply sub_eq_zero.mp
      apply tinyInt
      push_cast
      rw [abs_lt]
      constructor <;> linarith only [abs_le.mp h1,abs_le.mp h2,abs_le.mp h3]
    rw [heq]
    linarith only [hq.2]
  · have hn : (N:ℝ) ≤ R := by exact_mod_cast (show N ≤ R by omega)
    have h1 := closeScale N p.den (x-y) R (by positivity) (by positivity)
      hn hp' hr' hd
    have h2 : |64*N*((p.den:ℝ)*x-p.num)| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 64*N)]
      exact hp.2
    rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 32*N), ← abs_mul,abs_le]
    constructor <;> linarith only [abs_le.mp h1,abs_le.mp h2]

private theorem scaleSize (k : ℕ) :
    64 ≤ scale (k+1) ∧ width k + 3 ≤ scale (k+1) := by
  induction k with
  | zero => norm_num [scale, width]
  | succ k ih =>
    have he : scale (k+1+1) = scale (k+1) * 2^32 := by
      unfold scale; rw [Nat.mul_add 32 (k+1) 1,Nat.mul_one,pow_add]
    rw [he]
    unfold width at *
    omega

private theorem eSmall {k : ℕ} (p : ℚ) (hpR : p.den < scale (k+1)) (e : ℝ)
    (he : (scale (k+1):ℝ)^3 * |e| ≤ (width k:ℝ) + 3) :
    |64 * p.den * e| ≤ 1 := by
  obtain ⟨h1,h2⟩ := scaleSize k
  have hr : (64:ℝ) ≤ scale (k+1) := by exact_mod_cast h1
  have hw : (width k:ℝ) + 3 ≤ scale (k+1) := by exact_mod_cast h2
  have hp : (p.den:ℝ) ≤ scale (k+1) := by exact_mod_cast hpR.le
  have spos : (0:ℝ) < scale (k+1) := by linarith
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 64*p.den)]
  apply le_of_mul_le_mul_left _ spos
  rw [mul_one,←mul_assoc]
  refine le_trans ?_ (he.trans hw)
  rw [pow_succ,sq,mul_assoc (scale (k+1):ℝ) (scale (k+1):ℝ)]
  gcongr

private theorem sides (T : Track N) (i : ℕ) (hi : i < N) (x : ℝ)
    (h : 32*(N:ℝ)*|x| ≤ 1) : |64 * (T.m + (i:ℝ)) * x| ≤ 6 := by
  obtain ⟨hp,hu⟩ := sizeAt T i hi
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 64 * (T.m + (i:ℝ)))]
  have hh := mul_le_mul_of_nonneg_right hu (abs_nonneg x)
  linarith only [hh,h]

/-- Two admissible indices in the same denominator layer with the same code must be
separated by at least the denominator of the first approximant. -/
theorem separated (T : Track N) {i j k : ℕ} {p q : ℚ} (hi : i < N) (hj : j < N)
    (hij : i < j) (hk : width k ≤ N) (hs : Same T k i j)
    (hp : Fits N (proj T i N) p) (hq : Fits N (proj T j N) q)
    (hpR : p.den < scale (k+1)) (hqR : q.den < scale (k+1)) :
    i + p.den ≤ j := by
  obtain ⟨hx, he⟩ := prox T i j N (width k) (by omega) (by omega) hk hs
  have hpow : (2:ℝ) ^ (width k) = (scale (k+1):ℝ)^3 := by
    unfold width scale
    push_cast
    rw [← pow_mul, show 96*(k+1)=32*(k+1)*3 by ring]
  rw [hpow] at hx he
  have hcross := crossFits hp hq hpR hqR (scaleSize k).1 hx
  have h₁ := sides T i hi ((p.den:ℝ)*proj T i N-p.num) (by linarith only [hp.2])
  have h₂ := sides T j hj ((p.den:ℝ)*proj T j N-p.num) hcross
  have h₃ := eSmall p hpR (err T i N - err T j N) he
  have heq : (p.den:ℤ) * (T.d j - T.d i) = p.num * ((j:ℤ) - i) := by
    apply sub_eq_zero.mp
    apply tinyInt
    push_cast
    rw [abs_lt]
    unfold err at h₃
    constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp h₃]
  have heq' := congrArg Int.natAbs heq
  rw [←Int.ofNat_sub hij.le] at heq'
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at heq'
  have hdvd : p.den ∣ j-i :=
    p.reduced.symm.dvd_of_dvd_mul_left ⟨_, heq'.symm⟩
  have := Nat.le_of_dvd (show 0 < j-i by omega) hdvd
  omega

end
end A073117Sparse

open A073117Sparse in
theorem OMA.solution : OMA.R_oeis_a073117_R2.H2 := by
  classical
  by_contra hn
  obtain ⟨N,hN,T,ht⟩ := makeTrack hn
  choose a ha using (fun i : ℕ => existsFits N hN (proj T i N))
  have hq (i : ℕ) (hi : i ∈ healthy T) :
      scale 1 ≤ (a i).den ∧ (a i).den ≤ 64*N := by
    obtain ⟨him,hg⟩ := Finset.mem_filter.mp hi
    exact ⟨approxLarge T hN i (Finset.mem_range.mp him) hg (a i) (ha i), (ha i).1⟩
  obtain ⟨k,i,j,_,hw,hi,hj,hij,hd,hc,hlo,hup,_,hup'⟩ :=
    collision T ht (many T ht) (few T) (fun i => (a i).den) hq
  have hii := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hjj := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hsep := separated T hii hjj hij hw (sameOfCode T k i j hc) (ha i) (ha j) hup hup'
  omega
