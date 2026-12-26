import OMAReductions.R_oeis_a262922_R1_H2_R1_H2_R1_H2_R1

-- Credit: @GTXFerrari
-- Credit: @0thomas
-- Starting estimate for the first-crossing reduction.
-- Adapted from @0thomas, the single-reset proof, including its credits.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a262922.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
open OMA.R_oeis_a262922_R1_H2_R1

namespace A262922.Lower
open OMA.S_oeis_a262922

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R1.lean (via LTS Wiki)
theorem odd_before {a m : ℕ} (h : a.gcd m = 1) (hm : 2 ∣ m) : ¬ 2 ∣ a := by
  intro ha
  have h2 := Nat.dvd_gcd ha hm
  rw [h] at h2
  omega
end A262922.Lower

namespace A262922.Lower
open OMA.S_oeis_a262922

def Move (T R m x s y t : ℕ) : Prop :=
  (y = x+m+R ∧ t=s+T) ∨
  (∃ g : ℕ, 2 ≤ g ∧ g ∣ m ∧ g ∣ T ∧ y*g=x ∧ t*g=s ∧
    ∀ k : ℕ, (x+k*s).gcd (m+k*T) = g) ∨
  (0 < s ∧ t=0 ∧ T*x=s*m)

theorem move_of_lane {x y m s t T R : ℕ} (hm : 0 < m) (hy : 0 < y)
    (h : ∀ k : ℕ, y+k*t = if (x+k*s).gcd (m+k*T) = 1 then
      x+k*s+(m+k*T)+R else (x+k*s) / (x+k*s).gcd (m+k*T)) :
    Move T R m x s y t := by
  obtain ⟨g,hg⟩ | he := affine_lane_gcd_or_reset hy hm h
  · have h0 := h 0
    have h1 := h 1
    simp only [hg] at h0 h1
    by_cases hgo : g = 1
    · simp [hgo] at h0 h1
      exact Or.inl ⟨h0, by omega⟩
    have hgm : g ∣ m := by simpa using
      (show g ∣ m+0*T from (hg 0 ▸ Nat.gcd_dvd_right _ _))
    have hgT : g ∣ T := by
      have hh : g ∣ m + T := by simpa using
        (show g ∣ m+1*T from (hg 1 ▸ Nat.gcd_dvd_right _ _))
      exact (Nat.dvd_add_iff_right hgm).mpr hh
    have mul (k : ℕ) : (y+k*t)*g=x+k*s := by
      rw [h k, if_neg (fun e => hgo ((hg k).symm.trans e)), ← hg k, Nat.div_mul_cancel]
      exact Nat.gcd_dvd_left _ _
    have a := mul 0
    have b := mul 1
    simp only [zero_mul, add_zero, one_mul, add_mul] at a b
    have hpos := Nat.pos_of_dvd_of_pos hgm hm
    exact Or.inr (Or.inl ⟨g,by omega,hgm,hgT,a,by omega,hg⟩)
  · exact Or.inr (Or.inr he)

def Bound (T R m x s : ℕ) : Prop := (m+R)*s < T*x + 6*s + 6*T

theorem Bound.step {T R m x s y t : ℕ} (_hT : 0 < T)
    (hb : Bound T R m x s) (hs : s ≤ 6*T) (ht : t ≤ 6*T)
    (hm : Move T R m x s y t) : Bound T R (m+1) y t := by
  unfold Bound at *
  rcases hm with ⟨rfl,rfl⟩ | ⟨g,hg,_,_,rfl,rfl,_⟩ | ⟨_,rfl,_⟩
  · nlinarith only [hb,ht]
  · have he := Nat.mul_le_mul_right (6*T) hg
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le g)
    nlinarith only [hb,hs,he]
  · simp only [mul_zero]
    omega

theorem rewind {T R m x s y t J : ℕ} (_hT : 0 < T)
    (hb : Bound T R m x s) (hm : Move T R m x s y t)
    (ht : 0 < t) (ha : T*y=t*J) (hd : J+6 ≤ m+R) :
    0 < s ∧ T*x = s*J ∧ ∃ g : ℕ, 2 ≤ g ∧ g ∣ m ∧ g ∣ T ∧ t*g = s ∧ y*g=x ∧
      ∀ k : ℕ, (x+k*s).gcd (m+k*T) = g := by
  unfold Bound at hb
  rcases hm with ⟨rfl,rfl⟩ | ⟨g,hg,hgm,hgT,rfl,rfl,hlaw⟩ | ⟨_,rfl,_⟩
  · have hmul := Nat.mul_le_mul_right (s+T) hd
    exfalso
    nlinarith only [ha,hb,hmul]
  · refine ⟨Nat.mul_pos ht (by omega), ?_, g,hg,hgm,hgT,rfl,rfl,hlaw⟩
    rw [← mul_assoc, ha]
    ring
  · omega

structure Block (L T : ℕ) where
  start : ℕ
  factors : ℕ → ℕ
  nontrivial : ∀ i < L, 2 ≤ factors i
  idx : ∀ i < L, factors i ∣ start+i
  per : ∀ i < L, factors i ∣ T
  x : ℕ → ℕ
  s : ℕ → ℕ
  next_x : ∀ i < L, x (i+1)*factors i = x i
  next_s : ∀ i < L, s (i+1)*factors i = s i
  law : ∀ i < L, ∀ k : ℕ, (x i+k*s i).gcd (start+i+k*T) = factors i
  aligned : ∀ i ≤ L, T*x i = s i*(start+L)
  last_pos : 0 < s L
  scaled : s L*(∏ i ∈ Finset.range L, factors i) ≤ 6*T
  cost : (∏ i ∈ Finset.range L, factors i) ≤ 6*T

theorem block_of_reset {T R M L : ℕ} {x s : ℕ → ℕ} (hT : 0 < T)
    (hs : ∀ i, s i ≤ 6*T)
    (hb : ∀ i, Bound T R (M+i) (x i) (s i))
    (hm : ∀ i, Move T R (M+i) (x i) (s i) (x (i+1)) (s (i+1)))
    (ht : 0 < s L) (ha : T*x L = s L*(M+L)) (hd : L+6 ≤ R) :
    Nonempty (Block L T) := by
  have hh (i : ℕ) (hi : i ≤ L) : 0 < s i ∧ T*x i = s i*(M+L) := by
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨ht,ha⟩
    | of_succ i hi ih =>
      have h := rewind hT (hb i) (hm i) ih.1 ih.2 (by omega)
      exact ⟨h.1,h.2.1⟩
  have hdv (i : ℕ) : ∃ g : ℕ, i < L → 2 ≤ g ∧ g ∣ M+i ∧ g ∣ T ∧ s (i+1)*g=s i ∧
      x (i+1)*g=x i ∧ ∀ k : ℕ, (x i+k*s i).gcd (M+i+k*T) = g := by
    by_cases h : i < L
    · have h' := hh (i+1) h
      obtain ⟨g,hg⟩ := (rewind hT (hb i) (hm i) h'.1 h'.2 (by omega)).2.2
      exact ⟨g,fun _ => hg⟩
    · exact ⟨1,fun hi => (h hi).elim⟩
  choose g hg using hdv
  have prod (i : ℕ) (hi : i ≤ L) : s i*(∏ k ∈ Finset.range i, g k) = s 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.prod_range_succ, Nat.mul_comm _ (g i), ← mul_assoc, (hg i hi).2.2.2.1]
      exact ih (by omega)
  refine ⟨⟨M,g,fun i hi => (hg i hi).1,fun i hi => (hg i hi).2.1,
    fun i hi => (hg i hi).2.2.1, x, s,
    fun i hi => (hg i hi).2.2.2.2.1, fun i hi => (hg i hi).2.2.2.1,
    fun i hi => (hg i hi).2.2.2.2.2, fun i hi => (hh i hi).2, ht,
    (prod L le_rfl).le.trans (hs 0), ?_⟩⟩
  exact (Nat.le_mul_of_pos_left _ ht).trans ((prod L le_rfl).le.trans (hs 0))

end A262922.Lower

namespace A262922.Lower
open OMA.S_oeis_a262922

def Law (T R m x s y t : ℕ) : Prop :=
  ∀ k : ℕ, y+k*t = if (x+k*s).gcd (m+k*T) = 1 then
    x+k*s+(m+k*T)+R else (x+k*s) / (x+k*s).gcd (m+k*T)

theorem Law.move {T R m x s y t : ℕ} (h : Law T R m x s y t)
    (hm : 0 < m) (hy : 0 < y) : Move T R m x s y t := move_of_lane hm hy h

/-- A reset at distance d before a period multiple returns at most 6d. -/
theorem reset_return {T R m d x s y : ℕ} (hT : 0 < T) (hm : 0 < m) (hd : 0 < d)
    (hb : T ∣ m+d) (hs : 0 < s) (h6 : s ≤ 6*T) (he : T*x=s*m)
    (law : Law T R m x s y 0) : y ≤ 6*d := by
  have hdiv : T ∣ s*d := by
    have h := dvd_mul_of_dvd_right hb s
    rw [Nat.mul_add,← he] at h
    exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr h
  obtain ⟨v,hv⟩ := hdiv
  have hvp : 0 < v := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,mul_zero] at hv
    exact (Nat.mul_pos hs hd).ne' hv)
  have hv6 : v ≤ 6*d := by
    apply Nat.le_of_mul_le_mul_left _ hT
    rw [← hv]
    exact (Nat.mul_le_mul_right d h6).trans (le_of_eq (by ring))
  let k := y+1
  let a := x+k*s
  let b := m+k*T
  have hb' : 0 < b := by unfold b; omega
  have ha : y < a := by
    have := Nat.le_mul_of_pos_right k hs
    dsimp [a,k] at *
    omega
  have hl := law k
  rw [mul_zero,add_zero] at hl
  change y = if a.gcd b = 1 then a+b+R else a / a.gcd b at hl
  have hy : y=a/a.gcd b := by split at hl <;> omega
  have hrel : d*a=v*b := by
    apply Nat.eq_of_mul_eq_mul_left hT
    unfold a b
    calc
      _ = d*(T*x) + k*T*(s*d) := by ring
      _ = _ := by rw [he, ← Nat.mul_assoc T v, ← hv]; ring
  have hga := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hgb := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hgp := Nat.gcd_pos_of_pos_right a hb'
  have hc := Nat.coprime_div_gcd_div_gcd hgp
  have hz : a/a.gcd b ∣ v * (b/a.gcd b) := by
    have hh : d*(a/a.gcd b) = v*(b/a.gcd b) := by
      apply Nat.eq_of_mul_eq_mul_right hgp
      rw [Nat.mul_assoc,hga,Nat.mul_assoc,hgb,hrel]
    rw [← hh]
    exact dvd_mul_left _ _
  rw [hy]
  exact (Nat.le_of_dvd hvp (hc.dvd_of_dvd_mul_right hz)).trans hv6

def Upper (T R B m x s : ℕ) : Prop :=
  T*x ≤ (B+R+6)*s + 6*T*(B-m+1)

theorem Upper.step {T R B m x s y t : ℕ} (h : Upper T R B m x s) (hT : 0 < T)
    (hm : 0 < m) (hle : m < B) (hB : T ∣ B) (h6 : s ≤ 6*T)
    (hy : 0 < y) (law : Law T R m x s y t) : Upper T R B (m+1) y t := by
  unfold Upper at *
  let d := B-(m+1)
  have hd : B-m=d+1 := by dsimp [d]; omega
  change T*y ≤ (B+R+6)*t + 6*T*(d+1)
  rw [hd] at h
  rcases law.move hm hy with ⟨rfl,rfl⟩ | ⟨g,hg,_,_,rfl,rfl,_⟩ | ⟨hs,rfl,he⟩
  · have := Nat.mul_le_mul_left T hle.le
    nlinarith only [this,h]
  · have hh : 6*T*(d+1+1) ≤ 6*T*(d+1)*g := by
      rw [Nat.mul_assoc (6*T) (d+1) g]
      apply Nat.mul_le_mul_left
      nlinarith
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < g)
    nlinarith only [h,hh]
  · have hb : T ∣ m+(d+1) := by rwa [show m+(d+1)=B by omega]
    have hc := reset_return hT hm (by omega) hb hs h6 he law
    simpa only [mul_zero,zero_add, show 6*T*(d+1)=T*(6*(d+1)) by ring] using
      (Nat.mul_le_mul_left T hc)

end A262922.Lower

namespace A262922.Lower
open OMA.S_oeis_a262922

structure Lanes (R T : ℕ) where
  M : ℕ
  x : ℕ → ℕ
  s : ℕ → ℕ
  mpos : 0 < M
  xpos : ∀ i, 0 < x i
  cap : ∀ i, s i ≤ 6*T
  first : s 0 = 0
  law : ∀ i, Law T R (M+i) (x i) (s i) (x (i+1)) (s (i+1))

namespace Lanes
variable {R T : ℕ} (b : Lanes R T)

theorem step (i : ℕ) : Move T R (b.M+i) (b.x i) (b.s i) (b.x (i+1)) (b.s (i+1)) :=
  (b.law i).move (by have := b.mpos; omega) (b.xpos _)

theorem lower (hT : 0 < T) (i : ℕ) : Bound T R (b.M+i) (b.x i) (b.s i) := by
  induction i with
  | zero => unfold Bound; rw [b.first,mul_zero]; omega
  | succ i ih =>
    rw [← Nat.add_assoc]
    exact ih.step hT (b.cap i) (b.cap _) (b.step i)

theorem upper {c : ℕ} (hT : 0 < T) (hc : b.x 0 ≤ c) (hb : T ∣ b.M+c)
    (i : ℕ) (hi : i ≤ c) : Upper T R (b.M+c) (b.M+i) (b.x i) (b.s i) := by
  induction i with
  | zero =>
    unfold Upper
    rw [b.first,mul_zero,zero_add,add_zero,Nat.add_sub_cancel_left]
    have := Nat.mul_le_mul_left T hc
    nlinarith
  | succ i ih =>
    rw [← Nat.add_assoc]
    exact (ih (by omega)).step hT (by have := b.mpos; omega) (by omega) hb (b.cap _)
      (b.xpos _) (b.law i)

theorem aligned_cost {j L : ℕ} (hT : 0 < T) (hj : L ≤ j) (hL : L+6 ≤ R)
    (hs : 0 < b.s j) (ha : T*b.x j = b.s j*(b.M+j)) :
    b.s j*2^L ≤ 6*T := by
  have hc : b.s j*2^L ≤ b.s (j-L) := by
    have hb (d : ℕ) (hd : d ≤ L) :
        0 < b.s (j-d) ∧ T*b.x (j-d) = b.s (j-d)*(b.M+j) ∧
        b.s j*2^d ≤ b.s (j-d) := by
      induction d with
      | zero => simp [hs,ha]
      | succ d ih =>
        let i := j-(d+1)
        have hi : j-d=i+1 := by dsimp [i]; omega
        obtain ⟨hp,he,hc⟩ := ih (by omega)
        rw [hi] at hp he hc
        obtain ⟨hp',he',g,hg,_,_,hm,_⟩ :=
          rewind hT (b.lower hT i) (b.step i) hp he (by dsimp [i]; omega)
        refine ⟨hp',he',?_⟩
        rw [pow_succ,← Nat.mul_assoc]
        exact (Nat.mul_le_mul hc hg).trans hm.le
    exact (hb L le_rfl).2.2
  exact hc.trans (b.cap _)

def radius (R : ℕ) := 6*R+42

theorem exp_radius {r : ℕ} (hr : 16 ≤ r) : 6*radius r < 2^(r-6) := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r h ih =>
    rw [show r+1-6=r-6+1 by omega,pow_succ]
    unfold radius at *
    omega

/-- An isolated nonzero distance to a period multiple rules out a reset. -/
theorem off_center {j d : ℕ} (hT : 0 < T) (hR : 16 ≤ R) (hj : R-6 ≤ j)
    (hd : 0 < d) (hsmall : d ≤ radius R)
    (hdiv : T ∣ b.M+j+d ∨ T ∣ b.M+j-d ∧ d ≤ b.M+j)
    (hs : 0 < b.s j) : 0 < b.s (j+1) := by
  by_contra! h
  have he : T*b.x j = b.s j*(b.M+j) := by
    rcases b.step j with ⟨_,h'⟩ | ⟨g,_,_,_,_,h',_⟩ | ⟨_,_,h'⟩
    · omega
    · rw [show b.s (j+1)=0 by omega,zero_mul] at h'
      omega
    · exact h'
  have hv : T ∣ b.s j*(b.M+j) := he ▸ dvd_mul_right _ _
  have hx : T ∣ b.s j*d := by
    rcases hdiv with hb | ⟨hb,hle⟩
    · have h' := dvd_mul_of_dvd_right hb (b.s j)
      rw [Nat.mul_add] at h'
      exact (Nat.dvd_add_iff_right hv).mpr h'
    · have h' := dvd_mul_of_dvd_right hb (b.s j)
      apply (Nat.dvd_add_iff_right h').mpr
      rw [← Nat.mul_add,Nat.sub_add_cancel hle]
      exact hv
  have h1 := Nat.le_of_dvd (Nat.mul_pos hs hd) hx
  have h2 := b.aligned_cost hT hj (by omega) hs he
  have h3 := Nat.mul_lt_mul_of_pos_left (exp_radius hR) hs
  have h4 := Nat.mul_le_mul_left (b.s j) hsmall
  nlinarith only [h1,h2,h3,h4]

end Lanes
end A262922.Lower

namespace A262922.Lower
namespace Lanes
variable {R T : ℕ} (b : Lanes R T)

/-- The last update before a period multiple adds. -/
theorem before {j : ℕ} (hT : 0 < T) (hR : 16 ≤ R) (hj : R-6 ≤ j)
    (hb : T ∣ b.M+j+1) :
    b.x (j+1) = b.x j + (b.M+j) + R ∧ b.s (j+1) = b.s j + T := by
  rcases b.step j with hh | ⟨g,hg,hm,ht,_⟩ | ⟨hs,hz,_⟩
  · exact hh
  · have := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right hm).mpr (ht.trans hb))
    omega
  · have hp := b.off_center hT hR hj (d:=1) (by decide) (by unfold radius; omega) (Or.inl hb) hs
    omega

/-- At the center the exact gcd is the signed intercept. -/
theorem center {c : ℕ} (hT : 0 < T) (hR : 16 ≤ R) (hc : R+b.x 0 ≤ c)
    (hb : T ∣ b.M+c) :
    ∃ g, 2 ≤ g ∧ g ≤ radius R ∧ b.s (c+1)*g=b.s c ∧
      0 < b.s (c+1) ∧ (R-7)*b.s (c+1)<T ∧ T ≤ (R+12)*b.s (c+1) ∧
      ∃ w, b.M+c=T*w ∧ b.x (c+1)=w*b.s (c+1)+1 := by
  obtain ⟨j,hj⟩ : ∃ j, c=j+1 := ⟨c-1, by omega⟩
  have hh : T ∣ b.M+j+1 := by rwa [show b.M+j+1=b.M+c by omega]
  have hbef := b.before hT hR (by omega) hh
  have he : T ≤ b.s c := by rw [hj,hbef.2]; omega
  have hl : (b.M+c+(R-7))*b.s c < T*b.x c := by
    have hu := b.lower hT j
    unfold Bound at hu
    rw [hj, hbef.1, hbef.2]
    have heq : R-7+7=R := by omega
    have := congrArg (fun r => r*(b.s j+T)) heq
    nlinarith only [this,hu]
  have hup := b.upper hT (by omega : b.x 0 ≤ c) hb c le_rfl
  unfold Upper at hup
  rw [Nat.sub_self] at hup
  obtain ⟨w,hw⟩ := hb
  have hx : w*b.s c < b.x c := by
    rw [hw] at hl
    apply Nat.lt_of_mul_lt_mul_left (a:=T)
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ (R-7))).trans_lt hl
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hx.le
  have hzlo : (R-7)*b.s c < T*z := by
    rw [hw,hz] at hl
    nlinarith only [hl]
  have hzhi : T*z ≤ (R+12)*b.s c := by
    rw [hw,hz] at hup
    nlinarith only [hup,he]
  have h2 : 2 ≤ z := by
    have h := Nat.mul_le_mul (by omega : 2 ≤ R-7) he
    by_contra! h'
    have h'' := Nat.mul_le_mul_left T (by omega : z ≤ 1)
    omega
  have hrad : z ≤ radius R := by
    have h := b.cap c
    apply Nat.le_of_mul_le_mul_left _ hT
    unfold radius
    rw [hw,hz] at hup
    have h' := Nat.mul_le_mul_left (R+6) h
    nlinarith only [hup,h']
  have hk : ∃ k, z ∣ (w+k) := by
    refine ⟨(w+1)*z-w,?_⟩
    rw [Nat.add_sub_of_le (by have := Nat.le_mul_of_pos_right (w+1) (by omega : 0 < z); omega)]
    exact dvd_mul_left _ _
  obtain ⟨k,hk⟩ := hk
  let m := b.M+c
  have hd : z ∣ (b.x c+k*b.s c).gcd (m+k*T) := by
    apply Nat.dvd_gcd
    · rw [hz,show w*b.s c+z+k*b.s c=(w+k)*b.s c+z by ring]
      exact Nat.dvd_add (dvd_mul_of_dvd_left hk _) (dvd_refl _)
    · unfold m
      rw [hw, show T*w+k*T=T*(w+k) by ring]
      exact dvd_mul_of_dvd_right hk _
  rcases b.step c with ⟨hv,hs⟩ | ⟨g,_,_,_,hx',hs,law⟩ | ⟨_,_,ha⟩
  · have hh' := (b.law c) k
    change b.x (c+1)+k*b.s (c+1) =
      if (b.x c+k*b.s c).gcd (m+k*T) = 1 then _ else _ at hh'
    have hg : (b.x c+k*b.s c).gcd (m+k*T) ≠ 1 :=
      fun eg => (by have := Nat.eq_one_of_dvd_one (eg ▸ hd); omega)
    rw [if_neg hg] at hh'
    have hval := Nat.div_le_self (b.x c+k*b.s c) ((b.x c+k*b.s c).gcd (m+k*T))
    rw [hs,hv] at hh'
    have := b.mpos
    nlinarith
  · unfold m at hd
    rw [law k] at hd
    have hz' : g ∣ z := by
      have hgd : g ∣ b.x c := ⟨b.x (c+1),by rw [Nat.mul_comm]; exact hx'.symm⟩
      have hgs : g ∣ b.s c := ⟨b.s (c+1),by rw [Nat.mul_comm]; exact hs.symm⟩
      rw [hz] at hgd
      exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hgs w)).mpr hgd
    have hgz := Nat.dvd_antisymm hz' hd
    subst g
    refine ⟨z,h2,hrad,hs,?_,?_,?_,?_⟩
    · by_contra! h
      rw [show b.s (c+1)=0 by omega,zero_mul] at hs
      omega
    · rw [← hs,← Nat.mul_assoc] at hzlo
      exact Nat.lt_of_mul_lt_mul_right hzlo
    · rw [← hs,← Nat.mul_assoc] at hzhi
      exact Nat.le_of_mul_le_mul_right hzhi (by omega)
    · refine ⟨w,hw,?_⟩
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < z)
      rw [hx',hz,← hs]
      ring
  · rw [hw,hz] at ha
    nlinarith only [ha,Nat.mul_pos hT (by omega : 0 < z)]

end Lanes
end A262922.Lower

namespace A262922.Lower
namespace Lanes
variable {R T : ℕ} (b : Lanes R T)

def price (m : ℕ) := if 2 ∣ m then 2 else if 3 ∣ m then 3 else 5

theorem price_le {m g : ℕ} (hg : 2 ≤ g) (hd : g ∣ m) : price m ≤ g := by
  unfold price
  split
  · exact hg
  · rename_i hn
    have hu : ¬2 ∣ g := fun h => hn (h.trans hd)
    split
    · omega
    · rename_i hk
      have hv : ¬3 ∣ g := fun h => hk (h.trans hd)
      omega

theorem price_six (m : ℕ) : price m * price (m+1) * price (m+2) *
    price (m+3) * price (m+4) * price (m+5) = 600 := by
  have hh (j : ℕ) : price (m+j) = price (m%6+j) := by
    unfold price
    simp only [show (2 ∣ m+j) = (2 ∣ m%6+j) by apply propext;omega,
      show (3 ∣ m+j) = (3 ∣ m%6+j) by apply propext;omega]
  have h0 := hh 0
  simp only [add_zero] at h0
  rw [h0,hh 1,hh 2,hh 3,hh 4,hh 5]
  have hx : ∀ a : Fin 6, price a.val * price (a.val+1) * price (a.val+2) *
      price (a.val+3) * price (a.val+4) * price (a.val+5) = 600 := by decide
  exact hx ⟨m%6,Nat.mod_lt _ (by decide)⟩

theorem price_many {m l : ℕ} (f : ℕ → ℕ) (g : ℕ → ℕ)
    (h : ∀ i, i < l*6 → f (i+1)*g i=f i ∧ price (m+i) ≤ g i) :
    f (l*6)*600^l ≤ f 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    let a := l*6
    have hp (i : ℕ) (hi : i < a+6) : f (i+1)*price (m+i) ≤ f i := by
      obtain ⟨he,hg⟩ := h i (by unfold a at hi;omega)
      exact (Nat.mul_le_mul_left _ hg).trans he.le
    have hc : f (a+6) * 600 ≤ f a := by
      rw [← price_six (m+a),Nat.mul_comm]
      rw [Nat.mul_assoc,Nat.mul_comm (price _ ) (f _)]
      have upd (r : ℕ) (hr : r < 6) : f (a+r+1)*price (m+a+r) ≤ f (a+r) := by
        rw [Nat.add_assoc m]
        exact hp _ (by omega)
      apply le_trans (Nat.mul_le_mul_left _ (upd 5 (by decide)))
      iterate 4
        rw [Nat.mul_assoc,Nat.mul_comm (price _) (f _)]
        apply le_trans (Nat.mul_le_mul_left _ (upd _ (by decide)))
      rw [Nat.mul_comm]
      exact hp a (by omega)
    rw [Nat.succ_mul, pow_succ',← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ hc).trans (ih (fun i hi => h i (by omega)))

theorem price_terminal {j : ℕ} (ht : 0 < T) (hr : 126 ≤ R) (hj : R ≤ j)
    (hp : 0 < b.s j) (ha : T*b.x j=b.s j*(b.M+j)) : 2^180 ≤ T := by
  let a := j-120
  let f (n : ℕ) := b.x (a+n)
  let u (n : ℕ) := b.s (a+n)
  have he : a+120=j := by unfold a;omega
  obtain ⟨blk⟩ := block_of_reset (M:=b.M+a) (L:=120) (x:=f) (s:=u) (R:=R) ht
    (fun _ => b.cap _) (fun i => by rw [Nat.add_assoc];exact b.lower ht _)
    (fun i => by
      unfold f u
      rw [Nat.add_assoc b.M,← Nat.add_assoc a]
      exact b.step _) (by unfold u;rwa [he])
    (by unfold f u;rw [Nat.add_assoc,he];exact ha) (by omega)
  have hh := price_many (l:=20) (m:=blk.start) blk.s blk.factors (by
    intro i hi
    exact ⟨blk.next_s i hi,price_le (blk.nontrivial i hi) (blk.idx i hi)⟩)
  have hb : blk.s 0 ≤ 6*T := by
    have hh (i : ℕ) (hi : i ≤ 120) :
        blk.s i*(∏ k ∈ Finset.range i, blk.factors k)=blk.s 0 := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Finset.prod_range_succ,Nat.mul_comm _ (blk.factors i),← Nat.mul_assoc,blk.next_s i hi]
        exact ih (by omega)
    rw [← hh 120 le_rfl]
    exact blk.scaled
  have hc : 600^20 ≤ 6*T :=
    (Nat.le_mul_of_pos_left _ blk.last_pos).trans (hh.trans hb)
  omega

end Lanes
end A262922.Lower

namespace A262922.Lower
namespace Origin

/-- On an ordinary lane, evaluate the constant gcd at a suitable lift to
recover the full gcd of the integer projected value and the offset. -/
theorem project_gcd {T w i v s d : ℕ} (hpos : 0 < v.gcd i)
    (h : ∀ k : ℕ, (w*s+v+k*s).gcd (T*w+i+k*T) = d) : d = v.gcd i := by
  have h0 := h 0
  have h1 := h 1
  simp only [zero_mul,add_zero,one_mul] at h0 h1
  have hd0 : d ∣ w*s+v := h0 ▸ Nat.gcd_dvd_left _ _
  have hd1 : d ∣ w*s+v+s := h1 ▸ Nat.gcd_dvd_left _ _
  have ht0 : d ∣ T*w+i := h0 ▸ Nat.gcd_dvd_right _ _
  have ht1 : d ∣ T*w+i+T := h1 ▸ Nat.gcd_dvd_right _ _
  have hds := (Nat.dvd_add_iff_right hd0).mpr hd1
  have hdt := (Nat.dvd_add_iff_right ht0).mpr ht1
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hds _)).mpr hd0)
      ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hdt _)).mpr ht0)
  · let k := w*(v.gcd i)-w
    have hc : v.gcd i ∣ w+k := by
      unfold k
      rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_right w hpos)]
      exact dvd_mul_left _ _
    rw [← h k]
    apply Nat.dvd_gcd
    · rw [show w*s+v+k*s=(w+k)*s+v by ring]
      exact Nat.dvd_add (dvd_mul_of_dvd_left hc _) (Nat.gcd_dvd_left _ _)
    · rw [show T*w+i+k*T=T*(w+k)+i by ring]
      exact Nat.dvd_add (dvd_mul_of_dvd_right hc _) (Nat.gcd_dvd_right _ _)

theorem fixed_step {T R w i v s x t : ℕ} (hpos : 0 < v.gcd i)
    (fixed : ∃ d, ∀ k : ℕ, (w*s+v+k*s).gcd (T*w+i+k*T) = d)
    (law : Law T R (T*w+i) (w*s+v) s x t) :
    (v.gcd i=1 ∧ x=w*t+(v+i+R) ∧ t=s+T) ∨
    (1 < v.gcd i ∧ x=w*t+(v/(v.gcd i)) ∧ t*v.gcd i=s) := by
  obtain ⟨d,h⟩ := fixed
  have hd := project_gcd hpos h
  subst d
  have h0 := law 0
  have h1 := law 1
  simp only [h] at h0 h1
  simp only [zero_mul,add_zero,one_mul] at h0 h1
  by_cases hg : v.gcd i=1
  · rw [if_pos hg] at h0 h1
    have hs : t=s+T := by omega
    exact Or.inl ⟨hg,by rw [h0,hs]; ring,hs⟩
  have mul (k : ℕ) : (x+k*t)*v.gcd i=w*s+v+k*s := by
    rw [law k]
    simp only [h, if_neg hg]
    apply Nat.div_mul_cancel
    rw [← h k]
    exact Nat.gcd_dvd_left _ _
  have he := mul 0
  have he' := mul 1
  simp only [zero_mul,add_zero,one_mul,add_mul] at he he'
  have hv := hpos
  have hs : t*v.gcd i=s := by omega
  refine Or.inr ⟨by omega,?_,hs⟩
  apply Nat.eq_of_mul_eq_mul_right hv
  rw [he,Nat.add_mul,Nat.mul_assoc,hs,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

end Origin
end A262922.Lower

namespace A262922.Lower.Finite

/-- Bounded existential search, including both endpoints. -/
def anyTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n+1 => f (n+1) || anyTo f n

theorem anyTo_of {f : ℕ → Bool} {i n : ℕ} (hi : i ≤ n) (h : f i=true) : anyTo f n=true := by
  induction n with
  | zero => rw [show i=0 by omega] at h; exact h
  | succ n ih =>
    rw [anyTo,Bool.or_eq_true]
    by_cases h' : i=n+1
    · exact Or.inl (h' ▸ h)
    · exact Or.inr (ih (by omega))

def limit (R d : ℕ) := 6*(d+6-R)+6

/-- Fuel-limited backward search from projected input -z at distance d. -/
def back (R : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f+1, d, z =>
    let j := d+1
    let ok := fun u g => decide (u < limit R j) && (Nat.gcd u j == g) && back R f j u
    (decide (z+R < j) && (Nat.gcd (z+R) j == 1)) || ok (z+R-j) 1 ||
      anyTo (fun g => decide (2 ≤ g) && ok (z*g) g) j

def backwardTest (R : ℕ) :=
  anyTo (fun z => decide (z < limit R 0) && back R 24 0 z) (limit R 0)

end A262922.Lower.Finite

namespace A262922.Lower.Finite
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem no_back : anyTo (fun r => backwardTest (r+4)) 11 = false := by decide +kernel
end A262922.Lower.Finite

namespace A262922.Lower.Finite

/-- At offset -d, the gcd at a suitable lift contains gcd(z,d). -/
theorem minus {T w m d x s z a : ℕ} (hd : 0 < d)
    (hm : m+d=T*w) (hz : x+z=w*s)
    (hg : ∀ k : ℕ, (x+k*s).gcd (m+k*T) = a) : z.gcd d ∣ a := by
  let k := w*(z.gcd d)-w
  have hc : z.gcd d ∣ w+k := by
    unfold k
    rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_right w (Nat.gcd_pos_of_pos_right z hd))]
    exact dvd_mul_left _ _
  rw [← hg k]
  apply Nat.dvd_gcd
  · apply (Nat.dvd_add_iff_left (Nat.gcd_dvd_left z d)).mpr
    rw [show x+k*s+z=(w+k)*s by rw [Nat.add_mul,← hz]; ring]
    exact dvd_mul_of_dvd_left hc _
  · apply (Nat.dvd_add_iff_left (Nat.gcd_dvd_right z d)).mpr
    rw [show m+k*T+d=T*(w+k) by rw [Nat.mul_add,← hm]; ring]
    exact dvd_mul_of_dvd_right hc _

theorem bounded {T R w m d x s z : ℕ} (_hT : 0 < T) (hs : s ≤ 6*T)
    (h : Bound T R m x s) (hm : m+d=T*w) (hz : x+z=w*s) :
    z < limit R d := by
  have he : T*z+R*s < (d+6)*s+6*T := by
    unfold Bound at h
    have hh := congrArg (· * s) hm
    have hv := congrArg (T * ·) hz
    nlinarith only [hh,hv,h]
  unfold limit
  apply Nat.lt_of_mul_lt_mul_left (a:=T)
  have hl := Nat.mul_le_mul_right s (show d+6 ≤ (d+6-R)+R by omega)
  have hu := Nat.mul_le_mul_left (d+6-R) hs
  nlinarith only [hl,hu,he]

theorem backward {T R w : ℕ} (b : Lanes R T) (hT : 0 < T)
    {f i d z : ℕ} (hf : f ≤ i) (hm : b.M+i+d=T*w) (hz : b.x i+z=w*b.s i) :
    back R f d z = true := by
  induction f generalizing i d z with
  | zero => rfl
  | succ f ih =>
    obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
    have hd : b.M+j+(d+1)=T*w := by omega
    rw [back]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    rcases b.step j with ⟨hx,hs⟩|⟨g,hg,hmg,hgt,hx,hs,law⟩|⟨_,hs,_⟩
    · left
      have law (k : ℕ) : (b.x j+k*b.s j).gcd (b.M+j+k*T) = 1 := by
        have hl := b.law j k
        by_contra hn
        rw [if_neg hn, hx,hs,Nat.mul_add k] at hl
        have hu := Nat.div_le_self (b.x j+k*b.s j) ((b.x j+k*b.s j).gcd (b.M+j+k*T))
        have := b.mpos
        omega
      by_cases h : z+R < d+1
      · refine Or.inl ⟨h,?_⟩
        have hsum : b.x j+(b.M+j)+(z+R)=w*(b.s j+T) := by
          rw [hx,hs] at hz
          omega
        apply Nat.eq_one_of_dvd_one
        apply minus (by omega) hd hsum
        intro k
        rw [show b.x j+(b.M+j)+k*(b.s j+T)=b.x j+k*b.s j+(b.M+j+k*T) by ring,
          Nat.gcd_add_self_left]
        exact law k
      right
      have he : b.x j+(z+R-(d+1))=w*b.s j := by
        rw [hx,hs,Nat.mul_add,Nat.mul_comm w T,← hd] at hz
        omega
      exact ⟨⟨bounded hT (b.cap j) (b.lower hT j) hd he,
        Nat.eq_one_of_dvd_one (minus (by omega) hd he law)⟩,ih (by omega) hd he⟩
    · right
      have hgd : g ∣ d+1 := (Nat.dvd_add_iff_right hmg).mpr
        (hd ▸ (show g ∣ T*w from dvd_mul_of_dvd_left hgt _))
      have he : b.x j+z*g=w*b.s j := by
        rw [← hx,← hs,← Nat.add_mul,hz,Nat.mul_assoc]
      have hge : (z*g).gcd (d+1)=g := Nat.dvd_antisymm (minus (by omega) hd he law)
        (Nat.dvd_gcd (dvd_mul_left _ _) hgd)
      apply anyTo_of (Nat.le_of_dvd (by omega) hgd)
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨hg,⟨bounded hT (b.cap j) (b.lower hT j) hd he,hge⟩,ih (by omega) hd he⟩
    · rw [hs,mul_zero] at hz
      have := b.xpos (j+1)
      omega

end A262922.Lower.Finite

namespace A262922.Lower.Finite

theorem aligned_quot {i v x m : ℕ} (hi : 0 < i) (hv : 0 < v) (hm : i < m)
    (he : i*x=m*v) : x.gcd m ≠ 1 ∧ x / (x.gcd m)=v / (v.gcd i) := by
  have hh : i*(x.gcd m)=m*(v.gcd i) := by
    rw [← Nat.gcd_mul_left, he, Nat.mul_comm i m,Nat.gcd_mul_left]
  have hg := Nat.gcd_pos_of_pos_left i hv
  constructor
  · intro hn
    rw [hn,mul_one] at hh
    have := Nat.le_mul_of_pos_right m hg
    omega
  · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (hi.trans hm) hg)
    calc
      _ = i*x := by rw [← hh,Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      _ = _ := by rw [he,Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

theorem aligned_step {T R w i v s x t : ℕ} (hT : 0 < T) (hv : 0 < v)
    (he : T*v=s*i) (law : Law T R (T*w+i) (w*s+v) s x t) :
    x=v/(v.gcd i) ∧ t=0 := by
  have hi : 0 < i := Nat.pos_of_ne_zero (by
    intro hz; rw [hz,mul_zero] at he; exact (Nat.mul_pos hT hv).ne' he)
  have hh (k : ℕ) (hk : 0 < k) : x+k*t=v/(v.gcd i) := by
    have hm : i < T*w+i+k*T := by have := Nat.mul_pos hk hT;omega
    have heq : i*(w*s+v+k*s)=(T*w+i+k*T)*v := by
      calc
        _ = (w+k)*(s*i)+i*v := by ring
        _ = _ := by rw [← he]; ring
    obtain ⟨hg,hq⟩ := aligned_quot hi hv hm heq
    rw [law k,if_neg hg,hq]
  have h1 := hh 1 (by decide)
  have h2 := hh 2 (by decide)
  constructor <;> omega

theorem nonaligned {T R w i v s x t : ℕ} (hm : 0 < T*w+i)
    (hx : 0 < x) (hn : T*v ≠ s*i)
    (law : Law T R (T*w+i) (w*s+v) s x t) :
    ∃ d, ∀ k : ℕ, (w*s+v+k*s).gcd (T*w+i+k*T) = d := by
  rcases affine_lane_gcd_or_reset hx hm law with h|⟨_,_,he⟩
  · exact h
  · exact (hn (by nlinarith only [he])).elim

end A262922.Lower.Finite

namespace A262922.Lower.Finite
theorem center_positive {R T c w : ℕ} (b : Lanes R T) (hT : 0 < T)
    (hR : 4 ≤ R) (hR' : R ≤ 15) (hc : 24 ≤ c) (hb : b.M+c=T*w) :
    w*b.s c < b.x c := by
  by_contra! h
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
  have hh : b.M+c+0=T*w := by omega
  have hlim := bounded hT (b.cap c) (b.lower hT c) hh hz.symm
  have hback : backwardTest R = true := by
    apply anyTo_of hlim.le
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hlim,backward b hT hc hh hz.symm⟩
  have h' : anyTo (fun r => backwardTest (r+4)) 11=true := by
    apply anyTo_of (by omega : R-4 ≤ 11)
    rwa [Nat.sub_add_cancel hR]
  rw [no_back] at h'
  contradiction

end A262922.Lower.Finite

namespace A262922.Lower
namespace Blocks

def num (T s : ℕ) := s/(T.gcd s)
def den (T s : ℕ) := T/(T.gcd s)

theorem den_pos {T : ℕ} (ht : 0 < T) (s : ℕ) : 0 < den T s :=
  Nat.div_pos (Nat.gcd_le_left s ht) (Nat.gcd_pos_of_pos_left s ht)

theorem den_dvd {T s : ℕ} : den T s ∣ T :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem eqn (T s : ℕ) : den T s * s = num T s * T := by
  by_cases h : T=0
  · subst T; simp [den]
  have hg := Nat.gcd_pos_of_pos_left s (Nat.pos_of_ne_zero h)
  apply Nat.eq_of_mul_eq_mul_left hg
  unfold den num
  rw [← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    ← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),Nat.mul_comm T s]

/-- Error measured relative to a line through the point with abscissa
1-R and ordinate 1. This normalization keeps all state coordinates natural. -/
def Good (K T R m x s : ℕ) :=
  0 < s ∧ K ≤ den T s ∧ T*x ≤ (m+R-1)*s+T

end Blocks
end A262922.Lower

namespace A262922.Lower
namespace Lanes
open Blocks
variable {R T : ℕ} (b : Lanes R T)

theorem signed_first {c w : ℕ} (hT : 0 < T) (hR : 4 ≤ R)
    (hc : 24+R+b.x 0 ≤ c) (hb : b.M+c=T*w) :
    ∃ v, (v=1 ∨ (R ≤ 15 ∧ v=R+1)) ∧ b.x (c+1)=w*b.s (c+1)+v := by
  by_cases h : 16 ≤ R
  · obtain ⟨_,_,_,_,_,_,_,w',hw,hx⟩ := b.center hT h (by omega : R+b.x 0 ≤ c) ⟨w,hb⟩
    rw [hb] at hw
    rw [← Nat.eq_of_mul_eq_mul_left hT hw] at hx
    exact ⟨1,Or.inl rfl,hx⟩
  have hp := Finite.center_positive b hT hR (by omega) (by omega : 24 ≤ c) hb
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hp.le
  have hpos : 0 < z := by omega
  have hl : Law T R (T*w+0) (w*b.s c+z) (b.s c) (b.x (c+1)) (b.s (c+1)) := by
    simpa only [add_zero,hb,hz] using b.law c
  have hna : T*z ≠ b.s c*0 := by rw [mul_zero]; exact (Nat.mul_pos hT hpos).ne'
  have he := Origin.fixed_step (Nat.gcd_pos_of_pos_left 0 hpos)
      (Finite.nonaligned (by omega) (b.xpos _) hna hl) hl
  simp only [Nat.gcd_zero_right,add_zero] at he
  rcases he with ⟨hg,hx,_⟩|⟨_,hx,_⟩
  · rw [hg,Nat.add_comm 1] at hx
    exact ⟨_,Or.inr ⟨by omega,rfl⟩,hx⟩
  · rw [Nat.div_self hpos] at hx
    exact ⟨_,Or.inl rfl,hx⟩

end Lanes
end A262922.Lower

namespace A262922.Lower.Large
open Blocks A262922.Lower.Finite

/-- Accelerated Stern-Brocot search. The checker below verifies its output
by determinants, independently of how the candidates were found. -/
def seek (K l h Q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f+1,a,b,c,d =>
    if K ≤ b+d then decide (a*Q < l*b ∧ h*d < Q*c ∧ c*b=a*d+1)
    else if h*(b+d) < Q*(a+c) then
      let k := (Q*c-h*d-1)/(h*b-Q*a)
      seek K l h Q f a b (c+k*a) (d+k*b)
    else
      let k := (l*b-Q*a-1)/(Q*c-l*d)
      seek K l h Q f (a+k*c) (b+k*d) c d

theorem seek_sound {K l h Q x y a b c d f : ℕ}
    (_hQ : 0 < Q) (hy : 0 < y)
    (hl : l*y ≤ Q*x) (hh : Q*x ≤ h*y)
    (ht : seek K l h Q f a b c d = true) : K ≤ y := by
  induction f generalizing a b c d with
  | zero => contradiction
  | succ f ih =>
    rw [seek] at ht
    split at ht
    · obtain ⟨hl',hu',hdet⟩ := of_decide_eq_true ht
      have hlo : a*y < x*b := by
        apply Nat.lt_of_mul_lt_mul_left (a:=Q)
        nlinarith only [Nat.mul_lt_mul_of_pos_right hl' hy,Nat.mul_le_mul_right b hl]
      have hhi : x*d < c*y := by
        apply Nat.lt_of_mul_lt_mul_left (a:=Q)
        nlinarith only [Nat.mul_lt_mul_of_pos_right hu' hy,Nat.mul_le_mul_right d hh]
      have h1 := Nat.mul_le_mul_right d (show a*y+1 ≤ x*b from hlo)
      have h2 := Nat.mul_le_mul_right b (show x*d+1 ≤ c*y from hhi)
      have h3 := congrArg (· * y) hdet
      nlinarith only [h1,h2,h3,‹K ≤ b+d›]
    split at ht <;> exact ih ht

/-- Follow *all* signed paths compatible with an interval of slopes.
A possible reset splits the interval. Its output is known exactly. -/
def travel (K R : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,y,l,h,Q => decide (0 < l ∧ Q*y ≤ (i+R-1)*l+Q) &&
                    seek K l h Q 400 0 1 1 0
  | f+1,i,y,l,h,Q =>
    if 6*Q < l then true else
    let g := Nat.gcd y i
    let reset := l*i ≤ Q*y ∧ Q*y ≤ h*i
    (if reset then travel K R f (i+1) (y/g) 0 0 1 else true) &&
    (if reset ∧ l=h then true else
     if g=1 then travel K R f (i+1) (y+i+R) (l+Q) (h+Q) Q
     else travel K R f (i+1) (y/g) l h (Q*g))

def check (R : ℕ) := travel (2^180) R 503 1 1 0 6 1 &&
  if R ≤ 15 then travel (2^180) R 503 1 (R+1) 0 6 1 else true

def batch (k : ℕ) : ℕ → Bool
  | 0 => check k
  | n+1 => check (k+(n+1)) && batch k n

theorem batch_each {k n : ℕ} (ht : batch k n = true) (R : ℕ) (hl : k ≤ R) (hu : R ≤ k+n) :
    check R = true := by
  induction n with
  | zero => rwa [show R=k by omega]
  | succ n ih =>
    rw [batch,Bool.and_eq_true] at ht
    by_cases h : R=k+(n+1)
    · rw [h];exact ht.1
    exact ih ht.2 (by omega)

theorem travel_correct {R T c w K : ℕ} (b : Lanes R T) (ht : 0 < T) (hc : b.M+c=T*w)
    {i y l h Q f : ℕ} (hi : 0 < i) (hq : 0 < Q) (hy : 0 < y)
    (hx : b.x (c+i)=w*b.s (c+i)+y)
    (hl : l*T ≤ Q*b.s (c+i)) (hh : Q*b.s (c+i) ≤ h*T)
    (hv : travel K R f i y l h Q = true) :
    Good K T R (b.M+(c+(i+f))) (b.x (c+(i+f))) (b.s (c+(i+f))) := by
  induction f generalizing i y l h Q with
  | zero =>
    simp only [travel,Bool.and_eq_true,decide_eq_true_eq] at hv
    have hs : 0 < b.s (c+i) := Nat.pos_of_ne_zero (by
      intro he;rw [he,mul_zero] at hl;have := Nat.mul_pos hv.1.1 ht;omega)
    refine ⟨hs,?_,?_⟩
    · rw [Nat.add_zero i]
      apply seek_sound (x:=num T (b.s (c+i))) hq (den_pos ht _) _ _ hv.2
      · apply Nat.le_of_mul_le_mul_right _ ht
        rw [Nat.mul_assoc Q,← eqn]
        nlinarith only [Nat.mul_le_mul_right (den T (b.s (c+i))) hl]
      · apply Nat.le_of_mul_le_mul_right _ ht
        rw [Nat.mul_assoc Q,← eqn]
        nlinarith only [Nat.mul_le_mul_right (den T (b.s (c+i))) hh]
    · have h1 := Nat.mul_le_mul_right T hv.1.2
      have h2 := Nat.mul_le_mul_left (i+R-1) hl
      have he : b.M+(c+(i+0))+R-1=T*w+(i+R-1) := by omega
      rw [he,add_zero,hx]
      apply Nat.le_of_mul_le_mul_left _ hq
      nlinarith only [h1,h2]
  | succ f ih =>
    rw [travel] at hv
    have hn : ¬ 6*Q < l := by
      intro he
      have he' := Nat.mul_lt_mul_of_pos_right he ht
      have hu := hl.trans (Nat.mul_le_mul_left Q (b.cap _))
      nlinarith only [he',hu]
    rw [if_neg hn] at hv
    simp only [Bool.and_eq_true] at hv
    have law := b.law (c+i)
    rw [← Nat.add_assoc b.M, hc, hx, Nat.add_assoc c i] at law
    rw [show i+(f+1)=i+1+f by omega]
    by_cases ha : T*y=b.s (c+i)*i
    · have hr : l*i ≤ Q*y ∧ Q*y ≤ h*i := by
        constructor
        · apply Nat.le_of_mul_le_mul_right _ ht
          nlinarith only [Nat.mul_le_mul_right i hl,congrArg (Q * ·) ha]
        · apply Nat.le_of_mul_le_mul_right _ ht
          nlinarith only [Nat.mul_le_mul_right i hh,congrArg (Q * ·) ha]
      have hv' := hv.1
      rw [if_pos hr] at hv'
      obtain ⟨he,hz⟩ := aligned_step ht hy ha law
      have hp := b.xpos (c+(i+1))
      rw [he] at hp
      apply ih (by omega) one_pos hp _ _ _ hv'
      · rw [hz,mul_zero,zero_add,he]
      · simp
      · simp [hz]
    · have hr : ¬ ((l*i ≤ Q*y ∧ Q*y ≤ h*i) ∧ l=h) := by
        rintro ⟨⟨h1,h2⟩,rfl⟩
        apply ha
        apply Nat.eq_of_mul_eq_mul_left hq
        have h3 := Nat.le_antisymm h1 h2
        have h4 := Nat.le_antisymm hl hh
        nlinarith only [congrArg (T * ·) h3,congrArg (· * i) h4]
      have hv' := hv.2
      rw [if_neg hr] at hv'
      rcases Origin.fixed_step (Nat.gcd_pos_of_pos_left i hy)
        (nonaligned (by omega) (b.xpos _) ha law) law with ⟨hg,he,hs⟩|⟨hg,he,hs⟩
      · rw [if_pos hg] at hv'
        apply ih (by omega) hq (by omega) he _ _ hv'
        · rw [hs,Nat.add_mul,Nat.mul_add];omega
        · rw [hs,Nat.add_mul,Nat.mul_add];omega
      · rw [if_neg (by omega : y.gcd i ≠ 1)] at hv'
        have hgp := Nat.gcd_pos_of_pos_left i hy
        apply ih (by omega) (Nat.mul_pos hq hgp)
          (Nat.div_pos (Nat.gcd_le_left i hy) hgp) he _ _ hv'
        · rw [Nat.mul_assoc,Nat.mul_comm (y.gcd i),hs];exact hl
        · rw [Nat.mul_assoc,Nat.mul_comm (y.gcd i),hs];exact hh

theorem huge_of_check {R T : ℕ} (b : Lanes R T) (ht : 0 < T) (hr : 4 ≤ R)
    (hc : check R=true) : 2^180 ≤ T := by
  let w := b.M+24+R+b.x 0
  let c := T*w-b.M
  have hw : w ≤ T*w := Nat.le_mul_of_pos_left _ ht
  have hbig : 24+R+b.x 0 ≤ c := by unfold c; unfold w at *;omega
  have hb : b.M+c=T*w := by unfold c;unfold w at *;omega
  obtain ⟨v,hv,hx⟩ := b.signed_first ht hr hbig hb
  rw [check,Bool.and_eq_true] at hc
  have hh : travel (2^180) R 503 1 v 0 6 1=true := by
    rcases hv with rfl|⟨hs,rfl⟩
    · exact hc.1
    · simpa only [if_pos hs] using hc.2
  have hp : 0 < v := by rcases hv with h|⟨_,h⟩ <;> omega
  have hg := travel_correct b ht hb one_pos one_pos hp hx (by simp) (by simpa using b.cap (c+1)) hh
  exact hg.2.1.trans (Nat.le_of_dvd ht den_dvd)

end A262922.Lower.Large

namespace A262922.Lower.Large

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert4_5 (R : ℕ) (hl : 4 ≤ R) (hu : R ≤ 5) : check R = true := by
  exact batch_each (by decide +kernel : batch 4 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert6_7 (R : ℕ) (hl : 6 ≤ R) (hu : R ≤ 7) : check R = true := by
  exact batch_each (by decide +kernel : batch 6 1 = true) R hl hu

theorem cert4_7 (R : ℕ) (hl : 4 ≤ R) (hu : R ≤ 7) : check R = true := by
  by_cases hx : R ≤ 5
  · exact cert4_5 R hl hx
  · exact cert6_7 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert8_9 (R : ℕ) (hl : 8 ≤ R) (hu : R ≤ 9) : check R = true := by
  exact batch_each (by decide +kernel : batch 8 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert10_11 (R : ℕ) (hl : 10 ≤ R) (hu : R ≤ 11) : check R = true := by
  exact batch_each (by decide +kernel : batch 10 1 = true) R hl hu

theorem cert8_11 (R : ℕ) (hl : 8 ≤ R) (hu : R ≤ 11) : check R = true := by
  by_cases hx : R ≤ 9
  · exact cert8_9 R hl hx
  · exact cert10_11 R (by omega) hu

theorem cert4_11 (R : ℕ) (hl : 4 ≤ R) (hu : R ≤ 11) : check R = true := by
  by_cases hx : R ≤ 7
  · exact cert4_7 R hl hx
  · exact cert8_11 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert12_13 (R : ℕ) (hl : 12 ≤ R) (hu : R ≤ 13) : check R = true := by
  exact batch_each (by decide +kernel : batch 12 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert14_15 (R : ℕ) (hl : 14 ≤ R) (hu : R ≤ 15) : check R = true := by
  exact batch_each (by decide +kernel : batch 14 1 = true) R hl hu

theorem cert12_15 (R : ℕ) (hl : 12 ≤ R) (hu : R ≤ 15) : check R = true := by
  by_cases hx : R ≤ 13
  · exact cert12_13 R hl hx
  · exact cert14_15 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert16_17 (R : ℕ) (hl : 16 ≤ R) (hu : R ≤ 17) : check R = true := by
  exact batch_each (by decide +kernel : batch 16 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert18_19 (R : ℕ) (hl : 18 ≤ R) (hu : R ≤ 19) : check R = true := by
  exact batch_each (by decide +kernel : batch 18 1 = true) R hl hu

theorem cert16_19 (R : ℕ) (hl : 16 ≤ R) (hu : R ≤ 19) : check R = true := by
  by_cases hx : R ≤ 17
  · exact cert16_17 R hl hx
  · exact cert18_19 R (by omega) hu

theorem cert12_19 (R : ℕ) (hl : 12 ≤ R) (hu : R ≤ 19) : check R = true := by
  by_cases hx : R ≤ 15
  · exact cert12_15 R hl hx
  · exact cert16_19 R (by omega) hu

theorem cert4_19 (R : ℕ) (hl : 4 ≤ R) (hu : R ≤ 19) : check R = true := by
  by_cases hx : R ≤ 11
  · exact cert4_11 R hl hx
  · exact cert12_19 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert20_21 (R : ℕ) (hl : 20 ≤ R) (hu : R ≤ 21) : check R = true := by
  exact batch_each (by decide +kernel : batch 20 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert22_23 (R : ℕ) (hl : 22 ≤ R) (hu : R ≤ 23) : check R = true := by
  exact batch_each (by decide +kernel : batch 22 1 = true) R hl hu

theorem cert20_23 (R : ℕ) (hl : 20 ≤ R) (hu : R ≤ 23) : check R = true := by
  by_cases hx : R ≤ 21
  · exact cert20_21 R hl hx
  · exact cert22_23 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert24_25 (R : ℕ) (hl : 24 ≤ R) (hu : R ≤ 25) : check R = true := by
  exact batch_each (by decide +kernel : batch 24 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert26_27 (R : ℕ) (hl : 26 ≤ R) (hu : R ≤ 27) : check R = true := by
  exact batch_each (by decide +kernel : batch 26 1 = true) R hl hu

theorem cert24_27 (R : ℕ) (hl : 24 ≤ R) (hu : R ≤ 27) : check R = true := by
  by_cases hx : R ≤ 25
  · exact cert24_25 R hl hx
  · exact cert26_27 R (by omega) hu

theorem cert20_27 (R : ℕ) (hl : 20 ≤ R) (hu : R ≤ 27) : check R = true := by
  by_cases hx : R ≤ 23
  · exact cert20_23 R hl hx
  · exact cert24_27 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert28_29 (R : ℕ) (hl : 28 ≤ R) (hu : R ≤ 29) : check R = true := by
  exact batch_each (by decide +kernel : batch 28 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert30_31 (R : ℕ) (hl : 30 ≤ R) (hu : R ≤ 31) : check R = true := by
  exact batch_each (by decide +kernel : batch 30 1 = true) R hl hu

theorem cert28_31 (R : ℕ) (hl : 28 ≤ R) (hu : R ≤ 31) : check R = true := by
  by_cases hx : R ≤ 29
  · exact cert28_29 R hl hx
  · exact cert30_31 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert32_34 (R : ℕ) (hl : 32 ≤ R) (hu : R ≤ 34) : check R = true := by
  exact batch_each (by decide +kernel : batch 32 2 = true) R hl hu

theorem cert28_34 (R : ℕ) (hl : 28 ≤ R) (hu : R ≤ 34) : check R = true := by
  by_cases hx : R ≤ 31
  · exact cert28_31 R hl hx
  · exact cert32_34 R (by omega) hu

theorem cert20_34 (R : ℕ) (hl : 20 ≤ R) (hu : R ≤ 34) : check R = true := by
  by_cases hx : R ≤ 27
  · exact cert20_27 R hl hx
  · exact cert28_34 R (by omega) hu

theorem cert4_34 (R : ℕ) (hl : 4 ≤ R) (hu : R ≤ 34) : check R = true := by
  by_cases hx : R ≤ 19
  · exact cert4_19 R hl hx
  · exact cert20_34 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert35_36 (R : ℕ) (hl : 35 ≤ R) (hu : R ≤ 36) : check R = true := by
  exact batch_each (by decide +kernel : batch 35 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert37_38 (R : ℕ) (hl : 37 ≤ R) (hu : R ≤ 38) : check R = true := by
  exact batch_each (by decide +kernel : batch 37 1 = true) R hl hu

theorem cert35_38 (R : ℕ) (hl : 35 ≤ R) (hu : R ≤ 38) : check R = true := by
  by_cases hx : R ≤ 36
  · exact cert35_36 R hl hx
  · exact cert37_38 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert39_40 (R : ℕ) (hl : 39 ≤ R) (hu : R ≤ 40) : check R = true := by
  exact batch_each (by decide +kernel : batch 39 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert41_42 (R : ℕ) (hl : 41 ≤ R) (hu : R ≤ 42) : check R = true := by
  exact batch_each (by decide +kernel : batch 41 1 = true) R hl hu

theorem cert39_42 (R : ℕ) (hl : 39 ≤ R) (hu : R ≤ 42) : check R = true := by
  by_cases hx : R ≤ 40
  · exact cert39_40 R hl hx
  · exact cert41_42 R (by omega) hu

theorem cert35_42 (R : ℕ) (hl : 35 ≤ R) (hu : R ≤ 42) : check R = true := by
  by_cases hx : R ≤ 38
  · exact cert35_38 R hl hx
  · exact cert39_42 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert43_44 (R : ℕ) (hl : 43 ≤ R) (hu : R ≤ 44) : check R = true := by
  exact batch_each (by decide +kernel : batch 43 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert45_46 (R : ℕ) (hl : 45 ≤ R) (hu : R ≤ 46) : check R = true := by
  exact batch_each (by decide +kernel : batch 45 1 = true) R hl hu

theorem cert43_46 (R : ℕ) (hl : 43 ≤ R) (hu : R ≤ 46) : check R = true := by
  by_cases hx : R ≤ 44
  · exact cert43_44 R hl hx
  · exact cert45_46 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert47_49 (R : ℕ) (hl : 47 ≤ R) (hu : R ≤ 49) : check R = true := by
  exact batch_each (by decide +kernel : batch 47 2 = true) R hl hu

theorem cert43_49 (R : ℕ) (hl : 43 ≤ R) (hu : R ≤ 49) : check R = true := by
  by_cases hx : R ≤ 46
  · exact cert43_46 R hl hx
  · exact cert47_49 R (by omega) hu

theorem cert35_49 (R : ℕ) (hl : 35 ≤ R) (hu : R ≤ 49) : check R = true := by
  by_cases hx : R ≤ 42
  · exact cert35_42 R hl hx
  · exact cert43_49 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert50_51 (R : ℕ) (hl : 50 ≤ R) (hu : R ≤ 51) : check R = true := by
  exact batch_each (by decide +kernel : batch 50 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert52_53 (R : ℕ) (hl : 52 ≤ R) (hu : R ≤ 53) : check R = true := by
  exact batch_each (by decide +kernel : batch 52 1 = true) R hl hu

theorem cert50_53 (R : ℕ) (hl : 50 ≤ R) (hu : R ≤ 53) : check R = true := by
  by_cases hx : R ≤ 51
  · exact cert50_51 R hl hx
  · exact cert52_53 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert54_55 (R : ℕ) (hl : 54 ≤ R) (hu : R ≤ 55) : check R = true := by
  exact batch_each (by decide +kernel : batch 54 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert56_57 (R : ℕ) (hl : 56 ≤ R) (hu : R ≤ 57) : check R = true := by
  exact batch_each (by decide +kernel : batch 56 1 = true) R hl hu

theorem cert54_57 (R : ℕ) (hl : 54 ≤ R) (hu : R ≤ 57) : check R = true := by
  by_cases hx : R ≤ 55
  · exact cert54_55 R hl hx
  · exact cert56_57 R (by omega) hu

theorem cert50_57 (R : ℕ) (hl : 50 ≤ R) (hu : R ≤ 57) : check R = true := by
  by_cases hx : R ≤ 53
  · exact cert50_53 R hl hx
  · exact cert54_57 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert58_59 (R : ℕ) (hl : 58 ≤ R) (hu : R ≤ 59) : check R = true := by
  exact batch_each (by decide +kernel : batch 58 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert60_61 (R : ℕ) (hl : 60 ≤ R) (hu : R ≤ 61) : check R = true := by
  exact batch_each (by decide +kernel : batch 60 1 = true) R hl hu

theorem cert58_61 (R : ℕ) (hl : 58 ≤ R) (hu : R ≤ 61) : check R = true := by
  by_cases hx : R ≤ 59
  · exact cert58_59 R hl hx
  · exact cert60_61 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert62_64 (R : ℕ) (hl : 62 ≤ R) (hu : R ≤ 64) : check R = true := by
  exact batch_each (by decide +kernel : batch 62 2 = true) R hl hu

theorem cert58_64 (R : ℕ) (hl : 58 ≤ R) (hu : R ≤ 64) : check R = true := by
  by_cases hx : R ≤ 61
  · exact cert58_61 R hl hx
  · exact cert62_64 R (by omega) hu

theorem cert50_64 (R : ℕ) (hl : 50 ≤ R) (hu : R ≤ 64) : check R = true := by
  by_cases hx : R ≤ 57
  · exact cert50_57 R hl hx
  · exact cert58_64 R (by omega) hu

theorem cert35_64 (R : ℕ) (hl : 35 ≤ R) (hu : R ≤ 64) : check R = true := by
  by_cases hx : R ≤ 49
  · exact cert35_49 R hl hx
  · exact cert50_64 R (by omega) hu

theorem cert4_64 (R : ℕ) (hl : 4 ≤ R) (hu : R ≤ 64) : check R = true := by
  by_cases hx : R ≤ 34
  · exact cert4_34 R hl hx
  · exact cert35_64 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert65_66 (R : ℕ) (hl : 65 ≤ R) (hu : R ≤ 66) : check R = true := by
  exact batch_each (by decide +kernel : batch 65 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert67_68 (R : ℕ) (hl : 67 ≤ R) (hu : R ≤ 68) : check R = true := by
  exact batch_each (by decide +kernel : batch 67 1 = true) R hl hu

theorem cert65_68 (R : ℕ) (hl : 65 ≤ R) (hu : R ≤ 68) : check R = true := by
  by_cases hx : R ≤ 66
  · exact cert65_66 R hl hx
  · exact cert67_68 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert69_70 (R : ℕ) (hl : 69 ≤ R) (hu : R ≤ 70) : check R = true := by
  exact batch_each (by decide +kernel : batch 69 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert71_72 (R : ℕ) (hl : 71 ≤ R) (hu : R ≤ 72) : check R = true := by
  exact batch_each (by decide +kernel : batch 71 1 = true) R hl hu

theorem cert69_72 (R : ℕ) (hl : 69 ≤ R) (hu : R ≤ 72) : check R = true := by
  by_cases hx : R ≤ 70
  · exact cert69_70 R hl hx
  · exact cert71_72 R (by omega) hu

theorem cert65_72 (R : ℕ) (hl : 65 ≤ R) (hu : R ≤ 72) : check R = true := by
  by_cases hx : R ≤ 68
  · exact cert65_68 R hl hx
  · exact cert69_72 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert73_74 (R : ℕ) (hl : 73 ≤ R) (hu : R ≤ 74) : check R = true := by
  exact batch_each (by decide +kernel : batch 73 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert75_76 (R : ℕ) (hl : 75 ≤ R) (hu : R ≤ 76) : check R = true := by
  exact batch_each (by decide +kernel : batch 75 1 = true) R hl hu

theorem cert73_76 (R : ℕ) (hl : 73 ≤ R) (hu : R ≤ 76) : check R = true := by
  by_cases hx : R ≤ 74
  · exact cert73_74 R hl hx
  · exact cert75_76 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert77_78 (R : ℕ) (hl : 77 ≤ R) (hu : R ≤ 78) : check R = true := by
  exact batch_each (by decide +kernel : batch 77 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert79_80 (R : ℕ) (hl : 79 ≤ R) (hu : R ≤ 80) : check R = true := by
  exact batch_each (by decide +kernel : batch 79 1 = true) R hl hu

theorem cert77_80 (R : ℕ) (hl : 77 ≤ R) (hu : R ≤ 80) : check R = true := by
  by_cases hx : R ≤ 78
  · exact cert77_78 R hl hx
  · exact cert79_80 R (by omega) hu

theorem cert73_80 (R : ℕ) (hl : 73 ≤ R) (hu : R ≤ 80) : check R = true := by
  by_cases hx : R ≤ 76
  · exact cert73_76 R hl hx
  · exact cert77_80 R (by omega) hu

theorem cert65_80 (R : ℕ) (hl : 65 ≤ R) (hu : R ≤ 80) : check R = true := by
  by_cases hx : R ≤ 72
  · exact cert65_72 R hl hx
  · exact cert73_80 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert81_82 (R : ℕ) (hl : 81 ≤ R) (hu : R ≤ 82) : check R = true := by
  exact batch_each (by decide +kernel : batch 81 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert83_84 (R : ℕ) (hl : 83 ≤ R) (hu : R ≤ 84) : check R = true := by
  exact batch_each (by decide +kernel : batch 83 1 = true) R hl hu

theorem cert81_84 (R : ℕ) (hl : 81 ≤ R) (hu : R ≤ 84) : check R = true := by
  by_cases hx : R ≤ 82
  · exact cert81_82 R hl hx
  · exact cert83_84 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert85_86 (R : ℕ) (hl : 85 ≤ R) (hu : R ≤ 86) : check R = true := by
  exact batch_each (by decide +kernel : batch 85 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert87_88 (R : ℕ) (hl : 87 ≤ R) (hu : R ≤ 88) : check R = true := by
  exact batch_each (by decide +kernel : batch 87 1 = true) R hl hu

theorem cert85_88 (R : ℕ) (hl : 85 ≤ R) (hu : R ≤ 88) : check R = true := by
  by_cases hx : R ≤ 86
  · exact cert85_86 R hl hx
  · exact cert87_88 R (by omega) hu

theorem cert81_88 (R : ℕ) (hl : 81 ≤ R) (hu : R ≤ 88) : check R = true := by
  by_cases hx : R ≤ 84
  · exact cert81_84 R hl hx
  · exact cert85_88 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert89_90 (R : ℕ) (hl : 89 ≤ R) (hu : R ≤ 90) : check R = true := by
  exact batch_each (by decide +kernel : batch 89 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert91_92 (R : ℕ) (hl : 91 ≤ R) (hu : R ≤ 92) : check R = true := by
  exact batch_each (by decide +kernel : batch 91 1 = true) R hl hu

theorem cert89_92 (R : ℕ) (hl : 89 ≤ R) (hu : R ≤ 92) : check R = true := by
  by_cases hx : R ≤ 90
  · exact cert89_90 R hl hx
  · exact cert91_92 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert93_95 (R : ℕ) (hl : 93 ≤ R) (hu : R ≤ 95) : check R = true := by
  exact batch_each (by decide +kernel : batch 93 2 = true) R hl hu

theorem cert89_95 (R : ℕ) (hl : 89 ≤ R) (hu : R ≤ 95) : check R = true := by
  by_cases hx : R ≤ 92
  · exact cert89_92 R hl hx
  · exact cert93_95 R (by omega) hu

theorem cert81_95 (R : ℕ) (hl : 81 ≤ R) (hu : R ≤ 95) : check R = true := by
  by_cases hx : R ≤ 88
  · exact cert81_88 R hl hx
  · exact cert89_95 R (by omega) hu

theorem cert65_95 (R : ℕ) (hl : 65 ≤ R) (hu : R ≤ 95) : check R = true := by
  by_cases hx : R ≤ 80
  · exact cert65_80 R hl hx
  · exact cert81_95 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert96_97 (R : ℕ) (hl : 96 ≤ R) (hu : R ≤ 97) : check R = true := by
  exact batch_each (by decide +kernel : batch 96 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert98_99 (R : ℕ) (hl : 98 ≤ R) (hu : R ≤ 99) : check R = true := by
  exact batch_each (by decide +kernel : batch 98 1 = true) R hl hu

theorem cert96_99 (R : ℕ) (hl : 96 ≤ R) (hu : R ≤ 99) : check R = true := by
  by_cases hx : R ≤ 97
  · exact cert96_97 R hl hx
  · exact cert98_99 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert100_101 (R : ℕ) (hl : 100 ≤ R) (hu : R ≤ 101) : check R = true := by
  exact batch_each (by decide +kernel : batch 100 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert102_103 (R : ℕ) (hl : 102 ≤ R) (hu : R ≤ 103) : check R = true := by
  exact batch_each (by decide +kernel : batch 102 1 = true) R hl hu

theorem cert100_103 (R : ℕ) (hl : 100 ≤ R) (hu : R ≤ 103) : check R = true := by
  by_cases hx : R ≤ 101
  · exact cert100_101 R hl hx
  · exact cert102_103 R (by omega) hu

theorem cert96_103 (R : ℕ) (hl : 96 ≤ R) (hu : R ≤ 103) : check R = true := by
  by_cases hx : R ≤ 99
  · exact cert96_99 R hl hx
  · exact cert100_103 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert104_105 (R : ℕ) (hl : 104 ≤ R) (hu : R ≤ 105) : check R = true := by
  exact batch_each (by decide +kernel : batch 104 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert106_107 (R : ℕ) (hl : 106 ≤ R) (hu : R ≤ 107) : check R = true := by
  exact batch_each (by decide +kernel : batch 106 1 = true) R hl hu

theorem cert104_107 (R : ℕ) (hl : 104 ≤ R) (hu : R ≤ 107) : check R = true := by
  by_cases hx : R ≤ 105
  · exact cert104_105 R hl hx
  · exact cert106_107 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert108_110 (R : ℕ) (hl : 108 ≤ R) (hu : R ≤ 110) : check R = true := by
  exact batch_each (by decide +kernel : batch 108 2 = true) R hl hu

theorem cert104_110 (R : ℕ) (hl : 104 ≤ R) (hu : R ≤ 110) : check R = true := by
  by_cases hx : R ≤ 107
  · exact cert104_107 R hl hx
  · exact cert108_110 R (by omega) hu

theorem cert96_110 (R : ℕ) (hl : 96 ≤ R) (hu : R ≤ 110) : check R = true := by
  by_cases hx : R ≤ 103
  · exact cert96_103 R hl hx
  · exact cert104_110 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert111_112 (R : ℕ) (hl : 111 ≤ R) (hu : R ≤ 112) : check R = true := by
  exact batch_each (by decide +kernel : batch 111 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert113_114 (R : ℕ) (hl : 113 ≤ R) (hu : R ≤ 114) : check R = true := by
  exact batch_each (by decide +kernel : batch 113 1 = true) R hl hu

theorem cert111_114 (R : ℕ) (hl : 111 ≤ R) (hu : R ≤ 114) : check R = true := by
  by_cases hx : R ≤ 112
  · exact cert111_112 R hl hx
  · exact cert113_114 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert115_116 (R : ℕ) (hl : 115 ≤ R) (hu : R ≤ 116) : check R = true := by
  exact batch_each (by decide +kernel : batch 115 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert117_118 (R : ℕ) (hl : 117 ≤ R) (hu : R ≤ 118) : check R = true := by
  exact batch_each (by decide +kernel : batch 117 1 = true) R hl hu

theorem cert115_118 (R : ℕ) (hl : 115 ≤ R) (hu : R ≤ 118) : check R = true := by
  by_cases hx : R ≤ 116
  · exact cert115_116 R hl hx
  · exact cert117_118 R (by omega) hu

theorem cert111_118 (R : ℕ) (hl : 111 ≤ R) (hu : R ≤ 118) : check R = true := by
  by_cases hx : R ≤ 114
  · exact cert111_114 R hl hx
  · exact cert115_118 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert119_120 (R : ℕ) (hl : 119 ≤ R) (hu : R ≤ 120) : check R = true := by
  exact batch_each (by decide +kernel : batch 119 1 = true) R hl hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert121_122 (R : ℕ) (hl : 121 ≤ R) (hu : R ≤ 122) : check R = true := by
  exact batch_each (by decide +kernel : batch 121 1 = true) R hl hu

theorem cert119_122 (R : ℕ) (hl : 119 ≤ R) (hu : R ≤ 122) : check R = true := by
  by_cases hx : R ≤ 120
  · exact cert119_120 R hl hx
  · exact cert121_122 R (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem cert123_125 (R : ℕ) (hl : 123 ≤ R) (hu : R ≤ 125) : check R = true := by
  exact batch_each (by decide +kernel : batch 123 2 = true) R hl hu

theorem cert119_125 (R : ℕ) (hl : 119 ≤ R) (hu : R ≤ 125) : check R = true := by
  by_cases hx : R ≤ 122
  · exact cert119_122 R hl hx
  · exact cert123_125 R (by omega) hu

theorem cert111_125 (R : ℕ) (hl : 111 ≤ R) (hu : R ≤ 125) : check R = true := by
  by_cases hx : R ≤ 118
  · exact cert111_118 R hl hx
  · exact cert119_125 R (by omega) hu

theorem cert96_125 (R : ℕ) (hl : 96 ≤ R) (hu : R ≤ 125) : check R = true := by
  by_cases hx : R ≤ 110
  · exact cert96_110 R hl hx
  · exact cert111_125 R (by omega) hu

theorem cert65_125 (R : ℕ) (hl : 65 ≤ R) (hu : R ≤ 125) : check R = true := by
  by_cases hx : R ≤ 95
  · exact cert65_95 R hl hx
  · exact cert96_125 R (by omega) hu

theorem cert4_125 (R : ℕ) (hl : 4 ≤ R) (hu : R ≤ 125) : check R = true := by
  by_cases hx : R ≤ 64
  · exact cert4_64 R hl hx
  · exact cert65_125 R (by omega) hu

end A262922.Lower.Large

open OMA.S_oeis_a262922
open OMA.R_oeis_a262922_R1_H2_R1
namespace A262922.Lower
open Blocks

theorem projected_pos {R T c w : ℕ} (b : Lanes R T) (ht : 0 < T) (hc : b.M+c=T*w)
    (h : w*b.s (c+1) < b.x (c+1)) (i : ℕ) (hi : 1 ≤ i) :
    w*b.s (c+i) < b.x (c+i) := by
  induction i, hi using Nat.le_induction with
  | base => exact h
  | succ i hi ih =>
    obtain ⟨v,hv,hx⟩ : ∃ v, 0 < v ∧ b.x (c+i)=w*b.s (c+i)+v :=
      ⟨_,Nat.sub_pos_of_lt ih,(Nat.add_sub_of_le ih.le).symm⟩
    have law := b.law (c+i)
    rw [← Nat.add_assoc b.M,hc,hx,Nat.add_assoc c i] at law
    by_cases he : T*v=b.s (c+i)*i
    · rw [(Finite.aligned_step ht hv he law).2,mul_zero]
      exact b.xpos _
    rcases Origin.fixed_step (Nat.gcd_pos_of_pos_left i hv)
        (Finite.nonaligned (by omega) (b.xpos _) he law) law with ⟨_,eq,_⟩ | ⟨_,eq,_⟩
    · rw [eq]; omega
    · rw [eq]
      exact Nat.lt_add_of_pos_right (Nat.div_pos (Nat.gcd_le_left i hv)
        (Nat.gcd_pos_of_pos_left i hv))

theorem start_block {R T : ℕ} (b : Lanes R T) (hr : 4 ≤ R) (ht : 0 < T) :
    ∃ c w L y : ℕ, b.M+c = T*w ∧ 0 < L ∧ 0 < y ∧
      let s := b.s (c+L)
      let D := T / Nat.gcd T s
      b.x (c+L) = w*s+y ∧
      4*L < D ∧ 100 ≤ D ∧ R ≤ D+7 ∧
      T*y ≤ (L+R)*s+T ∧ (L+R)*s < T*y+6*s+6*T ∧
      ((L=1 ∧ y=1 ∧ 126 ≤ R ∧ (R-7)*s < T ∧ T ≤ (R+12)*s) ∨
       (L=504 ∧ R ≤ 125 ∧ 2^180 ≤ D)) := by
  let w := b.M+24+R+b.x 0
  let c := T*w-b.M
  have hw : w ≤ T*w := Nat.le_mul_of_pos_left _ ht
  have hbig : 24+R+b.x 0 ≤ c := by unfold c; unfold w at *;omega
  have hb : b.M+c=T*w := by unfold c; unfold w at *;omega
  have lower (a L y : ℕ) (ha : b.M+c=T*a) (hy : b.x (c+L)=a*b.s (c+L)+y) :
      (L+R)*b.s (c+L) < T*y+6*b.s (c+L)+6*T := by
    have hl := b.lower ht (c+L)
    unfold Bound at hl
    rw [hy,← Nat.add_assoc b.M c L,ha] at hl
    nlinarith only [hl]
  by_cases h : 126 ≤ R
  · obtain ⟨_,_,_,_,hp,hs,hupper,a,ha,hy⟩ := b.center ht (by omega) (by omega) ⟨w,hb⟩
    have hd : R-7 < T / T.gcd (b.s (c+1)) := by
      have hcomp : (R-7)*T.gcd (b.s (c+1)) <
          T / T.gcd (b.s (c+1)) * T.gcd (b.s (c+1)) := by
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
        exact (Nat.mul_le_mul_left _ (Nat.gcd_le_right T hp)).trans_lt hs
      exact Nat.lt_of_mul_lt_mul_right hcomp
    refine ⟨c,a,1,1,ha,by decide,by decide,hy,by omega,by omega,by omega,?_,lower a 1 1 ha hy,Or.inl ⟨rfl,rfl,h,hs,hupper⟩⟩
    simp
  obtain ⟨v,hv,hx⟩ := b.signed_first ht hr hbig hb
  have hc := Large.cert4_125 R hr (by omega)
  rw [Large.check,Bool.and_eq_true] at hc
  have hh : Large.travel (2^180) R 503 1 v 0 6 1=true := by
    rcases hv with rfl|⟨hs,rfl⟩
    · exact hc.1
    · simpa only [if_pos hs] using hc.2
  have hp : 0 < v := by rcases hv with h|⟨_,h⟩ <;> omega
  have hg := Large.travel_correct b ht hb one_pos one_pos hp hx (by simp)
    (by simpa using b.cap (c+1)) hh
  have hit := projected_pos b ht hb (by omega) 504 (by decide)
  let y := b.x (c+504)-w*b.s (c+504)
  have hy : b.x (c+504) = w*b.s (c+504)+y := (Nat.add_sub_of_le hit.le).symm
  have hd : 2^180 ≤ T / T.gcd (b.s (c+504)) := hg.2.1
  have hu : T*b.x (c+504) ≤ (b.M+(c+504)+R-1)*b.s (c+504)+T := hg.2.2
  refine ⟨c,w,504,y,hb,by decide,Nat.sub_pos_of_lt hit,hy,by omega,by omega,by omega,?_,
    lower w 504 y hb hy,Or.inr ⟨rfl,by omega,hd⟩⟩
  have hu' := hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.sub_le (b.M+(c+504)+R) 1)) _)
  rw [hy,← Nat.add_assoc b.M c 504,hb] at hu'
  nlinarith only [hu']

end A262922.Lower
open A262922.Lower
theorem OMA.solution : OMA.R_oeis_a262922_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro R u T N d hR hu ht hper haff hres
  obtain ⟨x,hp,hz,he⟩ := hres
  have hd (i k : ℕ) : d (i+k*T)=d i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul k T,← Nat.add_assoc,hper,ih]
  have ha (i k : ℕ) :
      sequence R u (N+i+k*T)=sequence R u (N+i)+k*(d i).val := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc, Nat.add_assoc N i,haff,hd,← Nat.add_assoc,ih]
      ring
  have law (i : ℕ) : Law T R (N+i+2) (sequence R u (N+i)) (d i).val
      (sequence R u (N+(i+1))) (d (i+1)).val := by
    intro k
    rw [← ha (i+1) k,show N+(i+1)+k*T=N+i+k*T+1 by omega,OMA.S_oeis_a262922.sequence,
       ha i k,show N+i+k*T+2=N+i+2+k*T by omega]
  let b : Lanes R T := ⟨N+(x+1)+2,fun j => sequence R u (N+(x+1+j)),fun j => (d (x+1+j)).val,
    by omega,fun _ => positive hu _ _,fun _ => Nat.le_of_lt_succ (d _).isLt,hz,by
      intro j
      rw [show N+(x+1)+2+j=N+(x+1+j)+2 by omega]
      simpa only [← Nat.add_assoc] using law (x+1+j)⟩
  obtain ⟨c,w,L,y,hb,hL,hy,hs⟩ := start_block b hR ht
  refine ⟨x+1+c,w,L,y,?_,hL,hy,?_⟩
  · change N+(x+1)+2+c = T*w at hb
    omega
  · simpa only [b, Nat.add_assoc] using hs
