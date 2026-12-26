import OMAReductions.R_arxiv_2606_30287_R2_H2_R12

section

open Finset

noncomputable def bmass (n k : ℕ) (p : ℝ) : ℝ := p^k*(1-p)^(n-k)*n.choose k

noncomputable def bcdf (n k : ℕ) (p : ℝ) : ℝ := ∑ j ∈ range k, bmass n j p

theorem bcdf_succ (n k : ℕ) (p : ℝ) : bcdf n (k+1) p = bcdf n k p + bmass n k p :=
  sum_range_succ _ _

theorem bmass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) : 0 ≤ bmass n k p := by
  unfold bmass; positivity

theorem bmass_step (n k : ℕ) (p : ℝ) :
    bmass (n+1) (k+1) p = (1-p)*bmass n (k+1) p + p*bmass n k p := by
  rcases lt_or_ge k n with hk | hk
  · rw [bmass, bmass, bmass, Nat.choose_succ_succ, Nat.add_sub_add_right,
      show n-k=n-(k+1)+1 by omega]
    push_cast; ring
  · simp [bmass, Nat.choose_succ_succ, Nat.choose_eq_zero_of_lt (by omega : n < k+1),
      show n-k=0 by omega]
    ring

theorem bcdf_step (n k : ℕ) (p : ℝ) :
    bcdf (n+1) (k+1) p = (1-p)*bcdf n (k+1) p + p*bcdf n k p := by
  induction k with
  | zero => simp [bcdf, bmass, pow_succ]; ring
  | succ k ih => rw [bcdf_succ, ih, bmass_step]; simp only [bcdf_succ]; ring

theorem bmass_ratio (n k : ℕ) (hk : k < n) (p : ℝ) :
    (k+1)*(1-p)*bmass n (k+1) p = (n-k)*p*bmass n k p := by
  have hr : (n.choose (k+1)*(k+1):ℝ) = n.choose k*(n-k) := by
    rw [← Nat.cast_sub hk.le]; exact_mod_cast Nat.choose_succ_right_eq n k
  rw [bmass, bmass, show n-k=n-(k+1)+1 by omega]
  linear_combination p^(k+1)*(1-p)^(n-(k+1)+1)*hr

theorem pair_coefficient {N u v p : ℝ} (hN : 0 ≤ N) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 ≤ p) (hp2 : p ≤ 1/2) (hmean : u+v ≤ 2*N*p) :
    u*v*(1-p)^2 ≤ (N-u)*(N-v)*p^2 := by
  have hp' : 0 ≤ 1-2*p := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hmean) (show 0 ≤ 2*N*p+(1-2*p)*(u+v) by positivity),
    mul_nonneg hp' (sq_nonneg (v-u))]

theorem bmass_reflect (n a d : ℕ) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1/2)
    (hbound : a+d ≤ n) (hmean : (2*a+d+1:ℕ) ≤ 2*(n+1:ℝ)*p) :
    bmass n a p ≤ bmass n (a+d) p := by
  have hq : 0 < 1-p := by linarith
  induction d using Nat.twoStepInduction generalizing a with
  | zero => simp
  | one =>
    push_cast at hmean
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (a+1)*(1-p))
    linarith [bmass_ratio n a (by omega) p,
      mul_le_mul_of_nonneg_right hmean (bmass_nonneg hp.le (by linarith) n a)]
  | more d ih _ =>
    rw [show a+(d+2)=a+1+d+1 by omega]
    have ha : (a:ℝ) < n := Nat.cast_lt.2 (by omega)
    have hr := bmass_ratio n (a+1+d) (by omega) p
    push_cast at hmean hr
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (n-a)*p*((a+1+d+1)*(1-p)))
    linear_combination -((a+1+d+1)*(1-p))*bmass_ratio n a (by omega) p
      + (a+1+d+1)*(1-p)*(a+1)*(1-p)*ih (a+1) (by omega) (by push_cast; linarith)
      + mul_le_mul_of_nonneg_right (pair_coefficient (N := n+1) (u := a+1) (v := a+1+d+1)
        (by positivity) (by positivity) (by positivity) hp.le hp2 (by linarith))
        (bmass_nonneg hp.le (by linarith) n (a+1+d))
      - (n-a)*p*hr

theorem bcdf_pair (n k j : ℕ) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1/2)
    (hmean : (k+j:ℕ) ≤ 2*(n+1:ℝ)*p) : bcdf n k p+bcdf n j p ≤ 1 := by
  wlog hkj : k ≤ j generalizing k j
  · linarith [this j k (by rwa [add_comm]) (by omega)]
  have hkn : k+j ≤ n+1 := by
    have := mul_le_mul_of_nonneg_left hp2 (show (0:ℝ) ≤ 2*(n+1) by positivity)
    exact_mod_cast (by linarith : ((k+j:ℕ):ℝ) ≤ n+1)
  have ht : bcdf n (j+k) p ≤ 1 := by
    calc _ ≤ bcdf n (n+1) p := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          fun i _ _ => bmass_nonneg hp.le (by linarith) n i
      _ = 1 := by simp [bcdf, bmass, ← add_pow]
  have : bcdf n k p ≤ ∑ i ∈ range k, bmass n (j+i) p := by
    rw [← sum_range_reflect, bcdf]
    gcongr with i hi
    rw [mem_range] at hi
    rw [show j+(k-1-i) = i+(j+(k-1-i)-i) by omega]
    exact bmass_reflect n i _ hp hp2 (by omega) (by convert! hmean using 1; congr 1; omega)
  simp only [bcdf, sum_range_add] at *
  linarith

noncomputable def bexp (n : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, (∏ i, if x i then p else 1-p)*f x

def bcount {n : ℕ} (x : Fin n → Bool) : ℕ := ∑ i, if x i then 1 else 0

theorem bcount_cons {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    bcount (Fin.cons b x) = (if b then 1 else 0) + bcount x := by
  simp only [bcount, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem bexp_split {n : ℕ} (i : Fin (n+1)) (p : ℝ) (f : (Fin (n+1) → Bool) → ℝ) :
    bexp (n+1) p f = (1-p)*bexp n p (fun x => f (i.insertNth false x)) +
      p*bexp n p (fun x => f (i.insertNth true x)) := by
  unfold bexp
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Bool) i)]
  simp only [Fintype.sum_prod_type, Fin.insertNthEquiv_apply, Fin.prod_univ_succAbove _ i,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fintype.sum_bool, mul_sum, mul_assoc,
    Bool.false_eq_true, if_false, if_true, add_comm]
  rfl

theorem bexp_one (n : ℕ) (p : ℝ) : bexp n p (fun _ => 1) = 1 := by
  induction n with
  | zero => simp [bexp]
  | succ n ih => rw [bexp_split 0, ih]; ring

theorem bcdf_eq (n k : ℕ) (p : ℝ) :
    bcdf n k p = bexp n p (fun x => if bcount x < k then 1 else 0) := by
  induction n generalizing k with
  | zero => cases k <;> simp [bcdf, bmass, sum_range_succ', bexp, bcount]
  | succ n ih =>
    cases k
    · simp [bcdf, bexp]
    rw [bcdf_step, ih, ih, bexp_split 0]
    simp [bcount_cons, Nat.add_comm]

noncomputable abbrev btail (n : ℕ) (u p : ℝ) : ℝ :=
  bexp n p (fun x => if u < (bcount x:ℝ) then 1 else 0)

theorem btail_nonneg (n : ℕ) (u : ℝ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ btail n u p := by
  unfold btail bexp; positivity

theorem btail_neg (n : ℕ) {u : ℝ} (hu : u < 0) (p : ℝ) : btail n u p = 1 := by
  simp [btail, hu.trans_le, bexp_one]

theorem btail_floor (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (p : ℝ) :
    btail n u p = 1 - bcdf n (⌊u⌋₊+1) p := by
  rw [← bexp_one n p, bcdf_eq]
  unfold btail bexp
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [← Nat.floor_lt hu]
  split_ifs <;> first | omega | simp

theorem btail_pair (n : ℕ) (u v : ℝ) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1/2)
    (hcut : u+v+2 ≤ 2*(n+1:ℝ)*p) : 1 ≤ btail n u p+btail n v p := by
  have := btail_nonneg n u hp.le (by linarith)
  have := btail_nonneg n v hp.le (by linarith)
  rcases lt_or_ge u 0 with hu | hu
  · linarith [btail_neg n hu p]
  rcases lt_or_ge v 0 with hv | hv
  · linarith [btail_neg n hv p]
  rw [btail_floor n hu, btail_floor n hv]
  linarith [bcdf_pair n (⌊u⌋₊+1) (⌊v⌋₊+1) hp hp2
    (by push_cast; linarith [Nat.floor_le hu, Nat.floor_le hv])]

theorem bweight {n : ℕ} (w : Fin (n+1+1) → ℝ) (i : Fin (n+1+1)) (j : Fin (n+1)) (a : ℝ)
    (hw : ∀ k, k ≠ i → k ≠ i.succAbove j → w k=a) (v z : Bool) (x : Fin n → Bool) :
    (∑ k, w k*(if i.insertNth (α := fun _ => Bool) v (j.insertNth z x) k then 1 else 0)) =
      w i*(if v then 1 else 0)+w (i.succAbove j)*(if z then 1 else 0)+a*(bcount x:ℝ) := by
  simp [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ j, hw, bcount, mul_sum, add_assoc,
    -sum_boole]

/-!
For binomial masses, a <= b and a+b+1 <= 2(n+1)p imply mass(a) <= mass(b)
when p <= 1/2. An inward induction uses adjacent mass ratios and a quadratic
coefficient identity. Summing reflected masses gives complementary CDF
bounds. Strict real cutoffs are rounded with an explicit allowance of two.
Conditioning on the two exceptional bits and pairing complementary head
selections gives the probability lower bound p^2+p(1-p)=p.
Credit: @Ico-NLE for the complementary-head argument and parent reduction;
the elementary reflection proof and improved sufficient ratio are supplied here.
-/

theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H2_R12.H1 := by
  rintro (_|_|n) w hs p hp hp2 ⟨i,j,hij,a,ha,hbig,hw⟩ <;>
    try exact absurd (Fin.ext (by omega)) hij
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  simp [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ j, hw] at hs
  have he (b : ℝ) (c : ℕ) : p < b+a*c ↔ (p-b)/a < c := by
    rw [div_lt_iff₀ ha]; constructor <;> intro <;> linarith
  show p ≤ bexp _ p _
  simp only [bexp_split i, bexp_split j, bweight w i j a hw, he]
  simp only [Bool.false_eq_true, if_false, if_true, mul_zero, mul_one, zero_add, add_zero, sub_zero]
  have hc : (2*p-w i-w (i.succAbove j))/a+2 ≤ 2*(n+1)*p := by
    rw [div_add' _ _ _ ha.ne', div_le_iff₀ ha]; nlinarith [congrArg (2*p*·) hs]
  have h0 := btail_pair n (p/a) ((p-(w i+w (i.succAbove j)))/a) hp hp2 (hc.trans_eq' (by ring))
  have h1 := btail_pair n ((p-w (i.succAbove j))/a) ((p-w i)/a) hp hp2 (hc.trans_eq' (by ring))
  have h2 := btail_nonneg n (p/a) hp.le (by linarith)
  have : p < 1 := by linarith
  have : 2*p ≤ 1 := by linarith
  linear_combination p^2*h0 + p*(1-p)*h1 + (1-2*p)*h2

end
