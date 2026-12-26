import OMAStatements.S_mo_283498
import Mathlib

namespace P283498
open OMA.S_mo_283498 Finset
lemma sc {ι M : Type*} [AddCommMonoid M] {s : Finset ι} {f g : ι → M} (h : ∀ x ∈ s, f x = g x) : s.sum f = s.sum g := sum_congr rfl h
lemma Zp {n} (f : Fin n → Int) : ∀ (k : ℕ) (h : k ≤ n), finSumAux k n h f = ∑ i : Fin k, f (Fin.castLE h i)
  | 0, _ => by simp [finSumAux]
  | k+1, h => by
    show finSumAux k n (Nat.le_of_succ_le h) f+f ⟨k, h⟩ = _; rw [Zp f k (Nat.le_of_succ_le h), Fin.sum_univ_castSucc]; rfl
lemma Za {n} (f : Fin n → Int) : finSum f = ∑ i, f i := by
  unfold finSum; rw [Zp]; rfl
lemma Xd {n} (p : Fin (n+1)) (i : Fin n) : skipIdx p i = p.succAbove i := by
  apply Fin.ext; unfold skipIdx; split_ifs with h
  · simp [Fin.succAbove_of_castSucc_lt _ _ (show Fin.castSucc i < p from h)]
  · simp [Fin.succAbove_of_le_castSucc _ _ (show p ≤ Fin.castSucc i from Nat.le_of_not_lt h)]
lemma Yu (j : ℕ) : (if j % 2 = 0 then (1 : ℤ) else -1) = (-1) ^ j := by
  rcases Nat.even_or_odd j with h | h
  · rw [if_pos (Nat.even_iff.mp h), h.neg_one_pow]
  · rw [if_neg (show ¬ (j % 2 = 0) by rw [Nat.odd_iff] at h; omega), h.neg_one_pow]
lemma Ze : ∀ (n : ℕ) (A : Fin n → Fin n → Int), matDet n A = Matrix.det (Matrix.of A)
  | 0, A => by simp [matDet]
  | n+1, A => by
    rw [Matrix.det_succ_row_zero]; show finSum _ = _; rw [Za]; refine sc λ j _ => ?_; rw [Yu, Ze n]; congr 2
lemma Zc {m n : ℕ} (M : Fin m → Fin n → Int) (v : Fin n → Int) (i : Fin m) : matVec M v i = ∑ j, M i j*v j := by
  simp [matVec, Za]
lemma Zh {m n p : ℕ} (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int) (i : Fin m) (k : Fin p) : matMul A B i k = ∑ j, A i j*B j k := by
  simp [matMul, Za]
lemma Zb {n} (R : RankRing n) (x y : Fin n → Int) (k : Fin n) : ringMul R x y k = ∑ i, ∑ j, x i*y j*R.c i j k := by
  simp [ringMul, Za]
lemma Zq {n} (R : RankRing n) (x : Fin n → Int) (i k : Fin n) : ringMul R x (stdBasis i) k = ∑ a, x a*R.c a i k := by
  rw [Zb]; refine sc λ a _ => ?_; simp [stdBasis]
lemma Zu {n} (R : RankRing n) (a b k : Fin n) : ringMul R (stdBasis a) (stdBasis b) k = R.c a b k := by
  rw [Zq]; simp [stdBasis]
lemma ZG {n} (R : RankRing n) (u v : Fin n → Int) (k : Fin n) : ringMul R u v k = ∑ a, v a*ringMul R u (stdBasis a) k := by
  rw [Zb]; simp only [Zq, mul_sum]; rw [sum_comm]; refine sc (λ a _ => sc (λ b _ => ?_)); ring
def Zw {n} (R : RankRing n) (a : Fin n) : Int := ∑ i, R.c a i i
lemma ZH {n} (R : RankRing n) (x : Fin n → Int) : ringTrace R x = ∑ a, x a*Zw R a := by
  unfold ringTrace Zw; rw [Za]; simp only [Zq]; rw [sum_comm]; refine sc λ a _ => ?_; rw [mul_sum]
lemma ZO {n} (R : RankRing n) (a b : Fin n) : gramMatrix R a b = ∑ k, R.c a b k*Zw R k := by
  unfold gramMatrix; rw [ZH]; simp only [Zu]
lemma ZW {n} (R : RankRing n) (u v : Fin n → Int) : ringTrace R (ringMul R u v) = ∑ a, ∑ b, u a*v b*gramMatrix R a b := by
  rw [ZH]; simp only [Zb, ZO, sum_mul, mul_sum]; rw [sum_comm]; refine sc λ a _ => ?_; rw [sum_comm]; refine sc (λ b _ => sc (λ k _ => ?_)); ring
def Zx {n} (R : RankRing n) (x : Fin n → Int) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of λ k i => ringMul R x (stdBasis i) k
lemma ZP {n} (R : RankRing n) (x : Fin n → Int) : ringTrace R x = Matrix.trace (Zx R x) := by
  unfold ringTrace; rw [Za]; rfl
lemma Zm {n} (M : Fin n → Fin n → Int) (i a : Fin n) : matVec M (stdBasis i) a = M a i := by
  rw [Zc]; simp [stdBasis]
lemma ZU {n} {R1 R2 : RankRing n} (e : RingEmbedding R1 R2) (x : Fin n → Int) : Matrix.of e.mat*Zx R1 x = Zx R2 (matVec e.mat x)*Matrix.of e.mat := by
  ext k i; simp only [Matrix.mul_apply, Zx, Matrix.of_apply]; have h1 := congrFun (e.map_mul x (stdBasis i)) k; rw [Zc] at h1; rw [h1, ZG]; simp only [Zm]; refine sc λ a _ => ?_; ring
lemma Zy {n} {R1 R2 : RankRing n} (e : RingEmbedding R1 R2) (x : Fin n → Int) : ringTrace R1 x = ringTrace R2 (matVec e.mat x) := by
  rw [ZP, ZP]; have ψ := ZU e x; set M : Matrix (Fin n) (Fin n) ℤ := Matrix.of e.mat; set A := Zx R1 x; set B := Zx R2 (matVec e.mat x)
  have γ : M.det ≠ 0 := by
    have := e.det_ne_zero; rwa [Ze] at this
  have h1 : M.det • A = M.adjugate*(B*M) := by
    rw [← ψ, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have h2 : (M.det • A).trace = (M.det • B).trace := by
    rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one]
  rw [Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at h2; exact mul_left_cancel₀ γ h2
lemma ZC {n} {R1 R2 : RankRing n} (e : RingEmbedding R1 R2) : Matrix.of (gramMatrix R1) = (Matrix.of e.mat).transpose*Matrix.of (gramMatrix R2)*Matrix.of e.mat := by
  ext i j
  have h : gramMatrix R1 i j =
      ringTrace R2 (ringMul R2 (matVec e.mat (stdBasis i)) (matVec e.mat (stdBasis j))) := by
    unfold gramMatrix; rw [Zy e, e.map_mul]
  rw [Matrix.of_apply, h, ZW]; simp only [Zm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, sum_mul]; rw [sum_comm]; refine sc (λ b _ => sc (λ a _ => ?_)); ring
theorem ZQ {n} (R1 R2 : RankRing n) (e : RingEmbedding R1 R2) : ringDisc R1 = matDet n e.mat*matDet n e.mat*ringDisc R2 := by
  unfold ringDisc
  rw [Ze, Ze, Ze, ZC e, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  ring
theorem Xe {n} (R1 R2 : RankRing n) (e : RingEmbedding R1 R2) (h : matDet n e.mat = 1 ∨ matDet n e.mat = -1) : ringDisc R1 = ringDisc R2 := by
  rw [ZQ R1 R2 e]; rcases h with h | h <;> rw [h] <;> ring
def Zd {n} (k : ℤ) (i : Fin (n+1)) : ℤ := if i.val = 0 then 1 else k
lemma c0 {n} (R : RankRing (n+1)) (α : R.one = stdBasis 0) (j m : Fin (n+1)) : R.c 0 j m = if m = j then 1 else 0 := by
  have h := R.one_mul j m; rw [Za, α] at h; simpa [stdBasis] using h
lemma Xf {n} (R : RankRing (n+1)) (α : R.one = stdBasis 0) (j m : Fin (n+1)) : R.c j 0 m = if m = j then 1 else 0 := by
  rw [R.c_comm]; exact c0 R α j m
lemma ZI {n} (R : RankRing (n+1)) (α : R.one = stdBasis 0) (k : ℤ) (i j m : Fin (n+1)) : contentStruct R k i j m*Zd k m = Zd k i*Zd k j*R.c i j m := by
  unfold contentStruct Zd; by_cases hi : i.val = 0
  · have h0 : i = 0 := Fin.ext hi
    subst h0; rw [c0 R α]; by_cases Φ : m = j
    · subst Φ
      simp
    · simp [Φ]
  · by_cases hj : j.val = 0
    · have h0 : j = 0 := Fin.ext hj
      subst h0; rw [Xf R α]; by_cases ζ : m = i
      · subst ζ
        simp [hi]
      · simp [hi, ζ]
    · by_cases hm : m.val = 0
      · simp [hi, hj, hm] <;> ring
      · simp [hi, hj, hm] <;> ring
lemma Yv {n} (R : RankRing (n+1)) (k : ℤ) (i j m : Fin (n+1)) : contentStruct R k i j m = contentStruct R k j i m := by
  unfold contentStruct; by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · have h1 : i = 0 := Fin.ext hi
    have h2 : j = 0 := Fin.ext hj; subst h1; subst h2; rfl
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj, R.c_comm i j m]
lemma Zi {n} (R : RankRing (n+1)) (i j m : Fin (n+1)) : contentStruct R 0 i j m = if i.val = 0 then (if m = j then 1 else 0) else if j.val = 0 then (if m = i then 1 else 0) else 0 := by
  unfold contentStruct; split_ifs <;> simp
lemma S1 {n} (R : RankRing (n+1)) (i j : Fin (n+1)) (f : Fin (n+1) → ℤ) : (∑ x, contentStruct R 0 i j x*f x) = if i.val = 0 then f j else if j.val = 0 then f i else 0 := by
  simp only [Zi]; by_cases hi : i.val = 0
  · simp [hi]
  · by_cases hj : j.val = 0
    · simp [hi, hj]
    · simp [hi, hj]
lemma S3 {n} (R : RankRing (n+1)) (i m : Fin (n+1)) (g : Fin (n+1) → ℤ) : (∑ x, contentStruct R 0 i x m*g x) = if i.val = 0 then g m else if m = i then g 0 else 0 := by
  simp only [Zi]; by_cases hi : i.val = 0
  · simp [hi]
  · rw [if_neg hi, sum_eq_single (0 : Fin (n+1))]
    · by_cases ζ : m = i <;> simp [hi, ζ]
    · intro b _ hb
      have hb' : b.val ≠ 0 := λ h => hb (Fin.ext h); simp [hi, hb']
    · intro h
      exact absurd (mem_univ _) h
lemma YD {n} (R : RankRing (n+1)) (i j l m : Fin (n+1)) : (∑ x, contentStruct R 0 i j x*contentStruct R 0 x l m) = ∑ x, contentStruct R 0 i x m*contentStruct R 0 j l x := by
  rw [S1 R i j (λ x => contentStruct R 0 x l m), S3 R i m (λ x => contentStruct R 0 j l x)]; by_cases hi : i.val = 0
  · simp [hi]
  · simp only [hi, if_false]
    simp only [Zi]; by_cases hj : j.val = 0
    · have ω : j = 0 := Fin.ext hj
      subst ω; by_cases hl : l.val = 0
      · have Γ : l = 0 := Fin.ext hl
        subst Γ; by_cases ζ : m = i <;> simp [hi, ζ]
      · have Γ : l ≠ 0 := λ h => hl (by simp [h])
        by_cases ζ : m = i <;> simp [hi, hl, ζ, Γ, eq_comm]
    · by_cases ζ : m = i
      · have ω : (0 : Fin (n+1)) ≠ j := λ h => hj (by simp [← h])
        simp [hi, hj, ζ, ω]
      · simp [hi, hj, ζ]
lemma Ye {n} (R : RankRing (n+1)) (α : R.one = stdBasis 0) (k : ℤ) (i j l m : Fin (n+1)) : (∑ x, contentStruct R k i j x*contentStruct R k x l m) = ∑ x, contentStruct R k i x m*contentStruct R k j l x := by
  by_cases hk : k = 0
  · subst hk
    exact YD R i j l m
  · have Θ : Zd k m ≠ 0 := by
      unfold Zd; split_ifs <;> simp [hk]
    apply mul_right_cancel₀ Θ; have η := R.c_assoc i j l m; rw [Za, Za] at η
    have hL : (∑ x, contentStruct R k i j x*contentStruct R k x l m)*Zd k m =
        Zd k i*Zd k j*Zd k l * ∑ x, R.c i j x*R.c x l m := by
      rw [sum_mul, mul_sum]; refine sc λ x _ => ?_; have h1 := ZI R α k x l m; have h2 := ZI R α k i j x; linear_combination contentStruct R k i j x*h1+Zd k l*R.c x l m*h2
    have hR : (∑ x, contentStruct R k i x m*contentStruct R k j l x)*Zd k m =
        Zd k i*Zd k j*Zd k l * ∑ x, R.c i x m*R.c j l x := by
      rw [sum_mul, mul_sum]; refine sc λ x _ => ?_; have h1 := ZI R α k i x m; have h2 := ZI R α k j l x; linear_combination contentStruct R k j l x*h1+Zd k i*R.c i x m*h2
    rw [hL, hR, η]
def Zf {n} (R : RankRing (n+1)) (α : R.one = stdBasis 0) (k : ℤ) : RankRing (n+1) where
  c := contentStruct R k
  one := stdBasis 0
  c_comm := λ i j m => Yv R k i j m
  c_assoc := λ i j l m => by
    rw [Za, Za]; exact Ye R α k i j l m
  one_mul := λ j m => by
    rw [Za, sum_eq_single (0 : Fin (n+1))]
    · simp [stdBasis, contentStruct]
    · intro b _ hb
      simp [stdBasis, hb]
    · intro h
      exact absurd (mem_univ _) h
lemma Zn {n} (k : ℤ) (v : Fin (n+1) → Int) : matVec (λ a b : Fin (n+1) => if a = b then Zd k a else 0) v = λ a => Zd k a*v a := by
  funext a; rw [Zc]; simp
lemma Yf {n} (k : ℤ) : matDet (n+1) (λ a b : Fin (n+1) => if a = b then Zd k a else 0) = k ^ n := by
  rw [Ze]
  have h : Matrix.of (λ a b : Fin (n+1) => if a = b then Zd k a else 0) =
      Matrix.diagonal (Zd k) := by
    ext a b; simp [Matrix.diagonal_apply]
  rw [h, Matrix.det_diagonal, Fin.prod_univ_succ]; simp [Zd]
lemma ZD {n} (R : RankRing (n+1+1)) (α : R.one = stdBasis 0) : Zw (Zf R α 0) 1 = 0 := by
  unfold Zw; apply sum_eq_zero; intro i _; show contentStruct R 0 1 i i = 0; rw [Zi]; by_cases hi : i.val = 0
  · have ο : i ≠ 1 := by
      intro h; rw [h] at hi; simp at hi
    simp [hi, ο]
  · simp [hi]
theorem Yw {n} (R : RankRing (n+1)) (α : R.one = stdBasis 0) (k : ℤ) : ringDisc (Zf R α k) = k ^ (2*n)*ringDisc R := by
  by_cases hk : k = 0
  · subst hk
    rcases n with _ | n
    · have hc : (Zf R α 0).c = R.c := by
        funext i j m; fin_cases i; fin_cases j; fin_cases m; show contentStruct R 0 0 0 0 = R.c 0 0 0; rw [c0 R α]; simp [contentStruct]
      rw [show (0 : ℤ) ^ (2*0) = 1 by norm_num, one_mul]
      unfold ringDisc gramMatrix ringTrace ringMul; rw [hc]
    · rw [show (0 : ℤ) ^ (2*(n+1)) = 0 by simp, zero_mul]
      unfold ringDisc; rw [Ze]; apply Matrix.det_eq_zero_of_row_eq_zero (1 : Fin (n+1+1)); intro j; rw [Matrix.of_apply, ZO]; apply sum_eq_zero; intro x _; show contentStruct R 0 1 j x*Zw (Zf R α 0) x = 0; rw [Zi]; have h1 : ((1 : Fin (n+1+1)).val = 0) = False := by simp
      by_cases hj : j.val = 0
      · by_cases hx : x = 1
        · subst hx
          rw [ZD R α]; simp
        · simp [h1, hj, hx]
      · simp [h1, hj]
  · have γ := Yf (n := n) k
    let e : RingEmbedding (Zf R α k) R :=
      { mat := λ a b => if a = b then Zd k a else 0
        det_ne_zero := by
          rw [γ]; exact pow_ne_zero _ hk
        map_one := by
          rw [Zn, α]; funext a; show Zd k a*stdBasis 0 a = stdBasis 0 a; unfold Zd stdBasis; by_cases ha : a = 0
          · subst ha
            simp
          · have : a.val ≠ 0 := λ h => ha (Fin.ext h)
            simp [ha]
        map_mul := by
          intro x y; rw [Zn, Zn, Zn]; funext m
          show Zd k m*ringMul (Zf R α k) x y m =
            ringMul R (λ a => Zd k a*x a) (λ a => Zd k a*y a) m
          rw [Zb, Zb, mul_sum]; refine sc λ i _ => ?_; rw [mul_sum]; refine sc λ j _ => ?_; have Ζ := ZI R α k i j m
          show Zd k m*(x i*y j*contentStruct R k i j m) =
            Zd k i*x i*(Zd k j*y j)*R.c i j m
          linear_combination x i*y j*Ζ }
    have hd : matDet (n+1) e.mat = k ^ n := γ; rw [ZQ _ _ e, hd]; ring
lemma Zl {n} (R1 R2 : RankRing n) (M : Fin n → Fin n → Int) (h : ∀ i j k, matVec M (ringMul R1 (stdBasis i) (stdBasis j)) k = ringMul R2 (matVec M (stdBasis i)) (matVec M (stdBasis j)) k) (x y : Fin n → Int) : matVec M (ringMul R1 x y) = ringMul R2 (matVec M x) (matVec M y) := by
  funext k
  have hL : matVec M (ringMul R1 x y) k =
      ∑ i, ∑ j, x i*y j*matVec M (ringMul R1 (stdBasis i) (stdBasis j)) k := by
    simp only [Zc, Zu]; simp only [Zb, mul_sum]; rw [sum_comm]; refine sc λ i _ => ?_; rw [sum_comm]; refine sc (λ j _ => sc (λ a _ => ?_)); ring
  have e1 : ringMul R2 (matVec M x) (matVec M y) k =
      ∑ a, ∑ b, ∑ i, ∑ j, M a i*x i*(M b j*y j)*R2.c a b k := by
    rw [Zb]; refine sc (λ a _ => sc (λ b _ => ?_)); rw [Zc, Zc, sum_mul, sum_mul]; refine sc λ i _ => ?_; rw [mul_sum, sum_mul]
  have e2 : ∀ i j, ringMul R2 (matVec M (stdBasis i)) (matVec M (stdBasis j)) k =
      ∑ a, ∑ b, M a i*M b j*R2.c a b k := by
    intro i j; rw [Zb]; simp only [Zm]
  have hR : ringMul R2 (matVec M x) (matVec M y) k =
      ∑ i, ∑ j, x i*y j*ringMul R2 (matVec M (stdBasis i)) (matVec M (stdBasis j)) k := by
    rw [e1]; simp only [e2, mul_sum]
    calc (∑ a, ∑ b, ∑ i, ∑ j, M a i*x i*(M b j*y j)*R2.c a b k)
        = ∑ a, ∑ i, ∑ b, ∑ j, M a i*x i*(M b j*y j)*R2.c a b k :=
          sc (λ a _ => sum_comm)
      _ = ∑ i, ∑ a, ∑ b, ∑ j, M a i*x i*(M b j*y j)*R2.c a b k := sum_comm
      _ = ∑ i, ∑ a, ∑ j, ∑ b, M a i*x i*(M b j*y j)*R2.c a b k :=
          sc (λ i _ => sc (λ a _ => sum_comm))
      _ = ∑ i, ∑ j, ∑ a, ∑ b, M a i*x i*(M b j*y j)*R2.c a b k :=
          sc (λ i _ => sum_comm)
      _ = _ := by
          refine sc (λ i _ => sc (λ j _ =>
            sc (λ a _ => sc (λ b _ => ?_))))
          ring
  rw [hL, hR]; refine sc (λ i _ => sc (λ j _ => ?_)); rw [h i j k]
lemma Ys : ringDisc splitQuintic = 1 := by decide
def YW : Fin 6 → Fin 6 → Int := λ i j => if i = j then 1 else 0
lemma Yg : gramMatrix splitSextic = YW := by
  funext i j; revert i j; decide +kernel
lemma Zv : ringDisc splitSextic = 1 := by
  show matDet 6 (gramMatrix splitSextic) = 1; rw [Yg]; decide +kernel
def Yx : Fin 6 → Fin 6 → Int :=
  ![![6, 4, 4, 4, 4, 4], ![4, 8, 4, 4, 4, 8], ![4, 4, 8, 4, 4, 8], ![4, 4, 4, 8, 4, 8],
    ![4, 4, 4, 4, 8, 8], ![4, 8, 8, 8, 8, 16]]
lemma ZX : gramMatrix splitSexticResolvent = Yx := by
  funext i j; revert i j; decide +kernel
lemma ZY : ringDisc splitSexticResolvent = 4096 := by
  show matDet 6 (gramMatrix splitSexticResolvent) = 4096; rw [ZX]; decide +kernel
def YX : RingEmbedding splitSexticResolvent splitSextic where
  mat := embedSWMat
  det_ne_zero := by decide
  map_one := by decide
  map_mul := Zl _ _ _ (by decide)
lemma YY : matDet 6 embedSWMat = 64 := by decide
theorem Xg (dR dS : Int) (h : dS = (16*dR) ^ 3) : (∃ k : Int, dS = k ^ 3) ∧ (4096 : Int) ∣ dS :=
  ⟨⟨16*dR, h⟩, ⟨dR ^ 3, by rw [h]; ring⟩⟩
lemma ZM (a b : ℕ) (hb : 0 < b) (h : a ^ 2 = b ^ 3) : ∃ t, a = t ^ 3 ∧ b = t ^ 2 := by
  have Ξ : b ^ 2 ∣ a ^ 2 := ⟨b, by rw [h]; ring⟩
  have Η : b ∣ a := (Nat.pow_dvd_pow_iff (by norm_num)).mp Ξ
  obtain ⟨t, rfl⟩ := Η; have h2 : b ^ 2*t ^ 2 = b ^ 2*b := by rw [← mul_pow, h]; ring
  have Ι : 0 < b ^ 2 := by positivity
  have ht : t ^ 2 = b := Nat.eq_of_mul_eq_mul_left Ι h2; exact ⟨t, by rw [← ht]; ring, ht.symm⟩
theorem Xh (S : RankRing 6) (e : RingEmbedding S splitSextic) : (∃ dR : Int, ringDisc S = (16*dR) ^ 3) ↔ (∃ t : Nat, t > 0 ∧ Int.natAbs (matDet 6 e.mat) = 64*t ^ 3) := by
  have hd : ringDisc S = matDet 6 e.mat*matDet 6 e.mat := by
    rw [ZQ S splitSextic e, Zv, mul_one]
  have ο := e.det_ne_zero; set m := matDet 6 e.mat with hm; constructor
  · rintro ⟨d, Β⟩
    rw [hd] at Β
    have hA : m.natAbs ^ 2 = (16*d.natAbs) ^ 3 := by
      have := congrArg Int.natAbs Β; simpa [Int.natAbs_mul, Int.natAbs_pow, sq] using this
    have Κ : (64 : ℕ) ^ 2 ∣ m.natAbs ^ 2 := ⟨d.natAbs ^ 3, by rw [hA]; ring⟩
    obtain ⟨s, hs⟩ := (Nat.pow_dvd_pow_iff (by norm_num)).mp Κ
    rw [hs] at hA; have Υ : s ^ 2 = d.natAbs ^ 3 := by nlinarith [hA]
    have φ : 0 < d.natAbs := by
      rcases Nat.eq_zero_or_pos d.natAbs with h0 | h0
      · exfalso
        rw [h0] at Υ; have Μ : s = 0 := by simpa using Υ
        rw [Μ] at hs; exact ο (Int.natAbs_eq_zero.mp (by simpa using hs))
      · exact h0
    obtain ⟨t, ht, _⟩ := ZM s d.natAbs φ Υ; refine ⟨t, ?_, by rw [hs, ht]⟩
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · exfalso
      rw [h0] at ht; rw [ht] at hs; exact ο (Int.natAbs_eq_zero.mp (by simpa using hs))
    · exact h0
  · rintro ⟨t, _, ht⟩
    refine ⟨(t : Int) ^ 2, ?_⟩; rw [hd]; have h1 : m*m = (m.natAbs : Int) ^ 2 := by rw [Int.natAbs_sq]; ring
    rw [h1, ht]; push_cast; ring
lemma Zg (g : Fin 4 → Fin 4 → Int) (Q : BhargavaQuadruple) (k : Fin 4) (i j : Fin 5) : actGL4 g Q k i j = ∑ l, g k l*Q l i j := by
  simp [actGL4, Za]
lemma Zj (g : Fin 5 → Fin 5 → Int) (Q : BhargavaQuadruple) (k : Fin 4) (i j : Fin 5) : actSL5 g Q k i j = ∑ a, ∑ b, g i a*Q k a b*g j b := by
  simp only [actSL5, Zh, matTranspose, sum_mul]; rw [sum_comm]
lemma Yh (g : Fin 4 → Fin 4 → Int) (Q : BhargavaQuadruple) (hQ : IsBhargavaQuadruple Q) : IsBhargavaQuadruple (actGL4 g Q) := by
  intro k; refine ⟨λ i => ?_, λ i j => ?_⟩
  · rw [Zg]
    apply sum_eq_zero; intro l _; rw [(hQ l).1 i]; ring
  · rw [Zg, Zg, ← sum_neg_distrib]
    refine sc λ l _ => ?_; rw [(hQ l).2 i j]; ring
lemma Yi (g : Fin 5 → Fin 5 → Int) (Q : BhargavaQuadruple) (hQ : IsBhargavaQuadruple Q) : IsBhargavaQuadruple (actSL5 g Q) := by
  intro k; refine ⟨λ i => ?_, λ i j => ?_⟩
  · rw [Zj]
    have e1 : (∑ a, ∑ b, g i a*Q k a b*g i b) = -(∑ a, ∑ b, g i a*Q k a b*g i b) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]; refine sc λ a _ => ?_; rw [← sum_neg_distrib]; refine sc λ b _ => ?_; rw [(hQ k).2 b a]; ring
    linarith
  · rw [Zj, Zj]
    conv_rhs => rw [sum_comm]
    rw [← sum_neg_distrib]; refine sc λ a _ => ?_; rw [← sum_neg_distrib]; refine sc λ b _ => ?_; rw [(hQ k).2 a b]; ring
lemma YE (Q : BhargavaQuadruple) : actGL4 (matId 4) Q = Q := by
  funext k i j; rw [Zg]; simp [matId]
lemma YF (Q : BhargavaQuadruple) : actSL5 (matId 5) Q = Q := by
  funext k i j; rw [Zj]; simp [matId]
lemma Yj (g h : Fin 4 → Fin 4 → Int) (Q : BhargavaQuadruple) : actGL4 g (actGL4 h Q) = actGL4 (matMul g h) Q := by
  funext k i j; simp only [Zg, Zh, mul_sum, sum_mul]; rw [sum_comm]; refine sc (λ a _ => sc (λ b _ => ?_)); ring
lemma ZJ {m n p q : ℕ} (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int) (C : Fin p → Fin q → Int) : matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i l; simp only [Zh, sum_mul, mul_sum]; rw [sum_comm]; refine sc (λ a _ => sc (λ b _ => ?_)); ring
lemma Yk {m n p : ℕ} (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int) : matTranspose (matMul A B) = matMul (matTranspose B) (matTranspose A) := by
  funext i j; simp only [matTranspose, Zh]; refine sc λ a _ => ?_; ring
lemma Yl (g h : Fin 5 → Fin 5 → Int) (Q : BhargavaQuadruple) : actSL5 g (actSL5 h Q) = actSL5 (matMul g h) Q := by
  funext k; simp only [actSL5, Yk, ZJ]
lemma Yy (g : Fin 4 → Fin 4 → Int) (h : Fin 5 → Fin 5 → Int) (Q : BhargavaQuadruple) : actGL4 g (actSL5 h Q) = actSL5 h (actGL4 g Q) := by
  funext k i j; simp only [Zg, Zj, mul_sum, sum_mul]; rw [sum_comm]; refine sc λ a _ => ?_; rw [sum_comm]; refine sc (λ b _ => sc (λ l _ => ?_)); ring
def Lf (r : Fin 5) (k : Fin 3) (x : Fin 6 → Int) : Int :=
  if r.val = 0 ∧ k.val = 0 then x 4
  else if r.val = 0 ∧ k.val = 1 then x 1+x 2+x 4+2*x 5
  else if r.val = 0 ∧ k.val = 2 then x 1+x 4+x 5
  else if r.val = 1 ∧ k.val = 0 then -x 1 - x 2 - x 3 - 2*x 5
  else if r.val = 1 ∧ k.val = 1 then x 1
  else if r.val = 1 ∧ k.val = 2 then -x 3 - x 5
  else if r.val = 2 ∧ k.val = 0 then -x 1+x 4
  else if r.val = 2 ∧ k.val = 1 then -x 1 - x 3 - x 4 - 2*x 5
  else if r.val = 2 ∧ k.val = 2 then -x 1 - x 5
  else if r.val = 3 ∧ k.val = 0 then -x 2+x 4
  else if r.val = 3 ∧ k.val = 1 then -x 1+x 3
  else if r.val = 3 ∧ k.val = 2 then -x 1 - x 2 - x 5
  else if r.val = 4 ∧ k.val = 0 then -x 3+x 4
  else if r.val = 4 ∧ k.val = 1 then -x 2
  else if r.val = 4 ∧ k.val = 2 then x 4+x 5
  else 0
def Wf (r : Fin 5) (x y z : Fin 6 → Int) : Int :=
  det3 (Lf r 0 x) (Lf r 1 x) (Lf r 2 x) (Lf r 0 y) (Lf r 1 y) (Lf r 2 y)
    (Lf r 0 z) (Lf r 1 z) (Lf r 2 z)
lemma Bv (x : Fin 6 → Int) (i : Fin 6) : matVec embedSWMat x i = if i.val = 0 then x 0 else if i.val = 1 then x 0+2*x 1+2*x 2+2*x 3+2*x 4+4*x 5 else if i.val = 2 then x 0+2*x 1 else if i.val = 3 then x 0+2*x 2 else if i.val = 4 then x 0+2*x 3 else x 0+2*x 4 := by
  rw [Zc, Fin.sum_univ_six]; fin_cases i <;> simp [embedSWMat] <;> ring
lemma Zs (r : Fin 5) (x y z : Fin 6 → Int) : synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z) = 16*Wf r x y z := by
  fin_cases r <;> simp [synthemeDet, syntheme, Bv, Wf, Lf, det3] <;> ring
lemma ZK (x y z : Fin 6 → Int) (r : Fin 5) : splitFundamentalResolvent x y z r = Wf r x y z := by
  show synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z) / 16 = _; rw [Zs]; omega
lemma Xi : ∀ u v : Fin 6, u ≠ v → ∃ r : Fin 5, edgeInSyntheme r u v ∧ ∀ r' : Fin 5, edgeInSyntheme r' u v → r' = r := by
  simp only [edgeInSyntheme, syntheme]; decide
lemma Xj (B : Fin 4 → Fin 4 → Int) (hB : IsSkew4 B) : matDet 4 B = pfaffian4 B*pfaffian4 B := by
  obtain ⟨hd, hs⟩ := hB
  simp [matDet, Za, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    matMinor, skipIdx, pfaffian4, hd 0, hd 1, hd 2, hd 3, hs 1 0, hs 2 0, hs 2 1, hs 3 0, hs 3 1, hs 3 2]
  ring
lemma Xk (A : Fin 5 → Fin 5 → Int) (hA : IsSkew5 A) (i : Fin 5) : finSum (λ j => A i j*pfaffianVec5 A j) = 0 := by
  obtain ⟨hd, hs⟩ := hA; rw [Za, Fin.sum_univ_five]
  fin_cases i <;>
    simp [pfaffianVec5, pfaffian4, matMinor, skipIdx, hd 0, hd 1, hd 2, hd 3, hd 4, hs 1 0, hs 2 0, hs 2 1, hs 3 0, hs 3 1, hs 3 2, hs 4 0, hs 4 1, hs 4 2, hs 4 3] <;> ring
def zc (m : Int) (i j k : Fin 6) : Int :=
  if i.val = 0 then (if k = j then 1 else 0)
  else if j.val = 0 then (if k = i then 1 else 0)
  else if i = j ∧ k = i then m else 0
def Zr (m : Int) : Fin 6 → Fin 6 → Int :=
  λ row col => if col.val = 0 then 1 else if row = col then m else 0
def ZE : RankRing 6 where
  c := zc 2
  one := stdBasis 0
  c_comm := by decide
  c_assoc := by decide
  one_mul := by decide
def ZF : RankRing 6 where
  c := zc 4
  one := stdBasis 0
  c_comm := by decide
  c_assoc := by decide
  one_mul := by decide
def YG : RingEmbedding ZE splitSextic where
  mat := Zr 2
  det_ne_zero := by decide
  map_one := by decide
  map_mul := Zl _ _ _ (by decide)
def YH : RingEmbedding ZF splitSextic where
  mat := Zr 4
  det_ne_zero := by decide
  map_one := by decide
  map_mul := Zl _ _ _ (by decide)
lemma YI : matDet 6 (Zr 2) = 32 := by decide
lemma YJ : matDet 6 (Zr 4) = 1024 := by decide
lemma ZN (d : Int) (h : d ^ 3 = 256) : False := by
  rcases le_or_gt d 6 with h6 | h7
  · have hq : 0 ≤ d ^ 2+6*d+36 := by nlinarith [sq_nonneg (d+3)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h6) hq]
  · have hq : 0 ≤ d ^ 2+7*d+49 := by nlinarith [sq_nonneg (2*d+7)]
    have h7' : 0 ≤ d - 7 := by omega
    nlinarith [mul_nonneg h7' hq]
def wv (a b : ℕ) : Fin 6 → Int := λ i => if i.val = a ∨ i.val = b then 2 else 0
def Zt (n : ℕ) : Fin 5 × (Fin 6 → Int) × (Fin 6 → Int) × (Fin 6 → Int) :=
  match n with
  | 0 => (0, wv 1 1, wv 2 2, wv 5 5)
  | 1 => (0, wv 2 2, wv 4 4, wv 5 5)
  | 2 => (0, wv 1 1, wv 3 3, wv 5 5)
  | 3 => (0, wv 3 3, wv 4 4, wv 5 5)
  | 4 => (0, wv 1 1, wv 2 2, wv 5 5)
  | 5 => (0, wv 2 2, wv 4 4, wv 5 5)
  | 6 => (1, wv 1 1, wv 4 4, wv 2 3)
  | 7 => (0, wv 4 4, wv 5 5, wv 1 2)
  | 8 => (0, wv 1 1, wv 2 2, wv 5 5)
  | 9 => (1, wv 2 2, wv 3 3, wv 5 5)
  | 10 => (0, wv 1 1, wv 3 3, wv 5 5)
  | 11 => (0, wv 3 3, wv 5 5, wv 1 2)
  | 12 => (0, wv 1 1, wv 2 2, wv 5 5)
  | 13 => (0, wv 2 2, wv 5 5, wv 1 3)
  | 14 => (0, wv 1 1, wv 5 5, wv 2 4)
  | 15 => (1, wv 5 5, wv 1 2, wv 1 3)
  | 16 => (1, wv 1 1, wv 2 2, wv 3 3)
  | 17 => (0, wv 2 2, wv 4 4, wv 1 5)
  | 18 => (0, wv 1 1, wv 3 3, wv 2 5)
  | 19 => (0, wv 3 3, wv 4 4, wv 1 5)
  | 20 => (0, wv 1 1, wv 2 2, wv 3 5)
  | 21 => (0, wv 2 2, wv 4 4, wv 1 5)
  | 22 => (1, wv 1 1, wv 4 4, wv 2 3)
  | 23 => (0, wv 4 4, wv 1 2, wv 1 5)
  | 24 => (0, wv 1 1, wv 2 2, wv 4 5)
  | 25 => (1, wv 2 2, wv 3 3, wv 1 4)
  | 26 => (0, wv 1 1, wv 3 3, wv 2 5)
  | 27 => (0, wv 3 3, wv 1 2, wv 1 5)
  | 28 => (0, wv 1 1, wv 2 2, wv 3 5)
  | 29 => (0, wv 2 2, wv 1 3, wv 1 5)
  | 30 => (0, wv 1 1, wv 2 4, wv 2 5)
  | _ => (0, wv 0 0, wv 0 0, wv 0 0)
def Zo (b0 b1 b2 b3 b4 : Bool) : ℕ :=
  b0.toNat+2*b1.toNat+4*b2.toNat+8*b3.toNat+16*b4.toNat
lemma Yz : ∀ b0 b1 b2 b3 b4 : Bool, ¬ (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true) → inHyperplaneSubring ![b0, b1, b2, b3, b4] (Zt (Zo b0 b1 b2 b3 b4)).2.1 ∧ inHyperplaneSubring ![b0, b1, b2, b3, b4] (Zt (Zo b0 b1 b2 b3 b4)).2.2.1 ∧ inHyperplaneSubring ![b0, b1, b2, b3, b4] (Zt (Zo b0 b1 b2 b3 b4)).2.2.2 ∧ synthemeDet (Zt (Zo b0 b1 b2 b3 b4)).1 (Zt (Zo b0 b1 b2 b3 b4)).2.1 (Zt (Zo b0 b1 b2 b3 b4)).2.2.1 (Zt (Zo b0 b1 b2 b3 b4)).2.2.2 % 16 ≠ 0 := by
  unfold inHyperplaneSubring; decide +kernel
lemma YK : ∀ b0 b1 b2 b3 b4 : Bool, ∀ j : Fin 6, ∀ q : Fin 5, (![b0, b1, b2, b3, b4] : Fin 5 → Bool) q = true → inHyperplaneSubring ![b0, b1, b2, b3, b4] (λ i => hyperplaneBasisMat ![b0, b1, b2, b3, b4] q i j) := by
  unfold inHyperplaneSubring; decide +kernel
lemma YL : ∀ b0 b1 b2 b3 b4 : Bool, ∀ q : Fin 5, (![b0, b1, b2, b3, b4] : Fin 5 → Bool) q = true → Int.natAbs (matDet 6 (hyperplaneBasisMat ![b0, b1, b2, b3, b4] q)) = 64 := by
  decide +kernel
lemma ZV (c : Fin 5 → Bool) : c = ![c 0, c 1, c 2, c 3, c 4] := by
  funext i; fin_cases i <;> rfl
lemma ZB (c : Fin 5 → Bool) (k : Int) : inHyperplaneSubring c (λ _ => k) := by
  refine ⟨λ i => by simp, ?_⟩
  rw [Za]; simp
lemma Zk (c : Fin 5 → Bool) (x y : Fin 6 → Int) (hx : inHyperplaneSubring c x) (hy : inHyperplaneSubring c y) : inHyperplaneSubring c (λ i => x i+y i) := by
  obtain ⟨β, κ⟩ := hx; obtain ⟨ξ, χ⟩ := hy; refine ⟨λ i => by have := β i; have := ξ i; beta_reduce; omega, ?_⟩
  simp only [Za] at κ χ ⊢
  have hs : (∑ i : Fin 5, if c i then (x i.succ+y i.succ - (x 0+y 0)) / 2 else 0) =
      (∑ i : Fin 5, if c i then (x i.succ - x 0) / 2 else 0) +
        ∑ i : Fin 5, if c i then (y i.succ - y 0) / 2 else 0 := by
    rw [← sum_add_distrib]; refine sc λ i _ => ?_; have h1 := β i.succ; have h2 := ξ i.succ; split_ifs <;> omega
  rw [hs]; omega
lemma ZR (x y : Fin 6 → Int) (β : ∀ i, (x i - x 0) % 2 = 0) (ξ : ∀ i, (y i - y 0) % 2 = 0) (i : Fin 6) : x i*y i - x 0*y 0 = 2*(x 0*((y i - y 0) / 2)+y 0*((x i - x 0) / 2)+2*(((x i - x 0) / 2)*((y i - y 0) / 2))) := by
  obtain ⟨a, ha⟩ : ∃ a, x i = x 0+2*a := ⟨(x i - x 0) / 2, by have := β i; omega⟩
  obtain ⟨b, hb⟩ : ∃ b, y i = y 0+2*b := ⟨(y i - y 0) / 2, by have := ξ i; omega⟩
  have hA : (x i - x 0) / 2 = a := by omega
  have hB : (y i - y 0) / 2 = b := by omega
  rw [hA, hB, ha, hb]; ring
lemma ZS (c : Fin 5 → Bool) (x y : Fin 6 → Int) (hx : inHyperplaneSubring c x) (hy : inHyperplaneSubring c y) : inHyperplaneSubring c (λ i => x i*y i) := by
  obtain ⟨β, κ⟩ := hx; obtain ⟨ξ, χ⟩ := hy; refine ⟨λ i => by rw [ZR x y β ξ i]; exact Int.mul_emod_right 2 _, ?_⟩
  simp only [Za] at κ χ ⊢
  have hs : (∑ i : Fin 5, if c i then (x i.succ*y i.succ - x 0*y 0) / 2 else 0) =
      x 0*(∑ i : Fin 5, if c i then (y i.succ - y 0) / 2 else 0) +
        y 0*(∑ i : Fin 5, if c i then (x i.succ - x 0) / 2 else 0) +
        2 * ∑ i : Fin 5, if c i then ((x i.succ - x 0) / 2)*((y i.succ - y 0) / 2) else 0 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sc λ i _ => ?_; split_ifs
    · rw [ZR x y β ξ i.succ, Int.mul_ediv_cancel_left _ (by norm_num)]
    · simp
  rw [hs]
  obtain ⟨s, hs'⟩ : ∃ s, (∑ i : Fin 5, if c i then (x i.succ - x 0) / 2 else 0) = 2*s :=
    ⟨_, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero κ)).symm⟩
  obtain ⟨t, ht'⟩ : ∃ t, (∑ i : Fin 5, if c i then (y i.succ - y 0) / 2 else 0) = 2*t :=
    ⟨_, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero χ)).symm⟩
  rw [hs', ht']
  have : x 0*(2*t)+y 0*(2*s) +
      2*(∑ i : Fin 5, if c i then ((x i.succ - x 0) / 2)*((y i.succ - y 0) / 2) else 0) =
      2*(x 0*t+y 0*s +
        ∑ i : Fin 5, if c i then ((x i.succ - x 0) / 2)*((y i.succ - y 0) / 2) else 0) := by ring
  rw [this]; exact Int.mul_emod_right 2 _
def YM (x : Fin 6 → Int) : Fin 6 → Int :=
  ![x 0, (x 2 - x 0) / 2, (x 3 - x 0) / 2, (x 4 - x 0) / 2, (x 5 - x 0) / 2,
    ((x 1 - x 0) / 2 - (x 2 - x 0) / 2 - (x 3 - x 0) / 2 - (x 4 - x 0) / 2 - (x 5 - x 0) / 2) / 2]
lemma Zz (x : Fin 6 → Int) (hx : inHyperplaneSubring (λ _ => true) x) : matVec embedSWMat (YM x) = x := by
  obtain ⟨β, κ⟩ := hx; rw [Za, Fin.sum_univ_five] at κ; simp only [if_true] at κ; have e1 := β 1; have e2 := β 2; have e3 := β 3; have e4 := β 4; have e5 := β 5; simp at κ; funext i; rw [Bv]; fin_cases i <;> simp [YM] <;> omega
def Xa : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 0, 2, 5, 4, 3], ![2, 0, 1, 4, 5, 3], ![3, 0, 1, 5, 2, 4], ![4, 0, 1, 2, 3, 5], ![5, 0, 1, 3, 4, 2]]
def YN : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 0, 2, 5, 4, 3], ![1, 2, 0, 5, 3, 4], ![1, 2, 4, 0, 5, 3], ![1, 2, 3, 4, 0, 5], ![1, 2, 5, 3, 4, 0]]
def ZA (i j k : Fin 6) : Fin 6 := Xa j (YN i k)
def Ym (i j k : Fin 6) : Fin 6 := Xa i (YN j k)
lemma ZZ : ∀ i j k : Fin 6, Ym i j (ZA i j k) = k := by decide +kernel
lemma Ya : ∀ i j k : Fin 6, ZA i j (Ym i j k) = k := by decide +kernel
lemma Yn : ∀ i j : Fin 6, ZA i j i = j := by decide +kernel
def Xl (i j : Fin 6) : Perm6 where
  toFun := ZA i j
  invFun := Ym i j
  left_inv := ZZ i j
  right_inv := Ya i j
lemma Yb : ∀ i j : Fin 6, ∀ r : Fin 5, ∃ r' : Fin 5, ∀ u v : Fin 6, edgeInSyntheme r u v ↔ edgeInSyntheme r' (ZA i j u) (ZA i j v) := by
  simp only [edgeInSyntheme, syntheme]; decide +kernel
lemma Xb : ∀ i j : Fin 6, ∃ σ : Perm6, PreservesSynthemes σ ∧ σ.toFun i = j :=
  λ i j => ⟨Xl i j, λ r => Yb i j r, Yn i j⟩
lemma Yo (σ : Perm6) (x : Fin 6 → Int) (hx : inHyperplaneSubring (λ _ => true) x) : inHyperplaneSubring (λ _ => true) (λ i => x (σ.toFun i)) := by
  obtain ⟨β, κ⟩ := hx; refine ⟨λ i => by have := β (σ.toFun i); have := β (σ.toFun 0); beta_reduce; omega, ?_⟩
  have Ν : (∑ i : Fin 5, (x i.succ - x 0) / 2) % 2 = 0 := by
    have h := κ; simp only [Za] at h; simpa using h
  have e := Equiv.sum_comp (⟨σ.toFun, σ.invFun, σ.left_inv, σ.right_inv⟩ : Fin 6 ≃ Fin 6)
    (λ k => (x k - x 0) / 2)
  simp only [Equiv.coe_fn_mk, Fin.sum_univ_succ (n := 5)] at e
  have t : ∀ i : Fin 5, (x (σ.toFun i.succ) - x (σ.toFun 0)) / 2 =
      (x (σ.toFun i.succ) - x 0) / 2 - (x (σ.toFun 0) - x 0) / 2 := λ i => by
    have := β (σ.toFun i.succ); have := β (σ.toFun 0); omega
  have ZI : (∑ i : Fin 5, (x (σ.toFun i.succ) - x (σ.toFun 0)) / 2) % 2 = 0 := by
    rw [sc (λ i _ => t i), sum_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; omega
  simp only [Za]; simpa using ZI
def ea (r : Fin 5) (k : Fin 3) : Fin 6 :=
  if k.val = 0 then (syntheme r).1.1 else if k.val = 1 then (syntheme r).2.1.1 else (syntheme r).2.2.1
def eb (r : Fin 5) (k : Fin 3) : Fin 6 :=
  if k.val = 0 then (syntheme r).1.2 else if k.val = 1 then (syntheme r).2.1.2 else (syntheme r).2.2.2
lemma Yt (r : Fin 5) (x y z : Fin 6 → Int) : synthemeDet r x y z = det3 (x (ea r 0) - x (eb r 0)) (x (ea r 1) - x (eb r 1)) (x (ea r 2) - x (eb r 2)) (y (ea r 0) - y (eb r 0)) (y (ea r 1) - y (eb r 1)) (y (ea r 2) - y (eb r 2)) (z (ea r 0) - z (eb r 0)) (z (ea r 1) - z (eb r 1)) (z (ea r 2) - z (eb r 2)) := by
  fin_cases r <;> rfl
lemma Yp : ∀ (r : Fin 5) (u v : Fin 6), edgeInSyntheme r u v ↔ ∃ k : Fin 3, (u = ea r k ∧ v = eb r k) ∨ (u = eb r k ∧ v = ea r k) := by
  simp only [edgeInSyntheme, ea, eb, syntheme]; decide +kernel
lemma Yc : ∀ (r : Fin 5) (k : Fin 3), edgeInSyntheme r (ea r k) (eb r k) := by
  simp only [edgeInSyntheme, ea, eb, syntheme]; decide +kernel
lemma Yd : ∀ (r : Fin 5) (k l : Fin 3), (ea r k = ea r l ∨ ea r k = eb r l) → k = l := by
  simp only [ea, eb, syntheme]; decide +kernel
lemma Yq (O N : Fin 3 → (Fin 6 → Int) → Int) (j : Fin 3 → Fin 3) (ε : Fin 3 → Int) (hε : ∀ k, ε k = 1 ∨ ε k = -1) (hj : ∀ k l, j k = j l → k = l) (hN : ∀ k x, N k x = ε k*O (j k) x) : ∃ s : Int, (s = 1 ∨ s = -1) ∧ ∀ x y z : Fin 6 → Int, det3 (N 0 x) (N 1 x) (N 2 x) (N 0 y) (N 1 y) (N 2 y) (N 0 z) (N 1 z) (N 2 z) = s*det3 (O 0 x) (O 1 x) (O 2 x) (O 0 y) (O 1 y) (O 2 y) (O 0 z) (O 1 z) (O 2 z) := by
  have hp : ε 0*ε 1*ε 2 = 1 ∨ ε 0*ε 1*ε 2 = -1 := by
    rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1 <;> rcases hε 2 with h2 | h2 <;>
      rw [h0, h1, h2] <;> norm_num
  have hp' : -(ε 0*ε 1*ε 2) = 1 ∨ -(ε 0*ε 1*ε 2) = -1 := by
    rcases hp with h | h <;> rw [h] <;> norm_num
  have h3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases h3 (j 0) with h0 | h0 | h0 <;> rcases h3 (j 1) with h1 | h1 | h1 <;>
    rcases h3 (j 2) with h2 | h2 | h2 <;>
    first
    | exact absurd (hj 0 1 (h0.trans h1.symm)) (by decide)
    | exact absurd (hj 0 2 (h0.trans h2.symm)) (by decide)
    | exact absurd (hj 1 2 (h1.trans h2.symm)) (by decide)
    | (refine ⟨_, hp, λ x y z => ?_⟩; simp only [hN, h0, h1, h2]; unfold det3; ring1)
    | (refine ⟨_, hp', λ x y z => ?_⟩; simp only [hN, h0, h1, h2]; unfold det3; ring1)
lemma Xc (σ : Perm6) (hσ : PreservesSynthemes σ) (r : Fin 5) : ∃ r' : Fin 5, ∃ s : Int, (s = 1 ∨ s = -1) ∧ ∀ x y z : Fin 6 → Int, synthemeDet r' (λ i => x (σ.invFun i)) (λ i => y (σ.invFun i)) (λ i => z (σ.invFun i)) = s*synthemeDet r x y z := by
  obtain ⟨r', hr'⟩ := hσ r; refine ⟨r', ?_⟩
  have hE : ∀ k : Fin 3, ∃ m : Fin 3,
      (σ.invFun (ea r' k) = ea r m ∧ σ.invFun (eb r' k) = eb r m) ∨
      (σ.invFun (ea r' k) = eb r m ∧ σ.invFun (eb r' k) = ea r m) := by
    intro k
    have h := (hr' (σ.invFun (ea r' k)) (σ.invFun (eb r' k))).mpr
      (by rw [σ.right_inv, σ.right_inv]; exact Yc r' k)
    exact (Yp r _ _).mp h
  choose m hm using hE
  have inj : ∀ a b, σ.invFun a = σ.invFun b → a = b := λ a b h => by
    rw [← σ.right_inv a, ← σ.right_inv b, h]
  have hj : ∀ k l, m k = m l → k = l := by
    intro k l Ο; apply Yd r'
    rcases hm k with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hm l with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
      rw [Ο] at a1 b1
    · exact Or.inl (inj _ _ (a1.trans a2.symm))
    · exact Or.inr (inj _ _ (a1.trans b2.symm))
    · exact Or.inr (inj _ _ (a1.trans b2.symm))
    · exact Or.inl (inj _ _ (a1.trans a2.symm))
  let ε : Fin 3 → Int := λ k =>
    if σ.invFun (ea r' k) = ea r (m k) ∧ σ.invFun (eb r' k) = eb r (m k) then 1 else -1
  have hε : ∀ k, ε k = 1 ∨ ε k = -1 := by
    intro k; simp only [ε]; split_ifs <;> simp
  obtain ⟨s, hs, γ⟩ := Yq (λ k x => x (ea r k) - x (eb r k))
    (λ k x => x (σ.invFun (ea r' k)) - x (σ.invFun (eb r' k))) m ε hε hj (by
      intro k x; simp only [ε]; split_ifs with h
      · rw [h.1, h.2]; ring
      · rcases hm k with h' | h'
        · exact absurd h' h
        · rw [h'.1, h'.2]; ring)
  refine ⟨s, hs, λ x y z => ?_⟩; rw [Yt, Yt]; exact γ x y z
lemma YO : ∀ p q a b c : Fin 5, leviCivita5 p q b a c = -leviCivita5 p q a b c := by
  decide +kernel
lemma YP : ∀ p q a b c : Fin 5, leviCivita5 p q a c b = -leviCivita5 p q a b c := by
  decide +kernel
lemma YQ : ∀ p q a c : Fin 5, leviCivita5 p q a a c = 0 := by decide +kernel
lemma YR : ∀ p q a b : Fin 5, leviCivita5 p q a b b = 0 := by decide +kernel
lemma YS : ∀ p q a b : Fin 5, leviCivita5 p q a b a = 0 := by decide +kernel
lemma YT : ∀ p q a b c : Fin 5, leviCivita5 q p a b c = -leviCivita5 p q a b c := by
  decide +kernel
lemma YU : ∀ p a b c : Fin 5, leviCivita5 p p a b c = 0 := by decide +kernel
lemma ZT (Q : BhargavaQuadruple) : IsAltTrilinear5to4 (quadrupleToResolvent Q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i k r
    simp [quadrupleToResolvent, Za, YQ]
  · intro i j r
    simp [quadrupleToResolvent, Za, YR]
  · intro i j r
    simp [quadrupleToResolvent, Za, YS]
  · intro i j k r
    simp only [quadrupleToResolvent, Za, YO _ _ i j k, ← sum_neg_distrib]; refine sc (λ p _ => sc (λ q _ => ?_)); split_ifs <;> ring
  · intro i j k r
    simp only [quadrupleToResolvent, Za, YP _ _ i j k, ← sum_neg_distrib]; refine sc (λ p _ => sc (λ q _ => ?_)); split_ifs <;> ring
lemma ZL (f : Fin 5 → Fin 5 → Fin 5 → Fin 4 → Int) : IsBhargavaQuadruple (resolventToQuadruple f) := by
  intro r; refine ⟨λ p => ?_, λ p q => ?_⟩
  · simp [resolventToQuadruple, Za, YU]
  · simp only [resolventToQuadruple, Za, YT p q, ← sum_neg_distrib]
    refine sc (λ i _ => sc (λ j _ =>
      sc (λ k _ => ?_)))
    split_ifs <;> ring
lemma Yr (A B : Fin 5 → Fin 5 → Int) (hA : IsSkew5 A) (hB : IsSkew5 B) (h : ∀ p q : Fin 5, p.val < q.val → A p q = B p q) : A = B := by
  funext p q; rcases lt_trichotomy p.val q.val with μ | μ | μ
  · exact h p q μ
  · have : p = q := Fin.ext μ
    subst this; rw [hA.1, hB.1]
  · rw [hA.2, hB.2, h q p μ]
lemma YA (f g : Fin 5 → Fin 5 → Fin 5 → Fin 4 → Int) (hf : IsAltTrilinear5to4 f) (hg : IsAltTrilinear5to4 g) (h : ∀ i j k r, i.val < j.val → j.val < k.val → f i j k r = g i j k r) : f = g := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := hf; obtain ⟨g1, g2, g3, g4, g5⟩ := hg; funext i j k r; rcases lt_trichotomy i.val j.val with ν | ν | ν
  · rcases lt_trichotomy j.val k.val with δ | δ | δ
    · exact h i j k r ν δ
    · have : j = k := Fin.ext δ
      subst this; rw [f2, g2]
    · rcases lt_trichotomy i.val k.val with θ | θ | θ
      · rw [f5 i k j r, g5 i k j r, h i k j r θ δ]
      · have : i = k := Fin.ext θ
        subst this; rw [f3, g3]
      · rw [f5 i k j r, g5 i k j r, f4 k i j r, g4 k i j r, h k i j r θ ν]
  · have : i = j := Fin.ext ν
    subst this; rw [f1, g1]
  · rcases lt_trichotomy j.val k.val with δ | δ | δ
    · rcases lt_trichotomy i.val k.val with θ | θ | θ
      · rw [f4 j i k r, g4 j i k r, h j i k r ν θ]
      · have : i = k := Fin.ext θ
        subst this; rw [f3, g3]
      · rw [f4 j i k r, g4 j i k r, f5 j k i r, g5 j k i r, h j k i r δ θ]
    · have : j = k := Fin.ext δ
      subst this; rw [f2, g2]
    · rw [f4 j i k r, g4 j i k r, f5 j k i r, g5 j k i r, f4 k j i r, g4 k j i r,
        h k j i r δ ν]
lemma M3 (G : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Int) : ∑ x, ∑ a, ∑ b, ∑ c, G x a b c = ∑ a, ∑ b, ∑ c, ∑ x, G x a b c :=
  calc ∑ x, ∑ a, ∑ b, ∑ c, G x a b c = ∑ a, ∑ x, ∑ b, ∑ c, G x a b c := sum_comm
    _ = ∑ a, ∑ b, ∑ x, ∑ c, G x a b c := sc (λ a _ => sum_comm)
    _ = _ := sc (λ a _ => sc (λ b _ => sum_comm))
lemma YZ (F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Int) : ∑ p, ∑ q, ∑ a, ∑ b, ∑ c, F p q a b c = ∑ a, ∑ b, ∑ c, ∑ p, ∑ q, F p q a b c := by
  rw [sc (λ p _ => M3 (F p)), M3]
lemma YV (F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Int) : ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, F i j k a b = ∑ a, ∑ b, ∑ i, ∑ j, ∑ k, F i j k a b := by
  rw [← M3 (λ a i j k => ∑ b, F i j k a b)]; exact sc (λ a _ => (M3 (λ b i j k => F i j k a b)).symm)
def cA (i j k p q : Fin 5) : Int := if p.val < q.val then leviCivita5 p q i j k else 0
def cB (p q a b c : Fin 5) : Int :=
  if a.val < b.val ∧ b.val < c.val then leviCivita5 p q a b c else 0
lemma Xm : ∀ i j k a b c : Fin 5, i.val < j.val → j.val < k.val → finSum (λ p => finSum (λ q => cA i j k p q*cB p q a b c)) = if a = i ∧ b = j ∧ c = k then 1 else 0 := by
  unfold cA cB; decide +kernel
lemma Xn : ∀ p q a b : Fin 5, p.val < q.val → finSum (λ i => finSum (λ j => finSum (λ k => cB p q i j k*cA i j k a b))) = if a = p ∧ b = q then 1 else 0 := by
  unfold cA cB; decide +kernel
lemma YB (f : Fin 5 → Fin 5 → Fin 5 → Fin 4 → Int) (i j k : Fin 5) (r : Fin 4) (ν : i.val < j.val) (δ : j.val < k.val) : quadrupleToResolvent (resolventToQuadruple f) i j k r = f i j k r := by
  have hK := Xm i j k; simp only [Za] at hK; simp only [quadrupleToResolvent, resolventToQuadruple, Za]
  have e1 : ∀ p q : Fin 5, (if p.val < q.val then leviCivita5 p q i j k *
      ∑ a, ∑ b, ∑ c, (if a.val < b.val ∧ b.val < c.val then leviCivita5 p q a b c*f a b c r
        else 0) else 0) = ∑ a, ∑ b, ∑ c, cA i j k p q*cB p q a b c*f a b c r := by
    intro p q; unfold cA cB; by_cases μ : p.val < q.val
    · simp only [if_pos μ, mul_sum]
      refine sc (λ a _ => sc (λ b _ =>
        sc (λ c _ => ?_)))
      split_ifs <;> ring
    · simp only [if_neg μ, zero_mul, sum_const_zero]
  rw [sc (λ p _ => sc (λ q _ => e1 p q)), YZ]; simp only [← sum_mul]; simp only [hK _ _ _ ν δ]; rw [Fintype.sum_eq_single i, Fintype.sum_eq_single j, Fintype.sum_eq_single k]
  · simp
  all_goals (intro x hx; simp [hx])
lemma YC (Q : BhargavaQuadruple) (r : Fin 4) (p q : Fin 5) (μ : p.val < q.val) : resolventToQuadruple (quadrupleToResolvent Q) r p q = Q r p q := by
  have hK := Xn p q; simp only [Za] at hK; simp only [quadrupleToResolvent, resolventToQuadruple, Za]
  have e1 : ∀ i j k : Fin 5, (if i.val < j.val ∧ j.val < k.val then leviCivita5 p q i j k *
      ∑ a, ∑ b, (if a.val < b.val then leviCivita5 a b i j k*Q r a b else 0) else 0) =
      ∑ a, ∑ b, cB p q i j k*cA i j k a b*Q r a b := by
    intro i j k; unfold cA cB; by_cases hc : i.val < j.val ∧ j.val < k.val
    · simp only [if_pos hc, mul_sum]
      refine sc (λ a _ => sc (λ b _ => ?_)); split_ifs <;> ring
    · simp only [if_neg hc, zero_mul, sum_const_zero]
  rw [sc (λ i _ => sc (λ j _ =>
    sc (λ k _ => e1 i j k))), YV]
  simp only [← sum_mul]; simp only [hK _ _ μ]; rw [Fintype.sum_eq_single p, Fintype.sum_eq_single q]
  · simp
  all_goals (intro x hx; simp [hx])
lemma Xo (Q : BhargavaQuadruple) (hQ : IsBhargavaQuadruple Q) : IsAltTrilinear5to4 (quadrupleToResolvent Q) ∧ resolventToQuadruple (quadrupleToResolvent Q) = Q := by
  refine ⟨ZT Q, ?_⟩; funext r; exact Yr _ _ (ZL _ r) (hQ r) (λ p q h => YC Q r p q h)
lemma Xp (f : Fin 5 → Fin 5 → Fin 5 → Fin 4 → Int) (hf : IsAltTrilinear5to4 f) : IsBhargavaQuadruple (resolventToQuadruple f) ∧ quadrupleToResolvent (resolventToQuadruple f) = f :=
  ⟨ZL f, YA _ _ (ZT _) hf (λ i j k r h1 h2 => YB f i j k r h1 h2)⟩
end P283498
open OMA.S_mo_283498 P283498 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_283498.main := by
  refine ⟨λ n R1 R2 e => ZQ R1 R2 e, λ n R1 R2 e h => Xe R1 R2 e h,
    λ n R α k => ⟨Zf R α k, rfl, rfl, Yw R α k⟩,
    λ g4 h4 g5 h5 Q => ⟨Yh g4 Q, Yi g5 Q, YE Q, YF Q, Yj g4 h4 Q,
      Yl g5 h5 Q, Yy g4 g5 Q⟩,
    λ B hB => Xj B hB, λ A hA i => Xk A hA i, λ Q hQ => Xo Q hQ, λ f hf => Xp f hf,
    ⟨Ys, Zv, ZY, by rw [ZY, Ys]; norm_num, ⟨YX, rfl, YY⟩⟩,
    Xi, ?_, ⟨Xb, λ σ hσ => ⟨λ x hx => Yo σ x hx, λ r => Xc σ hσ r⟩⟩,
    λ dR dS h => Xg dR dS h, λ S e => Xh S e, ?_, ?_⟩
  · refine ⟨λ r x y z => ⟨Wf r x y z, Zs r x y z⟩, ?_, ?_, ?_⟩
    · intro x y z r
      simp only [ZK]; refine ⟨?_, ?_, ?_⟩
      · fin_cases r <;> simp [Wf, Lf, det3] <;> ring
      · fin_cases r <;> simp [Wf, Lf, det3] <;> ring
      · fin_cases r <;> simp [Wf, Lf, det3, stdBasis]
    · intro x y z
      rw [Za, Fin.sum_univ_five]; simp only [ZK]; simp [Wf, Lf, det3]; ring
    · intro v hv
      rw [Za, Fin.sum_univ_five] at hv; refine ⟨v 0, v 1, -v 1 - v 2, v 0+v 1+v 2+v 3, ?_⟩; intro r; simp only [ZK]; fin_cases r <;> simp [Wf, Lf, det3, stdBasis] <;> linarith
  · have Ε : ringDisc ZE = 1024 := by
      rw [ZQ ZE splitSextic YG, Zv]; show matDet 6 (Zr 2)*matDet 6 (Zr 2)*1 = 1024; rw [YI]; norm_num
    have Ψ : ringDisc ZF = 1048576 := by
      rw [ZQ ZF splitSextic YH, Zv]; show matDet 6 (Zr 4)*matDet 6 (Zr 4)*1 = 1048576; rw [YJ]; norm_num
    refine ⟨?_, ⟨ZE, ⟨YG, YI⟩, Ε, ?_⟩, ⟨ZF, ⟨YH, YJ⟩, Ψ, ?_, ?_⟩⟩
    · rintro ⟨d, hd⟩
      rw [Zv] at hd; have h : (1 : Int) = 4096*d ^ 3 := by rw [hd]; ring
      generalize d ^ 3 = u at h; omega
    · rintro ⟨d, hd⟩
      rw [Ε] at hd; have h : (1024 : Int) = 4096*d ^ 3 := by rw [hd]; ring
      generalize d ^ 3 = u at h; omega
    · rw [Ψ]; norm_num
    · rintro ⟨d, hd⟩
      rw [Ψ] at hd; have h : d ^ 3 = 256 := by nlinarith [hd]
      exact ZN d h
  · intro c p hp
    have Ω : ∀ j : Fin 6, inHyperplaneSubring c (λ i => hyperplaneBasisMat c p i j) := by
      intro j; rw [ZV c] at hp ⊢; exact YK _ _ _ _ _ j p hp
    refine ⟨⟨ZB c 1, λ x y hx hy => ⟨Zk c x y hx hy, ZS c x y hx hy⟩, ?_, ?_⟩, ?_⟩
    · rw [ZV c] at hp ⊢
      exact YL _ _ _ _ _ p hp
    · intro v
      have hv : matVec (hyperplaneBasisMat c p) v = λ i =>
          (((((hyperplaneBasisMat c p i 0*v 0)+hyperplaneBasisMat c p i 1*v 1) +
            hyperplaneBasisMat c p i 2*v 2)+hyperplaneBasisMat c p i 3*v 3) +
            hyperplaneBasisMat c p i 4*v 4)+hyperplaneBasisMat c p i 5*v 5 := by
        funext i; rw [Zc, Fin.sum_univ_six]
      rw [hv]
      have hm : ∀ j : Fin 6, inHyperplaneSubring c (λ i => hyperplaneBasisMat c p i j*v j) :=
        λ j => ZS c _ _ (Ω j) (ZB c (v j))
      exact Zk c _ _ (Zk c _ _ (Zk c _ _ (Zk c _ _ (Zk c _ _ (hm 0) (hm 1))
        (hm 2)) (hm 3)) (hm 4)) (hm 5)
    · constructor
      · intro h
        by_contra ο
        have Δ : ¬ (c 0 = true ∧ c 1 = true ∧ c 2 = true ∧ c 3 = true ∧ c 4 = true) := by
          rintro ⟨h0, h1, h2, h3, h4⟩; apply ο; intro i; fin_cases i; exacts [h0, h1, h2, h3, h4]
        obtain ⟨hx, hy, hz, hd⟩ := Yz _ _ _ _ _ Δ; rw [ZV c] at h; exact hd (Int.emod_eq_zero_of_dvd (h _ _ _ _ hx hy hz))
      · intro Λ r x y z hx hy hz
        have hc : c = λ _ => true := funext Λ; subst hc; rw [← Zz x hx, ← Zz y hy, ← Zz z hz]; exact ⟨_, Zs r _ _ _⟩
