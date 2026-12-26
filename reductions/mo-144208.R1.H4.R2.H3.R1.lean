import OMAReductions.R_mo_144208_R1_H4_R2

-- Credit: @ArcaneSgtPepper
-- MO 144208. This eliminates b = 4 and b = 5 and gives congruences
-- and two size tests for all higher exponents.
-- It uses the block congruences and power expansion from the parent
-- reduction by @bigdegenenergy. The initial midpoint bounds are shared
-- with the b = 3 argument in PR 375020. No computation outside Lean.

namespace OMA.R_mo_144208_R1_H4_R2_H3_R1

open Finset OMA.R_mo_144208_R1_H4_R2

/-- Outside the two exceptional residue classes, odd b requires matching parity. -/
def H1 : Prop :=
  ∀ a b c n : ℕ, 2 ≤ a → 7 ≤ b → Odd b → c%2 = a%2 →
    ¬ (2^a ∣ n-2 ∨ 2^a ∣ n+3) →
    a*b < c → c+1 < (a+1)*b → 5 ≤ n → (n%4 = 1 ∨ n%4 = 2) →
    n < (a+1)^(b-1) →
    (c+1)*n^((a+1)*b-c) ≤ (a+1)^b*(n+(c+1)) →
    (a+1)^b*n^(c-a*b) ≤ (n+(a+1))^b →
    (∀ p m : ℕ, p.Prime → ¬ p ∣ m → (p*m = n ∨ p*m = n+1) →
      ((p-1) ∣ a ↔ (p-1) ∣ c) ∧
      ((p-1) ∣ a → (-(m : ZMod p))^(b-1) = 1)) →
    (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c → False

/-- Outside the same classes, even b is twice an odd number. -/
def H2 : Prop :=
  ∀ a b c n : ℕ, 2 ≤ a → 6 ≤ b → b%4 = 2 → Even a → Odd c →
    ¬ (2^a ∣ n-2 ∨ 2^a ∣ n+3) →
    a*b < c → c+1 < (a+1)*b → 5 ≤ n → (n%4 = 1 ∨ n%4 = 2) →
    n < (a+1)^(b-1) →
    (c+1)*n^((a+1)*b-c) ≤ (a+1)^b*(n+(c+1)) →
    (a+1)^b*n^(c-a*b) ≤ (n+(a+1))^b →
    (∀ p m : ℕ, p.Prime → ¬ p ∣ m → (p*m = n ∨ p*m = n+1) →
      ((p-1) ∣ a ↔ (p-1) ∣ c) ∧
      ((p-1) ∣ a → (-(m : ZMod p))^(b-1) = 1)) →
    (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c → False

/-- The two exceptional residue classes contain all remaining multiples of four. -/
def H3 : Prop :=
  ∀ a b c n : ℕ, 0 < a → 6 ≤ b → (2^a ∣ n-2 ∨ 2^a ∣ n+3) →
    a*b < c → c+1 < (a+1)*b → 5 ≤ n → (n%4 = 1 ∨ n%4 = 2) →
    n < (a+1)^(b-1) →
    (c+1)*n^((a+1)*b-c) ≤ (a+1)^b*(n+(c+1)) →
    (a+1)^b*n^(c-a*b) ≤ (n+(a+1))^b →
    (∀ p m : ℕ, p.Prime → ¬ p ∣ m → (p*m = n ∨ p*m = n+1) →
      ((p-1) ∣ a ↔ (p-1) ∣ c) ∧
      ((p-1) ∣ a → (-(m : ZMod p))^(b-1) = 1)) →
    (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c → False

-- Choose the adjacent multiple of eight. Away from two exceptional
-- residue classes the extra endpoint term vanishes to the required order.
lemma choose_block (n : ℕ) (hn : 5 ≤ n) (hr : n % 4 = 1 ∨ n % 4 = 2) :
    ∃ r m N : ℕ, ∃ s : ℤ, 2 ≤ r ∧ Odd m ∧ N = 2^(r+1)*m ∧
      (((n = N+1 ∨ n = N+2) ∧ s = 1) ∨ ((n+2 = N ∨ n+3 = N) ∧ s = -1)) := by
  obtain ⟨N, hN, hs⟩ : ∃ N : ℕ, 8 ∣ N ∧ (n = N+1 ∨ n = N+2 ∨ n+2 = N ∨ n+3 = N) := by
    have : n%8 = 1 ∨ n%8 = 2 ∨ n%8 = 6 ∨ n%8 = 5 := by omega
    rcases this with h | h | h | h
    · exact ⟨n-1, by omega⟩
    · exact ⟨n-2, by omega⟩
    · exact ⟨n+2, by omega⟩
    · exact ⟨n+3, by omega⟩
  have hpos : N ≠ 0 := by omega
  have h3 : 3 ≤ padicValNat 2 N := (padicValNat_dvd_iff_le hpos).mp hN
  obtain ⟨m,hm⟩ := pow_padicValNat_dvd (p := 2) (n := N)
  have hodd : Odd m := by
    have hh : ¬ 2 ∣ m := by
      intro he
      apply pow_succ_padicValNat_not_dvd (p := 2) hpos
      rw [pow_succ]
      exact (mul_dvd_mul_left _ he).trans (dvd_of_eq hm.symm)
    exact Nat.odd_iff.mpr (by omega)
  let r := padicValNat 2 N - 1
  have hh : N = 2^(r+1)*m := by rwa [show r+1=padicValNat 2 N by unfold r; omega]
  by_cases h : n = N+1 ∨ n = N+2
  · exact ⟨r,m,N,1,by unfold r; omega,hodd,hh,Or.inl ⟨h,rfl⟩⟩
  · exact ⟨r,m,N,-1,by unfold r; omega,hodd,hh,Or.inr ⟨by omega,rfl⟩⟩

lemma endpoints {n N z e : ℕ} {s : ℤ}
    (hN : Even N)
    (hs : ((n = N+1 ∨ n = N+2) ∧ s = 1) ∨ ((n+2 = N ∨ n+3 = N) ∧ s = -1))
    (hz : n = N+1 ∨ n+2 = N ∨ z ≤ e) (hp : (2:ℤ)^z ∣ (N:ℤ)^e) :
    (∑ k ∈ range (n+1), (k:ℤ)^e) ≡
      (∑ k ∈ range N, (k:ℤ)^e) + s*(s+N)^e [ZMOD (2:ℤ)^z] := by
  have h0 : (N:ℤ)^e ≡ 0 [ZMOD (2:ℤ)^z] := Int.modEq_zero_iff_dvd.mpr hp
  have extra (u : ℕ) (hu : Even u) (he : z ≤ e) :
      (u:ℤ)^e ≡ 0 [ZMOD (2:ℤ)^z] := by
    apply Int.modEq_zero_iff_dvd.mpr
    exact (pow_dvd_pow _ he).trans (pow_dvd_pow_of_dvd
      (by exact_mod_cast (even_iff_two_dvd.mp hu : 2 ∣ u)) e)
  rcases hs with ⟨h|h,rfl⟩ | ⟨h|h,rfl⟩
  · rw [h,sum_range_succ,sum_range_succ,one_mul, Nat.cast_add, Nat.cast_one, add_comm (N:ℤ)]
    simpa using (h0.add_left (∑ k ∈ range N, (k:ℤ)^e)).add_right ((1+(N:ℤ))^e)
  · have hx := extra (N+2) (hN.add even_two) (by omega)
    rw [h,sum_range_succ,sum_range_succ,sum_range_succ,one_mul]
    apply (Int.add_modEq_left_iff.mpr (Int.modEq_zero_iff_dvd.mp hx)).trans
    rw [Nat.cast_add,Nat.cast_one,add_comm (N:ℤ)]
    simpa using (h0.add_left (∑ k ∈ range N, (k:ℤ)^e)).add_right ((1+(N:ℤ))^e)
  · rw [← h,sum_range_succ (f:=fun k : ℕ => (k:ℤ)^e) (n:=n+1)]
    push_cast
    rw [show -1 + ((n:ℤ)+2) = n+1 by ring]
    rw [show ∀ x y : ℤ, x+y+-1*y=x by intros;ring]
  · have hn : Even (n+1) := Nat.even_iff.mpr (by rw [Nat.even_iff] at hN; omega)
    have hx := extra (n+1) hn (by omega)
    rw [← h,sum_range_succ (f:=fun k : ℕ => (k:ℤ)^e) (n:=n+2),
      sum_range_succ (f:=fun k : ℕ => (k:ℤ)^e) (n:=n+1)]
    rw [show -1 + ((n+3:ℕ):ℤ) = ((n+2:ℕ):ℤ) by push_cast; ring]
    rw [show ∀ x y : ℤ, x+y+-1*y=x by intros;ring]
    exact (Int.add_modEq_left_iff.mpr (Int.modEq_zero_iff_dvd.mp hx)).symm

-- Square before comparing orders at 2 to handle either sign.
lemma exact_square {x s u : ℤ} {r : ℕ} (hr : 2 ≤ r) (hs : s = 1 ∨ s = -1)
    (hu : Odd u) (hx : x ≡ s + 2^r*u [ZMOD 2^(r+1)]) :
    ∃ w : ℤ, Odd w ∧ x^2 = 1 + 2^(r+1)*w := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hx
  let v := u - 2*k
  have hv : Odd v := by obtain ⟨l,hl⟩ := hu; exact ⟨l-k, by unfold v; linarith⟩
  have hx' : x = s + 2^r*v := by
    unfold v
    rw [pow_succ] at hk
    linarith only [hk]
  have h₄ : (4:ℤ) ∣ 2^r := pow_dvd_pow 2 hr
  obtain ⟨l,hl⟩ := h₄
  refine ⟨s*v + 2*l*v^2, ?_, ?_⟩
  · obtain ⟨j,hj⟩ := hv
    rcases hs with rfl|rfl
    · exact ⟨j+l*v^2, by linarith⟩
    · exact ⟨-j-1+l*v^2, by linarith⟩
  · rw [hx',pow_succ (2:ℤ) r,hl]
    rcases hs with rfl|rfl <;> ring

lemma linear_block (r m : ℕ) (_hr : 2 ≤ r) :
    (∑ k ∈ range (2^(r+1)*m), (k:ℤ)^1) ≡ (2:ℤ)^r*m [ZMOD 2^(r+1)] := by
  have h0 := sum_range_id_mul_two (2^(r+1)*m)
  by_cases h : m = 0
  · simp [h]
  have hp : 1 ≤ 2^(r+1)*m := by
    have : 0 < m := Nat.pos_of_ne_zero h
    exact Nat.succ_le_of_lt (by positivity)
  have hi := congrArg (fun n : ℕ => (n:ℤ)) h0
  rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hp] at hi
  push_cast at hi
  simp only [pow_one]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨m - (2:ℤ)^r*m^2,?_⟩
  rw [pow_succ (2:ℤ) r] at hi ⊢
  linarith only [hi]

lemma first_block (e r m : ℕ) (he : 0 < e) (hr : 2 ≤ r) (h : Even e ∨ e = 1) :
    (∑ k ∈ range (2^(r+1)*m), (k:ℤ)^e) ≡ (2:ℤ)^r*m [ZMOD 2^(r+1)] := by
  rcases h with h|rfl
  · exact even_sum_mod e he h m r
  · exact linear_block r m hr

lemma second_block (e r m : ℕ) (he : 0 < e) (hr : 2 ≤ r)
    (h : ¬(Even e ∨ e = 1)) :
    (∑ k ∈ range (2^(r+1)*m), (k:ℤ)^e) ≡ 0 [ZMOD (2:ℤ)^(r+2)] := by
  cases e with
  | zero => omega
  | succ d =>
    have hd : 0 < d := by omega
    have h₀ : Even d := by
      rw [Nat.even_iff]
      rw [Nat.even_iff] at h
      omega
    have hN : (2:ℤ)^(r+2) ∣ ((↑(2^(r+1)*m : ℕ)):ℤ)^(d+1) := by
      push_cast
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _
    refine (endpoint _ _ _ hN).symm.trans ?_
    apply ((odd_sum_mod d hd h₀ m r).of_dvd
      (pow_dvd_pow (2:ℤ) (by omega : r+2 ≤ 2*r+1))).trans
    exact Int.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)

-- At N = 2^(r+1) m with m odd, the square of the sum has the form
-- 1 + 2^(r+1) w. The residue of w distinguishes even exponents and 1
-- from odd exponents greater than 1.
lemma sign_pow (s : ℤ) (hs : s = 1 ∨ s = -1) (e : ℕ) :
    s*s^e = 1 ∨ s*s^e = -1 := by
  rw [← pow_succ']
  rcases hs with rfl|rfl
  · simp
  · exact neg_one_pow_eq_or ℤ _

lemma step_odd (s N : ℤ) (hs : s = 1 ∨ s = -1) (e : ℕ) (he : Odd e) :
    s*(s+N)^e ≡ 1 + N*(s*e) [ZMOD N^2] := by
  obtain ⟨u,rfl⟩ := he
  have h : s^2 = 1 := by rcases hs with rfl|rfl <;> decide
  have hu : s^(2*u) = 1 := by rw [pow_mul,h,one_pow]
  apply ((pow_linear s N (2*u)).mul_left s).trans
  rw [pow_succ s,hu]
  convert! Int.ModEq.refl (1 + N*(s*((2*u+1:ℕ):ℤ))) using 1
  linear_combination h

lemma parity_code {e n N m r : ℕ} {s : ℤ} (he : 0 < e)
    (hr : 2 ≤ r) (hm : Odd m) (hN : N = 2^(r+1)*m)
    (hs : ((n = N+1 ∨ n = N+2) ∧ s = 1) ∨ ((n+2 = N ∨ n+3 = N) ∧ s = -1))
    (hz : n = N+1 ∨ n+2 = N ∨ r+2 ≤ e) :
    ∃ w : ℤ, (∑ k ∈ range (n+1), (k:ℤ)^e)^2 = 1 + 2^(r+1)*w ∧
      ((Even e ∨ e = 1) ∧ Odd w ∨ ¬(Even e ∨ e = 1) ∧ w%4 = 2) := by
  have hp : (2:ℤ)^(r+1) ∣ (N:ℤ) := ⟨m,by rw [hN];push_cast;rfl⟩
  have hN₂ : Even N := even_iff_two_dvd.mpr (by
    rw [hN,pow_succ']
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hsign : s = 1 ∨ s = -1 := hs.imp And.right And.right
  have hm' : Odd (m:ℤ) := by exact_mod_cast hm
  by_cases h : Even e ∨ e = 1
  · have h0 := endpoints (z:=r+1) hN₂ hs (by omega) (hp.trans (dvd_pow_self _ he.ne'))
    have h1 := first_block e r m he hr h
    rw [← hN] at h1
    have h2 : s+(N:ℤ) ≡ s [ZMOD 2^(r+1)] := Int.add_modEq_left_iff.mpr hp
    have h3 := (h0.trans (h1.add ((h2.pow e).mul_left s)))
    rw [add_comm ((2:ℤ)^r*m)] at h3
    obtain ⟨w,hw,hx⟩ := exact_square hr (sign_pow s hsign e) hm' h3
    exact ⟨w,hx,Or.inl ⟨h,hw⟩⟩
  · have he' : Odd e := Nat.odd_iff.mpr (by rw [Nat.even_iff] at h; omega)
    have hp' : (2:ℤ)^(r+2) ∣ (N:ℤ)^2 :=
      (pow_dvd_pow _ (by omega : r+2 ≤ (r+1)*2)).trans
        (by rw [pow_mul];exact pow_dvd_pow_of_dvd hp 2)
    have h0 := endpoints hN₂ hs hz
      (hp'.trans (pow_dvd_pow _ (by omega : 2 ≤ e)))
    have h1 := second_block e r m he hr h
    rw [← hN] at h1
    have h2 := (step_odd s N hsign e he').of_dvd hp'
    have h3 := h0.trans (h1.add h2)
    rw [zero_add, hN] at h3
    push_cast at h3
    rw [mul_assoc ((2:ℤ)^(r+1))] at h3
    have ho : Odd ((m:ℤ)*(s*e)) := hm'.mul
      ((show Odd s by rcases hsign with rfl|rfl <;> norm_num).mul (by exact_mod_cast he'))
    obtain ⟨v,hv,hx⟩ := exact_square (r:=r+1) (by omega) (Or.inl rfl) ho h3
    refine ⟨2*v,?_,Or.inr ⟨h,?_⟩⟩
    · rw [hx,pow_succ (2:ℤ) (r+1),mul_assoc]
    · obtain ⟨j,hj⟩ := hv
      omega

-- Taking the b-th power multiplies this coefficient by b modulo four.
lemma raise_code {r b : ℕ} {u v : ℤ} (hr : 2 ≤ r) (hb : 0 < b)
    (he : (1 + 2^(r+1)*u)^b = 1 + 2^(r+1)*v) :
    v ≡ (b:ℤ)*u [ZMOD 4] := by
  cases b with
  | zero => omega
  | succ b =>
    have hd : (2:ℤ)^(r+1)*4 ∣ (2^(r+1)*u)^2 := by
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left
        (by rw [show (4:ℤ)=2^2 by decide,← pow_add]; exact pow_dvd_pow _ (by omega)) _
    have h := (pow_linear 1 ((2:ℤ)^(r+1)*u) b).of_dvd hd
    rw [he, one_pow, one_pow,mul_one,mul_left_comm ((b+1:ℕ):ℤ)] at h
    exact (h.add_left_cancel' 1).mul_left_cancel' (by positivity)

lemma code_cases {u v : ℤ} {a b c : ℕ} (hc : 2 ≤ c)
    (hu : ((Even a ∨ a = 1) ∧ Odd u ∨ ¬(Even a ∨ a = 1) ∧ u%4 = 2))
    (hv : ((Even c ∨ c = 1) ∧ Odd v ∨ ¬(Even c ∨ c = 1) ∧ v%4 = 2))
    (he : v ≡ (b:ℤ)*u [ZMOD 4]) :
    (Odd b ∧ ((Even a ∨ a = 1) ↔ Even c)) ∨
    (b%4 = 2 ∧ (Even a ∨ a = 1) ∧ Odd c) := by
  rw [Int.odd_iff] at hu hv
  simp only [Nat.odd_iff, Nat.even_iff] at hu hv ⊢
  have he' : v%4 = ((b:ℤ)%4 * (u%4))%4 :=
    (show v%4 = (b:ℤ)*u%4 from he).trans (Int.mul_emod _ _ _)
  have hu' : u%4 = 1 ∨ u%4 = 2 ∨ u%4 = 3 := by omega
  rcases hu' with h|h|h <;> rw [h] at he' <;> omega

lemma square_screen {n a b c N m r : ℕ} {s : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : a < c)
    (hr : 2 ≤ r) (hm : Odd m) (hN : N = 2^(r+1)*m)
    (hs : ((n = N+1 ∨ n = N+2) ∧ s = 1) ∨ ((n+2 = N ∨ n+3 = N) ∧ s = -1))
    (hz : n = N+1 ∨ n+2 = N ∨ r+2 ≤ a)
    (he : (∑ k ∈ Icc 1 n, k ^ a)^b = ∑ k ∈ Icc 1 n, k ^ c) :
    (Odd b ∧ ((Even a ∨ a = 1) ↔ Even c)) ∨
    (b%4 = 2 ∧ (Even a ∨ a = 1) ∧ Odd c) := by
  obtain ⟨u,hu,hu'⟩ := parity_code ha hr hm hN hs hz
  obtain ⟨v,hv,hv'⟩ := parity_code (e:=c) (n:=n) (by omega) hr hm hN hs (by omega)
  have he' : (∑ k ∈ range (n+1), (k:ℤ)^a)^b = ∑ k ∈ range (n+1), (k:ℤ)^c := by
    rw [target_sum ha n,target_sum (by omega : 0<c) n] at he
    have h := congrArg (fun z : ℕ => (z:ℤ)) he
    rw [Nat.cast_pow,cast_P,cast_P] at h
    exact h
  apply code_cases (by omega) hu' hv'
  apply raise_code hr hb
  rw [←hu, ←hv, ←pow_mul, mul_comm 2 b, pow_mul, he']

-- The parity alternatives and the exceptional range for b = 4.
lemma alternatives {n a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a < c)
    (hn : 5 ≤ n) (hr : n%4 = 1 ∨ n%4 = 2)
    (he : (∑ k ∈ Icc 1 n, k ^ a)^b = ∑ k ∈ Icc 1 n, k ^ c) :
    (Odd b ∧ ((Even a ∨ a = 1) ↔ Even c)) ∨
    (b%4 = 2 ∧ (Even a ∨ a = 1) ∧ Odd c) ∨
    (2^a ∣ n-2 ∨ 2^a ∣ n+3) := by
  obtain ⟨r,m,N,s,hr',hm,hN,hs⟩ := choose_block n hn hr
  by_cases h : n = N+1 ∨ n+2 = N ∨ r+2 ≤ a
  · exact (square_screen ha hb hc hr' hm hN hs h he).imp_right Or.inl
  · have hd : 2^a ∣ N := hN.symm ▸
      (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : a ≤ r+1)) m)
    right
    right
    rcases (show n-2 = N ∨ n+3 = N by omega) with h' | h'
    · exact Or.inl (h' ▸ hd)
    · exact Or.inr (h' ▸ hd)

lemma beyond {a : ℕ} (ha : 11 ≤ a) : (a+1)^3 + 3 ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ 2]
    have h : 11*a^2 ≤ a^3 := by
      rw [pow_succ' a 2]
      exact Nat.mul_le_mul_right _ ha
    nlinarith [Nat.mul_le_mul_right a ha]

lemma small_if_exceptional {a n : ℕ}
    (hn : 5 ≤ n) (h : n < (a+1)^3)
    (hres : 2^a ∣ n-2 ∨ 2^a ∣ n+3) : a ≤ 10 := by
  by_contra! ha
  have hb := beyond ha
  have hh : 2^a ≤ n+3 := by
    rcases hres with hd|hd
    · exact (Nat.le_of_dvd (by omega) hd).trans (by omega)
    · exact Nat.le_of_dvd (by omega) hd
  omega

-- Telescoping bounds at the two ends of each unit interval.
lemma tangent (a k : ℕ) : k^(a+1)+(a+1)*k^a ≤ (k+1)^(a+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := Nat.mul_le_mul_right (k+1) ih
    rw [pow_succ (k+1) (a+1), pow_succ k (a+1), pow_succ k a] at *
    nlinarith only [h, Nat.zero_le ((a+1)*k^a)]

lemma previous (a n : ℕ) : (a+1)*(∑ k ∈ Icc 1 n, k ^ a) ≤ (n+1)^(a+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), mul_add]
    exact (Nat.add_le_add_right ih _).trans (tangent a (n+1))

lemma end_tangent (a k : ℕ) : (k+1)^(a+1) ≤ k^(a+1)+(a+1)*(k+1)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := Nat.mul_le_mul_right k ih
    rw [pow_succ k (a+1), pow_succ (k+1) (a+1), pow_succ (k+1) a] at *
    nlinarith only [h, Nat.zero_le ((a+1)*(k+1)^a)]

lemma lower_sum (a n : ℕ) : n^(a+1) ≤ (a+1)*(∑ k ∈ Icc 1 n, k ^ a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), mul_add]
    exact (end_tangent a n).trans (Nat.add_le_add_right ih _)

lemma last_sum (c n : ℕ) :
    (c+1)*(∑ k ∈ Icc 1 n, k^c) ≤ (n+(c+1))*n^c := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),mul_add,add_mul (n+1) (c+1)]
    have h := previous c n
    rw [pow_succ'] at h
    exact Nat.add_le_add_right h _

lemma necessary_size {a b c n : ℕ} (hn : 0 < n)
    (hband : c+1 < (a+1)*b)
    (he : (∑ k ∈ Icc 1 n, k ^ a)^b = ∑ k ∈ Icc 1 n, k ^ c) :
    (c+1)*n^2 ≤ (a+1)^b*(n+(c+1)) := by
  have hl := Nat.pow_le_pow_left (lower_sum a n) b
  rw [←pow_mul,mul_pow,he] at hl
  have h : n^c*n^2 ≤ (a+1)^b*(∑ k ∈ Icc 1 n, k ^ c) := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right hn hband).trans hl
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < n^c)
  nlinarith only [Nat.mul_le_mul_left (c+1) h, Nat.mul_le_mul_left ((a+1)^b) (last_sum c n)]

lemma improve_size {a b c n : ℕ} (ha : 0 < a) (hb : 4 ≤ b)
    (hc : a*b < c) (hn : 0 < n)
    (h : (c+1)*n^2 ≤ (a+1)^b*(n+(c+1))) :
    n < (a+1)^(b-1) := by
  by_contra! hf
  have hA : (a+1)^3 ≤ n :=
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ b-1)).trans hf
  have hn' : 2*(a+1) < n := by
    have hsq := Nat.pow_le_pow_left (show 2 ≤ a+1 by omega) 2
    have hh := Nat.mul_le_mul_left (a+1) hsq
    nlinarith only [hA,hh,Nat.zero_le a]
  have hC : 2*(a+1) ≤ c+1 := by nlinarith
  have he : (a+1)^b ≤ (a+1)*n := by
    simpa only [← pow_succ',Nat.sub_add_cancel (show 1 ≤ b by omega)] using
      Nat.mul_le_mul_left (a+1) hf
  have hlast := h.trans (Nat.mul_le_mul_right (n+(c+1)) he)
  have hw : (c+1)*n ≤ (a+1)*(n+(c+1)) := by
    apply Nat.le_of_mul_le_mul_right _ hn
    linarith only [hlast]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (by omega : a+1 ≤ n)
  subst n
  have hq := Nat.mul_le_mul_right d hC
  nlinarith only [hq,hw,Nat.mul_lt_mul_of_pos_left hn' (show 0<a+1 by omega)]

-- Fifth powers. Every possible squared odd integer t^2 has residue 9
-- modulo 16. Check the nearest such number to the scaled polynomial
-- by integer square root. The two finite loops are checked by the kernel.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma grid {a w t : ℕ} (ha : 13 ≤ a) (ha' : a < 78400)
    (hw : w = (((90000*a+396000)*a+287400)*a+127560)*a+189089)
    (ht : t^2 % 16 = 9)
    (hd : Nat.dist w (112500*(t^2+4)) * (a+1) ≤ 2250000) : False := by
  let check := fun x : ℕ =>
    let p := (((90000*x+396000)*x+287400)*x+127560)*x+189089
    let z := 16*((p+1237500)/1800000)-7
    if 13 ≤ x ∧ Nat.dist p (112500*(z+4)) * (x+1) ≤ 2250000 then
      (Nat.sqrt z)^2 != z
    else true
  have all : (List.range 280).all (fun i =>
      (List.range 280).all (fun j => check (280*i+j))) = true := by
    unfold check
    decide +kernel
  have hi := List.all_eq_true.mp all (a/280) (List.mem_range.mpr (by omega))
  have hj := List.all_eq_true.mp hi (a%280) (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod] at hj
  have hl := (Nat.mul_le_mul_left (Nat.dist w (112500*(t^2+4)))
    (by omega : 14 ≤ a+1)).trans hd
  have hz : 16*((w+1237500)/1800000)-7 = t^2 := by
    unfold Nat.dist at hl
    omega
  unfold check at hj
  simp only [← hw,hz,ha,hd,and_self,if_true,Nat.sqrt_eq',bne_self_eq_false] at hj
  contradiction

-- The discrepancy equals 29 modulo 240. Therefore the bound on its
-- product with a+1 excludes all exponents beyond the finite search.
lemma off_grid {a w n : ℕ} (ha : 13 ≤ a)
    (hw : w = (((90000*a+396000)*a+287400)*a+127560)*a+189089)
    (hn : n%4 = 1 ∨ n%4 = 2)
    (hd : Nat.dist w (112500*((2*n+1)^2+4)) * (a+1) ≤ 2250000) : False := by
  have ht : (2*n+1)^2 % 16 = 9 := by
    obtain ⟨u,hu⟩ : ∃ u, 2*n+1 = 8*u+3 ∨ 2*n+1 = 8*u+5 :=
      ⟨n/4,by omega⟩
    rcases hu with h|h <;> rw [h] <;> ring_nf <;> omega
  have hw' : w%240 = 209 := by
    have h : a^2%2=a%2 := by
      rw [sq,Nat.mul_mod]
      rcases (show a%2=0 ∨ a%2=1 by omega) with h|h <;> rw [h]
    rw [hw]
    ring_nf
    omega
  have hh : 29 ≤ Nat.dist w (112500*((2*n+1)^2+4)) := by
    unfold Nat.dist
    omega
  have hb := (Nat.mul_le_mul_right (a+1) hh).trans hd
  exact grid ha (by omega) hw ht hd

-- Midpoint estimates. Compare the increments on [2k-1,2k+1] and sum
-- over k. Differentiating lowers the exponent by one.
private noncomputable abbrev cost (d : ℕ) : ℝ := d * ((d : ℝ) + 1) / 6

private noncomputable abbrev jump (d : ℕ) (x : ℝ) : ℝ := (x + 1)^d - (x - 1)^d

private noncomputable abbrev gap (d : ℕ) (x : ℝ) : ℝ :=
  jump (d+1) x - 2 * ((d : ℝ)+1) * x^d

lemma growing {f g : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => hg x (interior_subset hx))
  exact fun x hx => h0.trans (hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

lemma jump_deriv (d : ℕ) (x : ℝ) :
    HasDerivAt (jump (d+1)) (((d : ℝ) + 1) * jump d x) x := by
  have h := (((hasDerivAt_id' x).add_const (1 : ℝ)).pow (d+1)).sub
    (((hasDerivAt_id' x).sub_const (1 : ℝ)).pow (d+1))
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one] at h
  unfold jump
  rw [mul_sub]
  exact h

lemma pure_deriv (d : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ (d + 1)) (((d : ℝ) + 1) * x^d) x := by
  have h := (hasDerivAt_id' x).pow (d+1)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one] at h
  exact h

lemma gap_deriv (d : ℕ) (x : ℝ) :
    HasDerivAt (gap (d+1)) (((d : ℝ)+2) * gap d x) x := by
  have h := (jump_deriv (d+1) x).sub
    ((pure_deriv d x).const_mul (2 * (((d+1 : ℕ) : ℝ)+1)))
  convert! h using 1
  unfold gap
  push_cast
  ring

lemma cost_large (b : ℕ) : 1 ≤ cost (b+2) := by
  unfold cost
  push_cast
  nlinarith [show (0 : ℝ) ≤ b by positivity]

lemma gap_lo (b : ℕ) : ∀ x : ℝ, 0 ≤ x →
    0 ≤ gap (b+2) x - cost (b+2) * (2 * ((b : ℝ)+1)) * x^b := by
  induction b with
  | zero =>
    intro x _
    norm_num [gap, jump, cost]
    apply le_of_eq
    ring
  | succ b ih =>
    apply growing (g := fun x => ((b : ℝ) + 4) *
      (gap (b+2) x - cost (b+2) * (2 * ((b : ℝ)+1)) * x^b))
    · simp only [gap, jump, zero_add, zero_sub, one_pow, zero_pow (Nat.succ_ne_zero _),
        mul_zero, sub_zero]
      rcases neg_one_pow_eq_or ℝ (b+1+2+1) with e | e <;> rw [e] <;> norm_num
    · intro x
      have h := (gap_deriv (b+2) x).sub
        ((pure_deriv b x).const_mul (cost (b+1+2) * (2 * (((b+1 : ℕ) : ℝ)+1))))
      convert! h using 1
      unfold cost
      push_cast
      ring
    · exact fun x hx => mul_nonneg (by positivity) (ih x hx)

lemma gap_hi (b : ℕ) : ∀ x : ℝ, 0 ≤ x →
    0 ≤ cost (b+2) * jump (b+1) x - gap (b+2) x := by
  induction b with
  | zero =>
    intro x _
    norm_num [gap, jump, cost]
    apply le_of_eq
    ring
  | succ b ih =>
    apply growing (g := fun x => ((b : ℝ) + 4) *
      (cost (b+2) * jump (b+1) x - gap (b+2) x))
    · simp only [gap, jump, zero_add, zero_sub, one_pow, zero_pow (Nat.succ_ne_zero _),
        mul_zero, sub_zero]
      rw [show b+1+2+1 = b+1+1+2 by omega, pow_add (-1 : ℝ) (b+1+1) 2]
      rcases neg_one_pow_eq_or ℝ (b+1+1) with e | e
      · rw [e]
        norm_num
      · rw [e]
        norm_num
        linarith [cost_large (b+1)]
    · intro x
      have h := ((jump_deriv (b+1) x).const_mul (cost (b+1+2))).sub
        (gap_deriv (b+2) x)
      convert! h using 1
      unfold cost
      push_cast
      ring
    · exact fun x hx => mul_nonneg (by positivity) (ih x hx)

private abbrev S (d n : ℕ) := ∑ k ∈ Icc 1 n, k ^ d

lemma S_succ (d n : ℕ) : S d (n+1) = S d n + (n+1)^d :=
  sum_Icc_succ_top (by omega) _

private noncomputable abbrev T (n : ℕ) : ℝ := 2 * (n : ℝ) + 1

private noncomputable abbrev V (d n : ℕ) : ℝ :=
  2 * ((d : ℝ)+1) * 2^d * (S d n : ℝ)

lemma T_pos (n : ℕ) : 0 < T n := by unfold T; positivity

lemma V_step (d n : ℕ) :
    V d (n+1) = V d n + 2 * ((d : ℝ)+1) * (2*((n : ℝ)+1))^d := by
  unfold V
  rw [S_succ, mul_pow]
  push_cast
  ring

lemma jump_step (d n : ℕ) :
    jump d (2*((n : ℝ)+1)) = T (n+1)^d - T n^d := by
  unfold T jump
  push_cast
  rw [show 2 * ((n : ℝ)+1) - 1 = 2*n+1 by ring]

lemma control (b n : ℕ) :
    cost (b+2) * V b n ≤ T n ^ (b+2+1) - V (b+2) n ∧
    T n ^ (b+2+1) - V (b+2) n ≤ cost (b+2) * T n ^ (b+1) := by
  induction n with
  | zero =>
    simpa [T, V, S] using cost_large b
  | succ n ih =>
    have lo := gap_lo b (2*((n : ℝ)+1)) (by positivity)
    have hi := gap_hi b (2*((n : ℝ)+1)) (by positivity)
    unfold gap at lo hi
    rw [jump_step] at lo
    rw [jump_step, jump_step] at hi
    rw [V_step, V_step (b+2)]
    constructor
    · linarith only [lo,ih.1]
    · linarith only [hi,ih.2]

lemma weaker (b n : ℕ) :
    0 ≤ T n ^ (b+2+1) - V (b+2) n ∧
    T n ^ (b+2+1) - V (b+2) n ≤ cost (b+2) * T n ^ (b+1) :=
  ⟨le_trans (by unfold cost V; positivity) (control b n).1, (control b n).2⟩

private noncomputable abbrev ratio (d n : ℕ) : ℝ := V d n / T n ^ (d+1)

lemma scale (d n : ℕ) : ratio d n * T n ^ (d+1) = V d n :=
  div_mul_cancel₀ _ (pow_ne_zero _ (T_pos n).ne')

-- Two further terms. The coefficients 7/360 and 31/15120 are fixed
-- by the base cases of the two derivative inductions.
private noncomputable abbrev f4 (d : ℕ) : ℝ :=
  7/360 * ((d:ℝ)+1) * d * ((d:ℝ)-1) * ((d:ℝ)-2)

private noncomputable abbrev f6 (d : ℕ) : ℝ :=
  31/15120 * ((d:ℝ)+1) * d * ((d:ℝ)-1) * ((d:ℝ)-2) * ((d:ℝ)-3) * ((d:ℝ)-4)

private noncomputable abbrev err4 (b : ℕ) (x : ℝ) : ℝ :=
  gap (b+4) x - cost (b+4)*jump (b+3) x + f4 (b+4)*jump (b+1) x

private noncomputable abbrev err6 (b : ℕ) (x : ℝ) : ℝ :=
  f6 (b+6)*jump (b+1) x - err4 (b+2) x

lemma err4_next (b : ℕ) (x : ℝ) :
    HasDerivAt (err4 (b+1)) (((b:ℝ)+6) * err4 b x) x := by
  have h := ((gap_deriv (b+4) x).sub
    ((jump_deriv (b+3) x).const_mul (cost (b+1+4)))).add
      ((jump_deriv (b+1) x).const_mul (f4 (b+1+4)))
  convert! h using 1
  unfold err4 cost f4
  push_cast
  ring

lemma err6_next (b : ℕ) (x : ℝ) :
    HasDerivAt (err6 (b+1)) (((b:ℝ)+8) * err6 b x) x := by
  have h := ((jump_deriv (b+1) x).const_mul (f6 (b+1+6))).sub (err4_next (b+2) x)
  convert! h using 1
  unfold err6 f6
  push_cast
  ring

lemma end4 (b : ℕ) : 0 ≤ 1 - cost (b+4) + f4 (b+4) := by
  unfold cost f4
  push_cast
  linarith only [show (0:ℝ) ≤ b by positivity,show (0:ℝ) ≤ (b:ℝ)^2 by positivity,
    show (0:ℝ) ≤ (b:ℝ)^3 by positivity,show (0:ℝ) ≤ (b:ℝ)^4 by positivity]

lemma end6 (b : ℕ) : 1 - cost (b+6) + f4 (b+6) ≤ f6 (b+6) := by
  unfold cost f4 f6
  push_cast
  linarith only [show (0:ℝ) ≤ b by positivity,show (0:ℝ) ≤ (b:ℝ)^2 by positivity,
    show (0:ℝ) ≤ (b:ℝ)^3 by positivity,show (0:ℝ) ≤ (b:ℝ)^4 by positivity,
    show (0:ℝ) ≤ (b:ℝ)^5 by positivity,show (0:ℝ) ≤ (b:ℝ)^6 by positivity]

lemma err4_zero (b : ℕ) :
    err4 b 0 = (1 - cost (b+4) + f4 (b+4))*(1-(-1)^(b+1)) := by
  simp only [err4,gap,jump,zero_add,zero_sub,one_pow,zero_pow (Nat.succ_ne_zero _),mul_zero]
  rw [show b+4+1=b+1+4 by omega,pow_add (-1:ℝ) (b+1) 4,
      show b+3=b+1+2 by omega,pow_add (-1:ℝ) (b+1) 2]
  ring

lemma positive4 (b : ℕ) : ∀ x, 0 ≤ x → 0 ≤ err4 b x := by
  induction b with
  | zero =>
    intro x _
    apply le_of_eq
    norm_num [err4,gap,jump,cost,f4]
    ring
  | succ b ih =>
    apply growing _ (err4_next b)
    · exact fun x hx => mul_nonneg (by positivity) (ih x hx)
    · rw [err4_zero]
      apply mul_nonneg (end4 _)
      rcases neg_one_pow_eq_or ℝ (b+1+1) with h|h <;> rw [h] <;> norm_num

lemma positive6 (b : ℕ) : ∀ x, 0 ≤ x → 0 ≤ err6 b x := by
  induction b with
  | zero =>
    intro x _
    apply le_of_eq
    norm_num [err6,err4,gap,jump,cost,f4,f6]
    ring
  | succ b ih =>
    apply growing _ (err6_next b)
    · exact fun x hx => mul_nonneg (by positivity) (ih x hx)
    · rw [err6,err4_zero]
      simp only [jump,zero_add,zero_sub,one_pow]
      rw [show b+1+2+1=b+1+1+2 by omega,pow_add (-1:ℝ) (b+1+1) 2]
      rcases neg_one_pow_eq_or ℝ (b+1+1) with h|h <;> rw [h] <;>
        linarith only [end6 (b+1)]

-- Normalize at t = 2n+1. The second pair of bounds controls the error
-- after the fourth-order correction.
lemma sandwich (b n : ℕ) :
    0 ≤ T n^(b+7) - V (b+6) n - cost (b+6)*T n^(b+5) + f4 (b+6)*T n^(b+3) ∧
    T n^(b+7) - V (b+6) n - cost (b+6)*T n^(b+5) + f4 (b+6)*T n^(b+3)
      ≤ f6 (b+6)*T n^(b+1) := by
  induction n with
  | zero =>
    simpa only [T,Nat.cast_zero,mul_zero,zero_add,one_pow,V,S,Icc_eq_empty_of_lt
      (by decide : (0:ℕ) < 1),sum_empty,sub_zero,mul_one] using
        And.intro (end4 (b+2)) (end6 b)
  | succ n ih =>
    have h4 := positive4 (b+2) (2*((n:ℝ)+1)) (by positivity)
    have h6 := positive6 b (2*((n:ℝ)+1)) (by positivity)
    unfold err6 at h6
    unfold err4 gap at h4 h6
    rw [jump_step,jump_step,jump_step] at h4
    rw [jump_step,jump_step,jump_step,jump_step] at h6
    rw [V_step]
    constructor
    · linarith only [h4,ih.1]
    · linarith only [h6,ih.2]

lemma tight {d : ℕ} (hd : 6 ≤ d) (n : ℕ) :
    0 ≤ ratio d n ∧ ratio d n ≤ 1 ∧
    T n^2 * (1-ratio d n) ≤ cost d ∧
    0 ≤ (T n^2)^2*(1-ratio d n) - cost d*T n^2 + f4 d ∧
    ((T n^2)^2*(1-ratio d n) - cost d*T n^2 + f4 d) * T n^2 ≤ f6 d := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 6 b]
  have ht := T_pos n
  have h := sandwich b n
  have hs := scale (b+6) n
  have t1 : 0 < T n ^ (b+1) := by positivity
  have t3 : 0 < T n ^ (b+3) := by positivity
  have t5 : 0 < T n ^ (b+5) := by positivity
  have w : 0 ≤ T n ^ (b+7) - V (b+6) n ∧
      T n ^ (b+7) - V (b+6) n ≤ cost (b+6) * T n ^ (b+5) := weaker (b+4) n
  refine ⟨by unfold ratio V; positivity,?_,?_,?_,?_⟩
  · exact (div_le_iff₀ (by positivity : 0 < T n ^ (b+6+1))).mpr (by
      rw [one_mul]
      exact sub_nonneg.mp w.1)
  · apply le_of_mul_le_mul_right _ t5
    rw [show b+6+1=b+5+2 by omega,pow_add] at hs
    have w' := w.2
    rw [show b+7=b+5+2 by omega,pow_add _ _ 2] at w'
    linarith only [hs,w']
  · apply le_of_mul_le_mul_right _ t3
    rw [show b+6+1=b+3+4 by omega,pow_add] at hs
    have w' := h.1
    rw [show b+7=b+3+4 by omega,pow_add _ _ 4,show b+5=b+3+2 by omega,
      pow_add _ (b+3) 2] at w'
    linarith only [hs,w']
  · apply le_of_mul_le_mul_right _ t1
    rw [show b+6+1=b+1+6 by omega,pow_add] at hs
    have w' := h.2
    rw [show b+7=b+1+6 by omega,pow_add _ _ 6,show b+5=b+1+4 by omega,
      pow_add _ (b+1) 4,show b+3=b+1+2 by omega,pow_add _ (b+1) 2] at w'
    linarith only [hs,w']

-- Bound the fifth power of the first normalized sum.
lemma fifth_moment {z x D F G : ℝ} (hz : 0 < z)
    (hx : 0 ≤ x ∧ x ≤ 1 ∧ z*(1-x) ≤ D ∧
      0 ≤ z^2*(1-x)-D*z+F ∧ (z^2*(1-x)-D*z+F)*z ≤ G) :
    0 ≤ z*(z*(1-x^5)-5*D)+(5*F+10*D^2) ∧
    z*(z*(z*(1-x^5)-5*D)+(5*F+10*D^2)) ≤ 5*G+20*D*F+10*D^3 := by
  obtain ⟨hx,hx',hd,hf,hg⟩ := hx
  let u := z*(1-x)
  have hu0 : 0 ≤ u := mul_nonneg hz.le (sub_nonneg.mpr hx')
  have hu : u ≤ D := hd
  have hD : 0 ≤ D := hu0.trans hu
  have h₁ : 0 ≤ z*(z*(1-x^5) - 5*u)+10*u^2 := by
    rw [show z*(z*(1-x^5)-5*u)+10*u^2 =
      z^2*(1-x)^3*(6+3*x+x^2) by unfold u; ring]
    have := sub_nonneg.mpr hx'
    positivity
  have h₂ : z*(z*(z*(1-x^5)-5*u)+10*u^2) ≤ 10*u^3 := by
    have hh : 0 ≤ z^3*(1-x)^4*(4+x) := by positivity
    unfold u
    linarith only [hh]
  have hf' : 0 ≤ z*u-z*D+F := by unfold u;linarith only [hf]
  have hg' : z*(z*u-z*D+F) ≤ G := by unfold u;linarith only [hg]
  have h₃ : z*(D^2-u^2) ≤ 2*D*F := by
    have h₄ := mul_le_mul_of_nonneg_right
      (show D+u ≤ 2*D by linarith only [hu]) (mul_nonneg hz.le (sub_nonneg.mpr hu))
    linarith only [h₄, mul_nonneg hD hf']
  constructor
  · linarith only [h₁,hf',pow_le_pow_left₀ hu0 hu 2]
  · linarith only [h₂,h₃,hg',pow_le_pow_left₀ hu0 hu 3]

-- Put z=t^2, W=z(1-y), U=z(1-x^5), where z*x^5=K*y. Estimate
-- the residual after subtracting L and the next correction q/z.
lemma residual {H z y W U K L q D E F R : ℝ}
    (hH : 0 < H) (hz : 0 < z)
    (hw : 0 ≤ W) (hw' : W ≤ E) (hwy : W = z*(1-y))
    (he : (K-z)*y = W-U)
    (hL : L = E-5*D) (hq : q = L*E-F+R)
    (hE : E ≤ 9/2*H) (hF : F ≤ 13*H^2)
    (hl : 0 ≤ L) (hl' : L ≤ 7/2*H)
    (hq0 : 0 ≤ q) (hq' : q ≤ 3*H^2)
    (h₁ : 0 ≤ z*(W-E)+F) (h₂ : z*(z*(W-E)+F) ≤ 33*H^3)
    (h₃ : 0 ≤ z*(U-5*D)+R) (h₄ : z*(z*(U-5*D)+R) ≤ H^3) :
    -(48*H^3) ≤ z*y*(z*(K-z-L)-q) ∧ z*y*(z*(K-z-L)-q) ≤ 48*H^3 := by
  have hwq : W*q ≤ 9/2*H*(3*H^2) :=
    mul_le_mul (hw'.trans hE) hq' hq0 (by positivity)
  have hf : z*L*(W-E) ≥ -(7/2*H*(13*H^2)) := by
    have h := mul_le_mul_of_nonneg_right hl' (mul_nonneg hz.le (sub_nonneg.mpr hw'))
    have hh : z*(E-W) ≤ 13*H^2 := by linarith only [h₁,hF]
    linarith only [h,mul_le_mul_of_nonneg_left hh hH.le]
  have hi : z*y*(z*(K-z-L)-q) =
      z*(z*(W-E)+F) - z*(z*(U-5*D)+R) + z*L*(W-E) + W*q := by
    linear_combination z^2*he - (z*L+q)*hwy - z^2*hL - z*hq
  have hh := mul_nonneg (mul_nonneg hz.le hl) (sub_nonneg.mpr hw')
  constructor
  · linarith only [hi,hf,h₄,mul_nonneg hw hq0,mul_nonneg hz.le h₁,
      show 0 ≤ H^3 by positivity]
  · linarith only [hi,hh,hwq,h₂,mul_nonneg hz.le h₃,
      show 0 ≤ H^3 by positivity]

-- First bound z below and K-z above. Then replace q/z by q/K.
lemma locate {H z K D E F x y : ℝ} (hH : 196 ≤ H) (hz : 9*H ≤ z)
    (hK : 4/5*H^2 ≤ K) (hE : E ≤ 9/2*H) (hF : F ≤ 13*H^2)
    (hL : 3*H ≤ E-5*D)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hd : z*(1-x) ≤ D)
    (hw : z*(1-y) ≤ E) (hf : 0 ≤ z*(z*(1-y)-E)+F)
    (he : z*x^5 = K*y) :
    7/10*H^2 ≤ z ∧ 3/5*H^2 ≤ z*y ∧ 0 ≤ K-z ∧ K-z ≤ 5*H := by
  have hp : 0 < H := by linarith only [hH]
  have zp : 0 < z := by linarith only [hH,hz]
  have kp : 0 < K := by linarith only [hK,show 0 < H^2 by positivity]
  have hzy : K*y ≤ z := by
    rw [← he]
    exact mul_le_of_le_one_right zp.le (pow_le_one₀ hx hx')
  have half : 1/2 ≤ y := by
    apply le_of_mul_le_mul_left _ zp
    linarith only [hE,hz,hw]
  have h₁ : 2/5*H^2 ≤ z := by linarith only [hK,hzy,mul_le_mul_of_nonneg_left half kp.le]
  have hh : 196*H ≤ H^2 := by nlinarith only [hH,hp]
  have h₂ : 9/10 ≤ y := by
    apply le_of_mul_le_mul_left _ zp
    linarith only [hw,hE,h₁,hh,hp]
  have h₃ : 7/10*H^2 ≤ z := by
    linarith only [hK,hzy,mul_le_mul_of_nonneg_left h₂ kp.le,
      show 0 ≤ H^2 by positivity]
  have h₄ : 3/5*H^2 ≤ z*y := by
    linarith only [h₃,mul_le_mul_of_nonneg_left h₂ zp.le,show 0 ≤ H^2 by positivity]
  have h₅ : z*(1-x^5) ≤ 5*D := by
    have h := one_add_mul_le_pow (show -2 ≤ x-1 by linarith only [hx]) 5
    rw [show 1+(x-1)=x by ring] at h
    norm_num at h
    linarith only [hd,mul_le_mul_of_nonneg_left h zp.le]
  have h₆ : 5*D ≤ z*(1-y) := by
    apply le_of_mul_le_mul_left _ zp
    linarith only [hf,hF,mul_le_mul_of_nonneg_left hL zp.le,
      mul_le_mul_of_nonneg_left h₁ hp.le,mul_le_mul_of_nonneg_left hh hp.le,
      show 0 ≤ H^2 by positivity]
  have h₇ : z ≤ K := by
    apply le_of_mul_le_mul_right _ (by linarith only [half] : 0 < y)
    linarith only [h₅,h₆,he]
  have h₈ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₇)
  refine ⟨h₃,h₄,sub_nonneg.mpr h₇,?_⟩
  linarith only [he,h₈,hw,hE,hzy]

lemma divide_error {H z K L q y : ℝ}
    (hH : 0 < H) (hK : 4/5*H^2 ≤ K)
    (hz : 7/10*H^2 ≤ z) (hzy : 3/5*H^2 ≤ z*y)
    (h₀ : 0 ≤ K-z) (h₁ : K-z ≤ 5*H) (hq : 0 ≤ q) (hq' : q ≤ 3*H^2)
    (h : -(48*H^3) ≤ z*y*(z*(K-z-L)-q) ∧ z*y*(z*(K-z-L)-q) ≤ 48*H^3) :
    -(150*K) ≤ H*(K*(K-z-L)-q) ∧ H*(K*(K-z-L)-q) ≤ 150*K := by
  have zp : 0 < z := lt_of_lt_of_le (by positivity) hz
  have kp : 0 < K := lt_of_lt_of_le (by positivity) hK
  have yp : 0 < z*y := lt_of_lt_of_le (by positivity) hzy
  have hlo : -(80*H) ≤ z*(K-z-L)-q := by
    apply le_of_mul_le_mul_left _ yp
    linarith only [h.1,mul_le_mul_of_nonneg_left hzy hH.le]
  have hhi : z*(K-z-L)-q ≤ 80*H := by
    apply le_of_mul_le_mul_left _ yp
    linarith only [h.2,mul_le_mul_of_nonneg_left hzy hH.le]
  have hh : q*(K-z) ≤ 3*H^2*(5*H) := mul_le_mul hq' h₁ h₀ (by positivity)
  have hl := mul_le_mul_of_nonneg_left hz kp.le
  constructor
  · apply le_of_mul_le_mul_left _ zp
    linarith only [hl,mul_le_mul_of_nonneg_left hlo (show 0 ≤ H*K by positivity),
      mul_nonneg hH.le (mul_nonneg hq h₀),show 0 ≤ H^2*K by positivity]
  · apply le_of_mul_le_mul_left _ zp
    linarith only [hl,mul_le_mul_of_nonneg_left hhi (show 0 ≤ H*K by positivity),
      mul_le_mul_of_nonneg_left hh hH.le,mul_le_mul_of_nonneg_left hK (sq_nonneg H),
      show 0 ≤ H^2*K by positivity]

-- The resulting rational function is close to a quartic polynomial
-- with denominator 112500. Shifting a by 13 leaves nonnegative coefficients.
private noncomputable abbrev centre (a : ℕ) : ℝ := 4*((a:ℝ)+1)^5 / (5*(a:ℝ)+3)

private noncomputable abbrev leading (a : ℕ) : ℝ := cost (5*a+2)-5*cost a

private noncomputable abbrev second (a : ℕ) : ℝ :=
  leading a * cost (5*a+2) - f4 (5*a+2) + (5*f4 a + 10*(cost a)^2)

private noncomputable abbrev lattice (a : ℕ) : ℝ :=
  ((((90000*(a:ℝ)+396000)*a+287400)*a+127560)*a+189089)/112500 - 4

lemma central_lower (a : ℕ) : 4/5 * (((a:ℝ)+1)^2)^2 ≤ centre a := by
  unfold centre
  rw [le_div_iff₀ (by positivity)]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2400000 in
lemma bounds_poly {a : ℕ} (ha : 13 ≤ a) :
    let H := ((a:ℝ)+1)^2
    cost (5*a+2) ≤ 9/2 * H ∧
    f4 (5*a+2) ≤ 13 * H^2 ∧
    3*H ≤ leading a ∧ leading a ≤ 7/2 * H ∧
    0 ≤ second a ∧ second a ≤ 3 * H^2 ∧
    f6 (5*a+2) ≤ 33 * H^3 ∧
    5*f6 a + 20*cost a*f4 a + 10*(cost a)^3 ≤ H^3 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  dsimp only
  unfold second leading cost f4 f6
  push_cast
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    apply sub_nonneg.mp <;> ring_nf <;> positivity

set_option maxHeartbeats 3000000 in
lemma compare_poly {a : ℕ} (ha : 13 ≤ a) :
    -(6*centre a) ≤ ((a:ℝ)+1)*(centre a*(centre a-leading a-lattice a)-second a) ∧
    ((a:ℝ)+1)*(centre a*(centre a-leading a-lattice a)-second a) ≤ 6*centre a := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  unfold second leading centre lattice cost f4
  push_cast
  constructor <;> field_simp <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

-- In total, the distance from t^2 to that polynomial is at most 20/(a+1).
lemma combine {z A K L q p : ℝ} (hA : 14 ≤ A) (hK : 0 < K)
    (h₁ : -(150*K) ≤ A^2*(K*(K-z-L)-q) ∧ A^2*(K*(K-z-L)-q) ≤ 150*K)
    (h₂ : -(6*K) ≤ A*(K*(K-L-p)-q) ∧ A*(K*(K-L-p)-q) ≤ 6*K) :
    -20 ≤ (z-p)*A ∧ (z-p)*A ≤ 20 := by
  have hp : 0 < A := by linarith only [hA]
  have hk := mul_le_mul_of_nonneg_right hA hK.le
  have ht := mul_pos hp hK
  constructor
  · apply le_of_mul_le_mul_left _ ht
    linarith only [h₁.2,mul_le_mul_of_nonneg_left h₂.1 hp.le,hk,hK]
  · apply le_of_mul_le_mul_left _ ht
    linarith only [h₁.1,mul_le_mul_of_nonneg_left h₂.2 hp.le,hk,hK]

lemma main_estimate {a n : ℕ} (ha : 13 ≤ a) (hz : 9*((a:ℝ)+1)^2 ≤ T n^2)
    (he : T n^2 * (ratio a n)^5 = centre a * ratio (5*a+2) n) :
    -20 ≤ (T n^2-lattice a)*((a:ℝ)+1) ∧ (T n^2-lattice a)*((a:ℝ)+1) ≤ 20 := by
  let H := ((a:ℝ)+1)^2
  let z := T n^2
  let x := ratio a n
  let y := ratio (5*a+2) n
  let D := cost a
  let E := cost (5*a+2)
  let F := f4 (5*a+2)
  let U := z*(1-x^5)
  let W := z*(1-y)
  let L := leading a
  let K := centre a
  have hA : 14 ≤ (a:ℝ)+1 := by linarith [show 13 ≤ (a:ℝ) by exact_mod_cast ha]
  have hH : 196 ≤ H := by
    unfold H
    nlinarith only [hA]
  have hp : 0 < H := lt_of_lt_of_le (by norm_num) hH
  have zp : 0 < z := by have := T_pos n; unfold z; positivity
  obtain ⟨hE,hF,hL,hL',hq,hq',hg,hs⟩ := bounds_poly ha
  have hx := tight (d:=a) (by omega) n
  have hy := tight (d:=5*a+2) (by omega) n
  have hu := fifth_moment zp hx
  have hw : 0 ≤ W := mul_nonneg zp.le (sub_nonneg.mpr hy.2.1)
  have hw' : W ≤ E := hy.2.2.1
  have hw₁ : 0 ≤ z*(W-E)+F := by
    unfold W E F y z
    linarith only [hy.2.2.2.1]
  have hw₂ : z*(z*(W-E)+F) ≤ 33*H^3 := by
    unfold W E F H y z
    linarith only [hy.2.2.2.2,hg]
  have hr : (K-z)*y = W-U := by
    unfold W U x y K z
    linarith only [he]
  have hk := central_lower a
  obtain ⟨hz',hzy,hd,hd'⟩ := locate hH hz hk hE hF hL hx.1 hx.2.1 hx.2.2.1 hw' hw₁ he
  have herr := residual hp zp hw hw' rfl hr
    (show L = E-5*D by rfl)
    (show second a = L*E-F+(5*f4 a+10*(cost a)^2) by rfl)
    hE hF (show 0 ≤ L from le_trans (by positivity : 0 ≤ 3*H) hL)
    hL' hq hq' hw₁ hw₂ hu.1 (hu.2.trans hs)
  exact combine hA (lt_of_lt_of_le (by positivity) hk)
    (divide_error hp hk hz' hzy hd hd' hq hq' herr) (compare_poly ha)

-- The only large-exponent case left by the parity test is c = 5a+2.
lemma grows {n A : ℕ} (hn : 5 ≤ n) (hA : 14 ≤ A)
    (h : A^5*n^2 ≤ (n+A)^5) : 3*A < 2*n := by
  by_contra! hlow
  by_cases h₁ : 10 ≤ n
  · have h₂ := Nat.pow_le_pow_left (by omega : 2*(n+A) ≤ 5*A) 5
    have h₃ := Nat.mul_le_mul_left (A^5) (Nat.pow_le_pow_left h₁ 2)
    nlinarith only [h,h₂,h₃,show 0<A^5 by positivity]
  · have h₂ := Nat.pow_le_pow_left (by omega : 3*(n+A) ≤ 5*A) 5
    have h₃ := Nat.mul_le_mul_left (A^5) (Nat.pow_le_pow_left hn 2)
    nlinarith only [h,h₂,h₃,show 0<A^5 by positivity]

lemma fifth_start {a n : ℕ} (ha : 13 ≤ a) (hn : 5 ≤ n) (he : S a n ^5 = S (5*a+2) n) :
    9*((a:ℝ)+1)^2 ≤ T n^2 := by
  have hu := Nat.pow_le_pow_left (last_sum a n) 5
  change ((a+1)*S a n)^5 ≤ _ at hu
  rw [mul_pow,he,mul_pow,← pow_mul, Nat.mul_comm a 5] at hu
  have hm : n^(5*a+2) ≤ S (5*a+2) n := single_le_sum
    (f:=fun k : ℕ => k^(5*a+2)) (fun _ _ => Nat.zero_le _)
    (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  have hl := (Nat.mul_le_mul_left ((a+1)^5) hm).trans hu
  rw [pow_add, mul_left_comm ((a+1)^5), mul_comm (_^5) (n^(5*a))] at hl
  have ht := grows hn (by omega : 14 ≤ a+1)
    (Nat.le_of_mul_le_mul_left hl (pow_pos (by omega) _))
  have hr : 3*((a:ℝ)+1) < 2*n := by exact_mod_cast ht
  unfold T
  nlinarith only [hr,show 0 ≤ (n:ℝ) by positivity,show 0 ≤ (a:ℝ) by positivity]

lemma fifth_relation {a n : ℕ} (he : S a n ^5 = S (5*a+2) n) :
    T n^2 * (ratio a n)^5 = centre a * ratio (5*a+2) n := by
  have hv : (V a n)^5 = centre a * V (5*a+2) n := by
    unfold V centre
    rw [←he,pow_add (2:ℝ) (5*a) 2, Nat.mul_comm 5 a,pow_mul]
    push_cast
    field_simp
    ring
  have ht := T_pos n
  apply mul_right_cancel₀ (show (T n^(a+1))^5 ≠ 0 by positivity)
  calc
    _ = T n^2 * (V a n)^5 := by rw [mul_assoc,←mul_pow,scale]
    _ = _ := by
      rw [hv,←scale (5*a+2),←pow_mul,show (a+1)*5=(5*a+2+1)+2 by omega,
        pow_add _ (5*a+2+1)]
      ring

lemma no_middle_fifth {a n : ℕ} (ha : 13 ≤ a) (hn : 5 ≤ n)
    (hr : n%4=1 ∨ n%4=2) (he : S a n ^ 5 = S (5*a+2) n) : False := by
  have hh := main_estimate ha (fifth_start ha hn he) (fifth_relation he)
  let w := (((90000*a+396000)*a+287400)*a+127560)*a+189089
  apply off_grid (w:=w) ha rfl hr
  have hl : lattice a = (w:ℝ)/112500 - 4 := by unfold w lattice; push_cast; rfl
  rw [hl] at hh
  unfold T at hh
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  rcases le_total w (112500*((2*n+1)^2+4)) with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h]
    push_cast
    linarith only [hh.2]
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h]
    push_cast
    linarith only [hh.1]

-- Close the two cases. The finite ranges are checked by rolling integer sums.
lemma linear_size {A n M : ℕ} (hM : 0 < M)
    (h : M*n^2 ≤ A*(n+M)) :
    n ≤ A/M + M := by
  by_contra! h'
  have hb : A/M < n-M := by omega
  have hu := (Nat.div_lt_iff_lt_mul hM).mp hb
  rw [Nat.sub_mul] at hu
  have h₁ : A + M*M < n*M := by omega
  have h₂ : A < n*M := by omega
  nlinarith only [Nat.mul_le_mul_right n h₁.le,
    Nat.mul_lt_mul_of_pos_right h₂ hM,h]

lemma fifth_cut (a : ℕ) (ha : 13 ≤ a) :
    (a+1)^5 + (5*a+2)*(5*a+7) < (5*a+2)*2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ 2]
    have h : (a+1+1)^5 + (5*(a+1)+2)*(5*(a+1)+7) ≤
        2*((a+1)^5 + (5*a+2)*(5*a+7)) := by
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ha
      linarith only [Nat.zero_le u,Nat.zero_le (u^2),Nat.zero_le (u^3),
        Nat.zero_le (u^4),Nat.zero_le (u^5)]
    linarith only [h,ih,Nat.zero_le (2^a)]

lemma fifth_limit {n a c : ℕ} (hc : a*5 < c) (hc' : c+1 < (a+1)*5)
    (hn : 5 ≤ n)
    (he : (∑ k ∈ Icc 1 n, k^a)^5 = ∑ k ∈ Icc 1 n, k^c) :
    n ≤ (a+1)^5/(5*a+2) + (5*a+4) := by
  have ht := linear_size (by omega : 0<c+1) (necessary_size (by omega) hc' he)
  have hl := Nat.div_le_div_left (by omega : 5*a+2 ≤ c+1)
    (by omega : 0 < 5*a+2) (a:=(a+1)^5)
  omega

lemma fifth_limits {n a : ℕ} (hn : 5 ≤ n)
    (hu : n ≤ (a+1)^5/(5*a+2) + (5*a+4))
    (hr : 2^a ∣ n-2 ∨ 2^a ∣ n+3) : a ≤ 12 := by
  have hs : 2^a ≤ n+3 := by
    rcases hr with hd|hd
    · exact (Nat.le_of_dvd (by omega) hd).trans (by omega)
    · exact Nat.le_of_dvd (by omega) hd
  by_contra! ha
  have hq : 2^a ≤ (a+1)^5/(5*a+2) + (5*a+7) := by omega
  have hw := Nat.mul_le_mul_left (5*a+2) hq
  rw [mul_add] at hw
  exact (not_le_of_gt (fifth_cut a ha))
    (hw.trans (Nat.add_le_add_right (Nat.mul_div_le _ _) _))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
lemma finite_cases {a b c n L : ℕ} (ha : 1 ≤ a) (hn : 2 ≤ n) (hn' : n ≤ L)
    (h : (b = 4 ∧ a ≤ 10 ∧ L = (a+1)^3 ∧ (c = 4*a+1 ∨ c = 4*a+2)) ∨
      (b = 5 ∧ a ≤ 12 ∧ L = (a+1)^5/(5*a+2) + (5*a+4) ∧
        (c = 5*a+1 ∨ c = 5*a+2 ∨ c = 5*a+3))) :
    (∑ k ∈ Icc 1 n, k ^ a)^b ≠ ∑ k ∈ Icc 1 n, k ^ c := by
  let walk : ℕ → ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
      (fun _ _ _ => true) (fun _ recur k p q =>
        let s := p+(k+1)^a
        let t := q+(k+1)^c
        (s^b != t) && recur (k+1) s t)
  have checked : walk L 1 1 1 = true := by
    unfold walk
    rcases h with ⟨rfl,ha',rfl,h|h⟩ | ⟨rfl,ha',rfl,h|h|h⟩ <;>
      subst c <;> interval_cases a <;> decide +kernel
  have sound (r k : ℕ) (hv : walk r k (∑ i ∈ Icc 1 k, i^a) (∑ i ∈ Icc 1 k, i^c) = true)
      (hkn : k < n) (hnk : n ≤ k+r) :
      (∑ i ∈ Icc 1 n, i^a)^b ≠ ∑ i ∈ Icc 1 n, i^c := by
    induction r generalizing k with
    | zero => omega
    | succ r ih =>
      have h : (((∑ i ∈ Icc 1 (k+1), i^a)^b != ∑ i ∈ Icc 1 (k+1), i^c) &&
          walk r (k+1) (∑ i ∈ Icc 1 (k+1), i^a) (∑ i ∈ Icc 1 (k+1), i^c)) = true := by
        rw [sum_Icc_succ_top (by omega : 1 ≤ k+1),sum_Icc_succ_top (by omega : 1 ≤ k+1)]
        exact hv
      rw [Bool.and_eq_true] at h
      by_cases h' : n = k+1
      · rw [h']
        exact bne_iff_ne.mp h.1
      · exact ih (k+1) h.2 (by omega) (by omega)
  exact sound L 1 (by simpa using checked) (by omega) (by omega)

lemma no_fourth {n a c : ℕ} (ha : 0 < a)
    (hc : a*4 < c) (hc' : c+1 < (a+1)*4)
    (hn : 5 ≤ n) (hr : n%4=1 ∨ n%4=2)
    (he : (∑ k ∈ Icc 1 n, k^a)^4 = ∑ k ∈ Icc 1 n, k^c) : False := by
  have hs : n < (a+1)^3 := improve_size ha (by decide) hc (by omega)
    (necessary_size (by omega) hc' he)
  rcases alternatives ha (by decide) (by omega) hn hr he with h|h|h
  · exact (by decide : ¬ Odd 4) h.1
  · omega
  · have hx := small_if_exceptional hn hs h
    exact finite_cases ha (by omega) hs.le (Or.inl ⟨rfl,hx,rfl,by omega⟩) he

lemma no_fifth {n a c : ℕ} (ha : 0 < a)
    (hc : a*5 < c) (hc' : c+1 < (a+1)*5)
    (hn : 5 ≤ n) (hr : n%4=1 ∨ n%4=2)
    (he : (∑ k ∈ Icc 1 n, k^a)^5 = ∑ k ∈ Icc 1 n, k^c) : False := by
  have hl := fifth_limit hc hc' hn he
  by_cases h : a ≤ 12
  · exact finite_cases ha (by omega) hl (Or.inr ⟨rfl,h,rfl,by omega⟩) he
  rcases alternatives ha (by decide) (by omega) hn hr he with h₁|h₁|h₁
  · have hh := h₁.2
    simp only [Nat.even_iff] at hh
    obtain rfl : c = 5*a+2 := by omega
    exact no_middle_fifth (by omega : 13 ≤ a) hn hr he
  · omega
  · exact h (fifth_limits hn hl h₁)

-- Keep both bounds for the remaining exponents.
lemma band_bounds {a b c n : ℕ} (ha : 0 < a) (hb : 4 ≤ b)
    (hc : a*b < c) (hc' : c+1 < (a+1)*b) (hn : 5 ≤ n)
    (he : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c) :
    n < (a+1)^(b-1) ∧
    (c+1)*n^((a+1)*b-c) ≤ (a+1)^b*(n+(c+1)) ∧
    (a+1)^b*n^(c-a*b) ≤ (n+(a+1))^b := by
  have hp : 0 < n := by omega
  refine ⟨improve_size ha hb hc hp (necessary_size hp hc' he),?_,?_⟩
  · have hl := Nat.pow_le_pow_left (lower_sum a n) b
    rw [← pow_mul,mul_pow,he] at hl
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp c)
    rw [mul_assoc (c+1),←pow_add,Nat.sub_add_cancel (by omega)]
    linarith only [Nat.mul_le_mul_left (c+1) hl, Nat.mul_le_mul_left ((a+1)^b) (last_sum c n)]
  · have hu := Nat.pow_le_pow_left (last_sum a n) b
    rw [mul_pow,he,mul_pow,← pow_mul] at hu
    have hm : n^c ≤ ∑ k ∈ Icc 1 n, k^c := single_le_sum
      (f:=fun k : ℕ => k^c) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨hp,le_rfl⟩)
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp (a*b))
    rw [mul_assoc ((a+1)^b),←pow_add,Nat.sub_add_cancel hc.le]
    exact (Nat.mul_le_mul_left _ hm).trans hu

theorem main : H1 → H2 → H3 → OMA.R_mo_144208_R1_H4_R2.H3 := by
  intro h₁ h₂ h₃ a b c n ha hb hc hc' hn _ hr hp he
  by_cases h4 : b = 4
  · subst b
    exact no_fourth ha hc hc' hn hr he
  by_cases h5 : b = 5
  · subst b
    exact no_fifth ha hc hc' hn hr he
  have hb' : 6 ≤ b := by omega
  obtain ⟨hl,hu,hd⟩ := band_bounds ha hb hc hc' hn he
  by_cases h : 2^a ∣ n-2 ∨ 2^a ∣ n+3
  · exact h₃ a b c n ha hb' h hc hc' hn hr hl hu hd hp he
  have ha' : 2 ≤ a := by
    by_contra! h'
    obtain rfl : a = 1 := by omega
    rw [pow_one] at h
    omega
  rcases alternatives ha (by omega) (by nlinarith) hn hr he with h₀|h₀|h₀
  · have ho := h₀.1
    have hm := h₀.2
    rw [Nat.odd_iff] at ho
    simp only [Nat.even_iff] at hm
    exact h₁ a b c n ha' (by omega) h₀.1 (by omega) h hc hc' hn hr hl hu hd hp he
  · exact h₂ a b c n ha' hb' h₀.1 (h₀.2.1.resolve_right (by omega)) h₀.2.2
      h hc hc' hn hr hl hu hd hp he
  · exact h h₀

end OMA.R_mo_144208_R1_H4_R2_H3_R1
