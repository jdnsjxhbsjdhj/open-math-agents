import OMAReductions.R_oeis_a373443_R3

-- Reduction oeis-a373443.R3.H2.R1 of step oeis-a373443.R3.H2
-- Credit: @MonMothma1ABY

/-!
# Bounding the hexagonal exceptions by two simultaneous residue tests and a sieve

Source: https://oeis.org/A373443
Source: https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf
Source: https://github.com/lefttosolve2/open-math-agents/pull/368903
Source: https://github.com/ddanila/lefttosolve/blob/8991408e4d560b67ed5bcda6adb63251f7278dcb/problems/a373443/README.md
Source: https://github.com/aliromman/math/blob/b325e32dd14577d5003da8e1ffe3e99246e917a5/conjectures/PracticalPolygons/Practicals.lean#L18-L66

Somu and Tran, Conjecture 13 (hexagonal case), and Duc Van Khanh Tran's OEIS entry.
Lean statement by darealpandaboi. Thanks to Ali Romman for the divisor multiplier
argument and ddanila for the congruence approach. See also ordinarybob's small
range work (note 3139996) and the earlier lifting arguments in #362135, #367453
and #367472. The parent uses the certificate of Blueteeth0711 (#131393), following
ehsanmok (#87301) and Ciphore (#86822), for the last exception itself.

We handle the initial range by a kernel calculation. The remaining hypotheses
do not mention practical numbers or the exceptional set. H1 asks for a short
factor certificate only after a row passes both signed congruence filters.
H2 excludes a common residue across the primes and selected products of two
primes. H3 excludes the simultaneous restrictions at fixed nonzero roots.
No external analytic estimate or run of the sieve is invoked in this file.
-/

namespace OMA.R_oeis_a373443_R3_H2_R1
open Finset OMA.S_oeis_a373443 OMA.R_oeis_a373443_R3.HexLift

/-- A row passing the congruence filters must have a witness given by a
list of positive factors. At each position, the factor is bounded by twice
the product of its predecessors. The empty product is one. -/
def H1 : Prop :=
  let Passes (n B k t : ℕ) : Prop :=
    (∀ (D s p j : ℕ) (i : ℤ), (∃ a : ℕ, D = 2^a) → B = D*s → 0 < s →
      0 < p → p ≤ 2*D → (j : ℤ) = k + D*i →
      j*(2*j-1) < n → n ≤ j*(2*j-1) + 2*(D*p)^2 →
      ¬ (p : ℤ) ∣ 2*(s : ℤ)*t - (i*(4*k-1+2*(D : ℤ)*i)-s)) ∧
    (∀ D x v p i j : ℕ, (∃ a : ℕ, D = 2^a) → 0 < p → p ≤ 2*D →
      D*v = n - x*(2*x-1) → j = x+i*D →
      j*(2*j-1) < n → n ≤ 2*(D*p)^2 →
      v % p ≠ (i*(4*x+2*D*i-1)) % p)
  ∀ e B n k t : ℕ, 16 ≤ e → e ≤ 27 → B = 2^e →
    2*B^2 ≤ n → n < 8*B^2 → k < B → n = k*(2*k-1) + B*(2*t+1) →
    (2*t+1).Prime → B ≤ t → t < 2*k+B → Passes n B k t →
    ∃ j A : ℕ, 0 < A ∧ n = A+j*(2*j-1) ∧
      ∃ factors : List ℕ, factors.prod = A ∧
        ∀ (l : List ℕ) (b : ℕ) (r : List ℕ),
          factors = l ++ b :: r → 1 ≤ b ∧ b ≤ 2*l.prod

/-- No common k survives all of the binary windows. For a prime q and a
product pq the same k must work even when different D are used. -/
def H2 : Prop :=
  ∀ n : ℕ, 2^57 ≤ n → n < 2^86 → ¬
  (∃ k : ℕ, k < 2^25 ∧ ∀ e : ℕ, e ≤ 24 → ∀ D : ℕ, D = 2^e →
      ∀ q : ℕ, Odd q →
      ((q.Prime ∧ q ≤ 2*D) ∨
        ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p < r ∧ q = p*r ∧ p ≤ 2*D ∧ r ≤ 2*D*p) →
      n ≤ 4*(D*q)^2 →
      IsSquare (8*(n : ZMod q)+1) →
      (n ≤ 2*(D*q)^2 ∧ ∃ v : ℕ, q*v + 4*k ≡ 1 [MOD 2*D] ∧
        q*v < 4*(D*q) ∧ 8*n+1 ≤ (4*(D*q) - q*v)^2) ∨
      (2*(D*q)^2 ≤ n ∧ ∃ u : ℕ, q*u+1 ≡ 4*k [MOD 4*D] ∧
        (q*u)^2 ≤ 8*(n-2*(D*q)^2) ∧ 8*n+1 ≤ (q*u+4*(D*q))^2))

/-- No integer in the last range has both properties. At each fixed
nonzero root z the single residue up to sign must work at every scale. -/
def H3 : Prop :=
  ∀ n : ℕ, 2^86 ≤ n → n < 2^183 → ¬ (
  (∀ p q D : ℕ, p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
    (∃ e : ℕ, D = 2^e) → p ≤ 2*D → q ≤ 2*D*p →
    n ≤ 2*(D*p*q)^2 → ∀ z : ZMod p, z ≠ 0 →
    z^2 = 8*(n : ZMod p)+1 → IsSquare (8*(n : ZMod q)+1) →
    ∃ m : ℕ, 0 < m ∧ m < p ∧ 8*n+1 ≤ (4*D*q*(p-m)-1)^2 ∧
      ((2*D*q*m : ZMod p) = z ∨ (2*D*q*m : ZMod p) = -z)) ∧
  (∀ q : ℕ, Odd q → 1 < q → 2*q^4 ≤ n → ¬ q^2 ∣ 8*n+1))

lemma too_large {n j L : ℕ}
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (lp : 0<L) (mu : ∀ m : ℕ, m < 2*L → ∃ s ⊆ L.divisors, ∑ d ∈ s, d = m)
    (pos : 0 < n) (high : n ≤ 2*L^2) (eq : j*(2*j-1) ≡ n [MOD L]) :
    1 ≤ j ∧ 8*n+1 ≤ (4*j-1)^2 := by
  have hj : n ≤ j*(2*j-1) := by
    by_contra! hlt
    obtain ⟨t,et⟩ := (Nat.modEq_iff_dvd' hlt.le).mp eq
    have tp : 0<t := Nat.pos_of_mul_pos_left (et ▸ Nat.sub_pos_of_lt hlt)
    have small : t ≤ 2*L := by
      apply Nat.le_of_mul_le_mul_left _ lp
      have : L*t ≤ n := by omega
      linarith
    have hc := extend_cover tp small mu
    exact fail ⟨L*t,j,⟨by positivity, fun m hm => hc m (by omega)⟩,by omega⟩
  have p : 1 ≤ j := by by_contra! h; simp [show j = 0 by omega] at hj; omega
  have hf : 4*j-1+1 = 4*j := by omega
  refine ⟨p, ?_⟩
  have ht := congrArg (fun x : ℕ => x^2) hf
  linarith only [hf, ht, hex_poly j, hj]

/-- Two successive divisor-cover extensions allow a composite odd modulus.
The two positive factors may be composite and may share divisors. -/
lemma two_factor_cover {D q a b : ℕ} (hd : ∃ e : ℕ, D = 2^e)
    (fac : q = a*b) (ha : 0 < a) (ma : a ≤ 2*D) (hb : 0 < b) (mb : b ≤ 2*D*a) :
    ∀ m : ℕ, m < 2*(D*q) → ∃ s ⊆ (D*q).divisors, ∑ d ∈ s, d = m := by
  obtain ⟨e,rfl⟩ := hd
  rw [fac, ← mul_assoc (2^e) a b]
  rw [mul_assoc] at mb
  exact extend_cover hb mb (extend_cover ha ma (binary_cover e))

/-- Both the sum and the difference of reflected indices must fit.
This gives a test on the actual root of the discriminant as well as the modulus. -/
lemma coupled {D M n k : ℕ} (hn : n ∈ S) (hd : ∃ e : ℕ, D=2^e)
    (hk : k*(2*k-1) ≡ n [MOD D]) (mo : Odd M)
    (cv : ∀ m : ℕ, m < 2*(D*M) → ∃ s ⊆ (D*M).divisors, ∑ d ∈ s, d = m)
    (high : n ≤ 2*(D*M)^2) (sq : IsSquare (8*(n : ZMod M)+1)) :
    ∃ v t : ℕ, M*v + 4*k ≡ 1 [MOD 2*D] ∧
      (2*D*t)^2 ≡ 8*n+1 [MOD M] ∧
      2*D*t+5 ≤ M*v ∧ M*v + 2*D*t < 4*D*M ∧
      8*n+1 ≤ (4*D*M - (M*v+2*D*t))^2 := by
  obtain ⟨a,b,ha,hb,hs⟩ := WBox.reflect_pair mo sq
  have co : D.Coprime M := by
    obtain ⟨e,rfl⟩ := hd
    exact (Nat.coprime_two_left.mpr mo).pow_left e
  have dpos : 0 < D := by obtain ⟨e, rfl⟩ := hd; positivity
  have lift (z : ℕ) (hz : z*(2*z-1) ≡ n [MOD M]) :
      ∃ j : ℕ, j ≡ k [MOD D] ∧ j ≡ z [MOD M] ∧ j<D*M ∧ 1 ≤ j ∧ 8*n+1 ≤ (4*j-1)^2 := by
    obtain ⟨i,ik,iz⟩ := Nat.chineseRemainder co k z
    have hi := Nat.mod_modEq i (D*M)
    have jk := (hi.of_dvd (dvd_mul_right D M)).trans ik
    have jz := (hi.of_dvd (dvd_mul_left M D)).trans iz
    have eq := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨(hex_congr jk).trans hk,(hex_congr jz).trans hz⟩
    exact ⟨_,jk,jz,Nat.mod_lt _ (Nat.mul_pos dpos mo.pos),too_large hn.2 (Nat.mul_pos dpos mo.pos) cv hn.1 high eq⟩
  obtain ⟨j,jk,jx,lj,pj,uj⟩ := lift a ha
  obtain ⟨r,rk,ry,lr,pr,ur⟩ := lift b hb
  have sum := ((jx.add ry).mul_left 2).trans hs
  have shift : 1 ≡ 4*(D*M)+1 [MOD M] := by
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (by simp only [Nat.add_sub_cancel]; exact dvd_mul_of_dvd_right (dvd_mul_left M D) 4)
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (by omega : 2*(j+r) ≤ 4*(D*M)+1)).mp (sum.trans shift)
  have eq : M*u+2*(j+r)=4*(D*M)+1 := by omega
  have vm : M*u + 4*k ≡ 1 [MOD 2*D] := by
    have h := ((jk.add rk).mul_left' 2).symm.add_left (M*u)
    rw [show 2*(k+k)=4*k by omega, eq] at h
    exact h.trans ((Nat.modEq_iff_dvd' (by omega : 1 ≤ 4*(D*M)+1)).mpr (by
      refine ⟨2*M, ?_⟩
      rw [Nat.add_sub_cancel]
      ring)).symm
  refine ⟨u, ?_⟩
  have finish (s l : ℕ) (ss : s ≤ l) (sl : l < D*M) (ps : 1 ≤ s)
      (asq : 8*n+1 ≤ (4*s-1)^2) (de : s ≡ l [MOD D])
      (sum' : 2*(s+l) ≡ 1 [MOD M]) (eq' : M*u+2*(s+l)=4*(D*M)+1)
      (hc : l*(2*l-1) ≡ n [MOD M]) :
      ∃ t : ℕ, M*u + 4*k ≡ 1 [MOD 2*D] ∧ (2*D*t)^2 ≡ 8*n+1 [MOD M] ∧
      2*D*t+5 ≤ M*u ∧ M*u + 2*D*t < 4*D*M ∧
      8*n+1 ≤ (4*D*M - (M*u+2*D*t))^2 := by
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' ss).mp de
    have h1 : D*t+s=l := by omega
    have h2 : 2*D*t+2*(s+l)=4*l := by linarith
    have h3 := sum'.symm.add_left (2*D*t)
    rw [h2] at h3
    have h4 : 2*D*t ≡ 4*l-1 [MOD M] := by
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 4*l)]
      exact h3
    have e : 4*l-1+1=4*l := by omega
    have e2 : (4*l-1+1)^2=(4*l)^2 := by rw [e]
    have f : (4*l-1)^2=8*(l*(2*l-1))+1 := by linarith only [e,e2,hex_poly l]
    refine ⟨t,vm,?_,?_,?_,?_⟩
    · apply (h4.pow 2).trans
      rw [f]
      exact (hc.mul_left 8).add_right 1
    · linarith only [h1,eq',sl]
    · linarith only [h1,eq',ps]
    · have g : 4*D*M-(M*u+2*D*t)=4*s-1 := by
        rw [mul_assoc 4 D M, mul_assoc 2 D t]; omega
      rwa [g]
  rcases le_total j r with e|e
  · exact finish j r e lr pj uj (jk.trans rk.symm) sum eq ((hex_congr ry).trans hb)
  · rw [add_comm j r] at sum eq
    exact finish r j e lj pr ur (rk.trans jk.symm) sum eq ((hex_congr jx).trans ha)

/-- For a modulus L with 2L² ≤ n ≤ 8L², reflected CRT indices leave a
remainder above 2L², but their shifts by L already reach n. Each index
must use the other binary lift modulo 2D, fixing the sum modulo 2D. -/
lemma low_both {D q n k : ℕ} (hn : n ∈ S) (hd : ∃ e : ℕ, D = 2^e)
    (hk : k*(2*k-1) ≡ n [MOD 2*D]) (qo : Odd q) (hq : 1 < q)
    (cv : ∀ m : ℕ, m < 2*(D*q) → ∃ s ⊆ (D*q).divisors, ∑ d ∈ s, d = m)
    (low : 2*(D*q)^2 ≤ n) (hnup : n ≤ 8*(D*q)^2) (sq : IsSquare (8*(n : ZMod q)+1)) :
    ∃ u : ℕ, q*u+1 ≡ 4*k [MOD 4*D] ∧ (q*u)^2 ≤ 8*(n-2*(D*q)^2) ∧
      8*n+1 ≤ (q*u+4*(D*q))^2 := by
  have co : D.Coprime q := by
    obtain ⟨e,rfl⟩ := hd
    exact (Nat.coprime_two_left.mpr qo).pow_left e
  have dp : 0 < D := by obtain ⟨e,rfl⟩ := hd; positivity
  have lp := Nat.mul_pos dp qo.pos
  have short {L : ℕ} (hl : 0 < L)
      (cover : ∀ m : ℕ, m < 2*L → ∃ s ⊆ L.divisors, ∑ d ∈ s, d = m)
      (j : ℕ) (eq : j*(2*j-1) ≡ n [MOD L]) (small : j*(2*j-1) < n) :
      j*(2*j-1) < n-2*L^2 := by
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' small.le).mp eq
    have tp : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ Nat.sub_pos_of_lt small)
    have big : 2*L < t := by
      by_contra! le
      have hc := extend_cover tp le cover
      exact hn.2 ⟨L*t,j,⟨Nat.mul_pos hl tp,fun m hm => hc m (by omega)⟩,by omega⟩
    have gap := Nat.mul_lt_mul_of_pos_left big hl
    have he : L*t+j*(2*j-1) = n := by omega
    exact Nat.lt_sub_of_add_lt (by linarith only [gap,he])
  have lift (z : ℕ) (hz : z*(2*z-1) ≡ n [MOD q]) :
      ∃ j : ℕ, j+D ≡ k [MOD 2*D] ∧ j ≡ z [MOD q] ∧ j*(2*j-1) < n-2*(D*q)^2 ∧
        n ≤ (j+D*q)*(2*(j+D*q)-1) := by
    obtain ⟨i,ik,iz⟩ := Nat.chineseRemainder co k z
    let j := i % (D*q)
    have hj : j < D*q := Nat.mod_lt _ lp
    have hi : j ≡ i [MOD D*q] := Nat.mod_modEq _ _
    have jk := (hi.of_dvd (dvd_mul_right D q)).trans ik
    have jz := (hi.of_dvd (dvd_mul_left q D)).trans iz
    have eq := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨(hex_congr jk).trans (hk.of_dvd (dvd_mul_left D 2)),(hex_congr jz).trans hz⟩
    have small : j*(2*j-1) < n := by
      apply lt_of_lt_of_le _ low
      have hj2 : j^2 < (D*q)^2 := Nat.pow_lt_pow_left hj (by decide)
      linarith only [hex_poly j,hj2,Nat.zero_le j]
    have ne : ¬ j ≡ k [MOD 2*D] := by
      intro same
      have eq2 := (Nat.modEq_and_modEq_iff_modEq_mul
        ((Nat.coprime_two_left.mpr qo).mul_left co)).mp
        ⟨(hex_congr same).trans hk,(hex_congr jz).trans hz⟩
      rw [mul_assoc] at eq2
      have cv2 := extend_cover (by decide : 0 < 2) (by omega : 2 ≤ 2*(D*q)) cv
      rw [mul_comm (D*q) 2] at cv2
      have cut := short (Nat.mul_pos (by decide : 0 < 2) lp) cv2 j eq2 small
      rw [mul_pow] at cut
      omega
    have flip : j+D ≡ k [MOD 2*D] := by
      have h : j+D*((k/D + j/D)%2) ≡ k [MOD D*2] := by
        refine ((Nat.mod_modEq _ 2).mul_left' D |>.add_left _).trans ?_
        have he : j+D*(k/D+j/D) = k+D*2*(j/D) := by
          have hmod : j%D = k%D := jk
          have h1 := Nat.mod_add_div j D
          have h2 := Nat.mod_add_div k D
          rw [mul_add,mul_assoc D 2,mul_left_comm D 2,two_mul (D*_)]
          omega
        rw [he]
        simp [Nat.ModEq]
      rw [mul_comm D 2] at h
      rcases (show (k/D+j/D)%2 = 0 ∨ (k/D+j/D)%2 = 1 by omega) with ht|ht
      · exact (ne (by simpa [ht] using h)).elim
      · simpa [ht] using h
    refine ⟨j,flip,jz,short lp cv j eq small,?_⟩
    by_contra! h
    have odd : q ≡ 1 [MOD 2] := by
      obtain ⟨t,ht⟩ := qo
      unfold Nat.ModEq
      omega
    have add : j+D*q ≡ k [MOD 2*D] := by
      have ho := (odd.mul_left' D).add_left j
      rw [mul_one, mul_comm D 2] at ho
      exact ho.trans flip
    have addq : j+D*q ≡ z [MOD q] := by
      exact (show j+D*q ≡ j [MOD q] by simp [Nat.ModEq]).trans jz
    have eq2 := (Nat.modEq_and_modEq_iff_modEq_mul
      ((Nat.coprime_two_left.mpr qo).mul_left co)).mp
      ⟨(hex_congr add).trans hk,(hex_congr addq).trans hz⟩
    rw [mul_assoc] at eq2
    have cv2 := extend_cover (by decide : 0 < 2) (by omega : 2 ≤ 2*(D*q)) cv
    rw [mul_comm (D*q) 2] at cv2
    have cut := short (Nat.mul_pos (by decide : 0 < 2) lp) cv2 _ eq2 h
    rw [mul_pow] at cut
    omega
  obtain ⟨x,y,hx,hy,hxy⟩ := WBox.reflect_pair qo sq
  obtain ⟨j,jk,jx,hj,sj⟩ := lift x hx
  obtain ⟨r,rk,ry,hr,sr⟩ := lift y hy
  have sum := ((jx.add ry).mul_left 2).trans hxy
  have pos : 1 ≤ 2*(j+r) := by
    by_contra! h
    unfold Nat.ModEq at sum
    rw [show 2*(j+r)=0 by omega, Nat.zero_mod, Nat.mod_eq_of_lt hq] at sum
    omega
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' pos).mp sum.symm
  have eu : q*u+1 = 2*(j+r) := by omega
  refine ⟨u,?_,?_,?_⟩
  · rw [eu,show 4*k = 2*(k+k) by omega]
    have pair := jk.add rk
    rw [show j+D+(r+D) = j+r+2*D by omega] at pair
    have pair' : j+r ≡ k+k [MOD 2*D] := by simpa [Nat.ModEq] using pair
    rw [show 4*D = 2*(2*D) by omega]
    exact pair'.mul_left' 2
  · let b := max j r
    have hb : b*(2*b-1) < n-2*(D*q)^2 := by
      rcases le_total j r with h|h
      · simpa only [b,max_eq_right h] using hr
      · simpa only [b,max_eq_left h] using hj
    have bound : q*u ≤ 4*b-1 := by unfold b; omega
    have h1 : 4*b-1+1 = 4*b := by unfold b; omega
    have h2 : (4*b-1+1)^2 = (4*b)^2 := by rw [h1]
    have hb' : b*(2*b-1)+1 ≤ n-2*(D*q)^2 := hb
    exact (Nat.pow_le_pow_left bound 2).trans (by linarith only [h1,h2,hex_poly b,hb'])
  · let a := min j r + D*q
    have ha : n ≤ a*(2*a-1) := by
      rcases le_total j r with h|h
      · simpa only [a,min_eq_left h] using sj
      · simpa only [a,min_eq_right h] using sr
    have bound : 4*a-1 ≤ q*u+4*(D*q) := by unfold a; omega
    have h1 : 4*a-1+1 = 4*a := by unfold a; omega
    have h2 : (4*a-1+1)^2 = (4*a)^2 := by rw [h1]
    exact le_trans (by linarith only [h1,h2,hex_poly a,ha]) (Nat.pow_le_pow_left bound 2)

/-- The small-square-divisor criterion of @ddanila for A373443.
A root modulo q lifts automatically to a hexagonal root modulo q². -/
lemma square_disc {n q : ℕ} (odd : Odd q) (hq : 1 < q)
    (sq : q^2 ∣ 8*n+1) (large : 2*q^4 ≤ n) : n ∉ S := by
  intro hn
  have qp := odd.pos
  -- Choose the largest binary D with 2(Dq)² ≤ n.
  let x := n / (2*q^2)
  let e := Nat.log 4 x
  let D := 2^e
  have dp : 0 < D := by unfold D; positivity
  have xp : 1 ≤ x := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*q^2)).mpr
    rw [one_mul]
    exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right qp (by decide : 2 ≤ 4))).trans large
  have esq : 4^e = D^2 := by
    unfold D
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, mul_comm, pow_mul]
  have low : 2*(D*q)^2 ≤ n := by
    have h := (Nat.le_div_iff_mul_le (by positivity : 0 < 2*q^2)).mp
      (Nat.pow_log_le_self 4 (by omega : x ≠ 0))
    change 4^e * (2*q^2) ≤ n at h
    rw [esq] at h
    linarith only [h]
  have up : n < 2*(2*D*q)^2 := by
    have h := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*q^2)).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 4) x)
    change n < 4^(e+1) * (2*q^2) at h
    rw [pow_succ, esq] at h
    linarith only [h]
  have small : q ≤ 2*D := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left (Nat.mul_le_mul_right q h.le) 2
    linarith only [up, large, h1]
  have cv := extend_cover qp (show q ≤ 2*(D*q) from
    small.trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right D qp)))
    (extend_cover qp small (binary_cover e))
  have high : n ≤ 2*(D*q*q)^2 := by
    apply up.le.trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    rw [mul_assoc, mul_comm 2]
    exact Nat.mul_le_mul_left (D*q) hq
  -- CRT below Dq, even though the final congruence is modulo Dq².
  have co : D.Coprime q := (Nat.coprime_two_left.mpr odd).pow_left e
  obtain ⟨k,_,hk⟩ := hex_root n e
  obtain ⟨a,ha⟩ : ∃ a : ℕ, 4*a ≡ 1 [MOD q] := by
    obtain ⟨v,hv⟩ := odd
    have h : 1 ≡ 2*(v+1) [MOD q] :=
      (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [show 2*(v+1)-1=q by omega])
    exact ⟨(v+1)^2, by simpa [mul_pow] using (h.symm.pow 2)⟩
  obtain ⟨i,ik,ia⟩ := Nat.chineseRemainder co k a
  let j := i % (D*q)
  have hj : j < D*q := Nat.mod_lt _ (Nat.mul_pos dp qp)
  have ij : j ≡ i [MOD D*q] := Nat.mod_modEq _ _
  have jk := (ij.of_dvd (dvd_mul_right D q)).trans ik
  have ja := (ij.of_dvd (dvd_mul_left q D)).trans ia
  have h4 : 4*j ≡ 1 [MOD q] := (ja.mul_left 4).trans ha
  have jp : 1 ≤ 4*j := by
    by_contra! h
    unfold Nat.ModEq at h4
    rw [show 4*j = 0 by omega, Nat.zero_mod, Nat.mod_eq_of_lt hq] at h4
    omega
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' jp).mp h4.symm
  have he : 4*j = q*t+1 := by omega
  have disc : 8*(j*(2*j-1))+1 = (q*t)^2 := by
    have h2 : (4*j)^2 = (q*t+1)^2 := by rw [he]
    linarith only [hex_poly j, he, h2]
  have root : j*(2*j-1) ≡ n [MOD q^2] := by
    have co8 : (q^2).Coprime 8 := by
      rw [show (8 : ℕ) = 2^3 by decide]
      exact ((Nat.coprime_two_left.mpr odd).symm.pow_left 2).pow_right 3
    apply Nat.ModEq.cancel_left_of_coprime co8
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
    rw [disc, mul_pow]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr sq).symm
  have root' := (Nat.modEq_and_modEq_iff_modEq_mul (co.pow_right 2)).mp
    ⟨(hex_congr jk).trans hk,root⟩
  rw [pow_two, ← mul_assoc] at root'
  have bound := (too_large hn.2 (by positivity : 0 < D*q*q) cv hn.1 high root').2
  have lim := Nat.pow_le_pow_left (show 4*j-1 ≤ 4*(D*q) by omega) 2
  linarith only [low, bound, lim]

/-- One binary root for all scales, independent of q. Either sign uses
the same k, with the stronger modulus available below the threshold. -/
theorem binary_windows {n : ℕ} (hn : n ∈ S) (E : ℕ) :
    ∃ k : ℕ, k < 2^(E+1) ∧ ∀ e : ℕ, e ≤ E → ∀ D : ℕ, D=2^e →
      ∀ q : ℕ, Odd q → 1<q →
      (∀ m : ℕ, m < 2*(D*q) → ∃ s ⊆ (D*q).divisors, ∑ d ∈ s, d = m) →
      n ≤ 8*(D*q)^2 →
      IsSquare (8*(n : ZMod q)+1) →
      (n ≤ 2*(D*q)^2 ∧ ∃ v : ℕ, q*v + 4*k ≡ 1 [MOD 2*D] ∧
        q*v < 4*(D*q) ∧ 8*n+1 ≤ (4*(D*q) - q*v)^2) ∨
      (2*(D*q)^2 ≤ n ∧ ∃ u : ℕ, q*u+1 ≡ 4*k [MOD 4*D] ∧
        (q*u)^2 ≤ 8*(n-2*(D*q)^2) ∧ 8*n+1 ≤ (q*u+4*(D*q))^2) := by
  obtain ⟨k,ks,hk⟩ := hex_root n (E+1)
  refine ⟨k,ks,?_⟩
  intro e he D hd q qo hq cv hnup sq
  have div : 2*D ∣ 2^(E+1) := by
    rw [hd,mul_comm,←pow_succ]
    exact pow_dvd_pow 2 (Nat.succ_le_succ he)
  have hk2 := hk.of_dvd div
  have dy : ∃ i : ℕ, D=2^i := ⟨e,hd⟩
  rcases le_total n (2*(D*q)^2) with h|h
  · obtain ⟨v,t,hv,_,_,bound,top⟩ := coupled hn dy
      (hk2.of_dvd (dvd_mul_left D 2)) qo cv h sq
    rw [mul_assoc 4 D q] at bound top
    exact Or.inl ⟨h,v,hv,by omega,top.trans
      (Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.le_add_right _ _) _) 2)⟩
  · exact Or.inr ⟨h,low_both hn dy hk2 qo hq cv h hnup sq⟩

/-- Use the two signs at the anchor p, keeping both the binary and q roots
fixed. The difference of the indices is D*q times a positive displacement.
The smaller index gives an upper bound on that displacement. -/
lemma shared_anchor {n p q D : ℕ} (hn : n ∈ S)
    (hp : p.Prime) (hq : q.Prime) (po : Odd p) (qo : Odd q) (ne : p ≠ q)
    (hd : ∃ e : ℕ, D = 2^e) (lp : p ≤ 2*D) (lq : q ≤ 2*D*p)
    (high : n ≤ 2*(D*p*q)^2) (z : ZMod p) (nz : z ≠ 0)
    (hz : z^2 = 8*(n : ZMod p)+1) (sq : IsSquare (8*(n : ZMod q)+1)) :
    ∃ m : ℕ, 0 < m ∧ m < p ∧ 8*n+1 ≤ (4*D*q*(p-m)-1)^2 ∧
      ((2*D*q*m : ZMod p) = z ∨ (2*D*q*m : ZMod p) = -z) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have dp : 0 < D := by obtain ⟨e,rfl⟩ := hd; positivity
  have cop {a : ℕ} (oa : Odd a) : D.Coprime a := by
    obtain ⟨e,rfl⟩ := hd
    exact (Nat.coprime_two_left.mpr oa).pow_left e
  have co : (D*q).Coprime p :=
    (cop po).mul_left ((Nat.coprime_primes hp hq).mpr ne).symm
  have cv := extend_cover hq.pos (show q ≤ 2*(D*p) by rwa [← mul_assoc])
    (extend_cover hp.pos lp (show ∀ m : ℕ, m < 2*D →
      ∃ s ⊆ D.divisors, ∑ d ∈ s, d = m from by
        obtain ⟨e,rfl⟩ := hd
        exact binary_cover e))
  rw [mul_right_comm D p q] at cv high
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k*(2*k-1) ≡ n [MOD D*q] := by
    obtain ⟨x,hx⟩ : ∃ x : ℕ, x*(2*x-1) ≡ n [MOD D] := by
      obtain ⟨e,rfl⟩ := hd
      obtain ⟨x,_,hx⟩ := hex_root n e
      exact ⟨x,hx⟩
    obtain ⟨y,hy⟩ := odd_root n q qo sq
    obtain ⟨k,kx,ky⟩ := Nat.chineseRemainder (cop qo) x y
    exact ⟨k,(Nat.modEq_and_modEq_iff_modEq_mul (cop qo)).mp
      ⟨(hex_congr kx).trans hx,(hex_congr ky).trans hy⟩⟩
  have lift (a : ℕ) (ha : a*(2*a-1) ≡ n [MOD p]) :
      ∃ j : ℕ, j ≡ k [MOD D*q] ∧ j ≡ a [MOD p] ∧ j < D*q*p ∧
        8*n+1 ≤ (4*j-1)^2 := by
    obtain ⟨i,ik,ia⟩ := Nat.chineseRemainder co k a
    have hi := Nat.mod_modEq i (D*q*p)
    have jk := (hi.of_dvd (dvd_mul_right (D*q) p)).trans ik
    have ja := (hi.of_dvd (dvd_mul_left p (D*q))).trans ia
    have eq := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨(hex_congr jk).trans hk,(hex_congr ja).trans ha⟩
    have pos := Nat.mul_pos (Nat.mul_pos dp hq.pos) hp.pos
    exact ⟨_,jk,ja,Nat.mod_lt _ pos,(too_large hn.2 pos cv hn.1 high eq).2⟩
  obtain ⟨a,b,ha,hb,hab⟩ := WBox.reflect_pair (n := n) po
    (show IsSquare (8*(n : ZMod p)+1) from ⟨z, by rw [← hz, pow_two]⟩)
  obtain ⟨i,ik,ia,iu,ibd⟩ := lift a ha
  obtain ⟨j,jk,jb,ju,jbd⟩ := lift b hb
  have sum := ((ia.add jb).mul_left 2).trans hab
  have finish (s l : ℕ) (sl : s ≤ l) (lu : l < D*q*p)
      (bd : 8*n+1 ≤ (4*s-1)^2) (de : s ≡ l [MOD D*q])
      (hs : 2*(s+l) ≡ 1 [MOD p]) (hl : l*(2*l-1) ≡ n [MOD p]) :
      ∃ m : ℕ, 0 < m ∧ m < p ∧ 8*n+1 ≤ (4*D*q*(p-m)-1)^2 ∧
        ((2*D*q*m : ZMod p) = z ∨ (2*D*q*m : ZMod p) = -z) := by
    obtain ⟨m,hm⟩ := (Nat.modEq_iff_dvd' sl).mp de
    have diff : D*q*m + s = l := by omega
    have key : (2*D*q*m : ZMod p) = 4*l-1 := by
      have d := congrArg (Nat.cast : ℕ → ZMod p) diff
      have t := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hs
      push_cast at d t
      linear_combination 2*d-t
    have hroot : (2*D*q*m : ZMod p) = z ∨ (2*D*q*m : ZMod p) = -z := by
      apply eq_or_eq_neg_of_sq_eq_sq
      rw [key,hz]
      have h := congrArg (Nat.cast : ℕ → ZMod p) (hex_poly l)
      rw [Nat.cast_add, (ZMod.natCast_eq_natCast_iff _ _ p).mpr hl] at h
      push_cast at h
      linear_combination -8*h
    have mp : 0 < m := by
      by_contra! h
      simp [show m=0 by omega, eq_comm, nz] at hroot
    have ml := Nat.lt_of_mul_lt_mul_left (show D*q*m < D*q*p by omega)
    have us : s ≤ D*q*(p-m) := by rw [Nat.mul_sub]; omega
    refine ⟨m,mp,ml,bd.trans ?_,hroot⟩
    rw [mul_assoc 4 D q,mul_assoc 4 (D*q)]
    exact Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.mul_le_mul_left 4 us) 1) 2
  rcases le_total i j with e|e
  · exact finish i j e ju ibd (ik.trans jk.symm) sum ((hex_congr jb).trans hb)
  · rw [add_comm i j] at sum
    exact finish j i e iu jbd (jk.trans ik.symm) sum ((hex_congr ia).trans ha)

-- From MonMothma1ABY, reduction R2, PR #362135. See ddanila and Ali Romman.
lemma prime_test {D u : ℕ} (hD : 8 ≤ D) (hu : 0 < u)
    (hc : ∀ m : ℕ, m < 2*D → ∃ s ⊆ D.divisors, ∑ d ∈ s, d = m)
    (hsize : u ≤ 8*D ∨ (u % 2 = 1 ∧ u ≤ 16*D))
    (hfail : ¬IsPractical (D*u)) : 2*D < u ∧ u.Prime := by
  have hu' : 2*D < u := by
    by_contra! h
    exact hfail ⟨by positivity, fun m hm => extend_cover hu h hc m (by omega)⟩
  refine ⟨hu', ?_⟩
  by_contra hnp
  let a := u.minFac
  have ha : 2 ≤ a := (Nat.minFac_prime (by omega : u ≠ 1)).two_le
  have hsq : a^2 ≤ u := Nat.minFac_sq_le_self hu hnp
  have ha' : a ≤ 2*D := by
    have h : u ≤ 16*D := by omega
    nlinarith
  obtain ⟨b, hb⟩ := Nat.minFac_dvd u
  change u = a * b at hb
  have hbpos : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ hu : 0 < a*b)
  have hab : b ≤ 2*(D*a) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < a)
    rw [← hb, show a*(2*(D*a)) = 2*D*a^2 by ring]
    rcases hsize with h | ⟨hodd, h⟩
    · exact h.trans (by nlinarith [Nat.mul_le_mul_left (2*D) (show 4 ≤ a^2 by nlinarith)])
    · have h3 : 3 ≤ a := by
        by_contra! hf
        rw [show a = 2 by omega] at hb
        omega
      exact h.trans (by nlinarith [Nat.mul_le_mul_left (2*D) (show 9 ≤ a^2 by nlinarith)])
  have hh := extend_cover hbpos hab (extend_cover (by omega : 0 < a) ha' hc)
  rw [hb, ← mul_assoc] at hfail
  exact hfail ⟨by positivity, fun m hm => hh m (by omega)⟩

lemma first_scale {n m e : ℕ} (hs : n ∈ S)
    (hm : m = 2^e) (hl : 8 ≤ m) (hlo : 2*m^2 ≤ n) (hhi : n < 8*m^2) :
    ∃ k p : ℕ, k < m ∧ n = k*(2*k-1) + m*p ∧
      2*m < p ∧ p.Prime ∧ p ≤ 4*k+2*m-1 := by
  obtain ⟨k,hk,hc⟩ := hex_root n e
  rw [← hm] at hk hc
  have hk' : k*(2*k-1) < n := by
    have h := Nat.mul_le_mul_left k (Nat.sub_le (2*k) 1)
    nlinarith
  obtain ⟨p, hp⟩ := (Nat.modEq_iff_dvd' hk'.le).mp hc
  have he : n = k*(2*k-1)+m*p := by omega
  have hp0 : 0 < p := Nat.pos_of_mul_pos_left (by omega : 0 < m*p)
  have hp8 : p < 8*m := by
    apply (Nat.mul_lt_mul_left (by omega : 0 < m)).mp
    nlinarith
  have hnb : ¬IsPractical (m*p) := fun h => hs.2 ⟨_, k, h, he.trans (add_comm _ _)⟩
  have hc' := binary_cover e
  rw [← hm] at hc'
  obtain ⟨hlp,hpr⟩ := prime_test hl hp0 hc' (Or.inl hp8.le) hnb
  refine ⟨k, p, hk, he, hlp, hpr, ?_⟩
  by_contra! hf
  obtain ⟨u,hu⟩ := hpr.odd_of_ne_two (by omega)
  let t := u + 1 - (2*k+m)
  have ht : 0 < t := by unfold t; omega
  have heq : p = (4*k+2*m-1)+2*t := by unfold t; omega
  have hc2 := binary_cover (e+1)
  rw [pow_succ, ← hm] at hc2
  have hc3 := extend_cover ht (by omega : t ≤ 2*(m*2)) hc2
  have hpt : IsPractical (m*2*t) := ⟨by positivity, fun x hx => hc3 x (by omega)⟩
  apply hs.2
  refine ⟨_, k+m, hpt, ?_⟩
  rw [hex_add k m (by omega), he, heq]
  ring

/-- Every exceptional n appears in one of the trimmed rows scanned on CPU and GPU.
For any endpoints L and U which contain n, the two floor divisions bound t. -/
lemma sieve_band {n B e : ℕ} (hs : n ∈ S)
    (hb : B=2^e) (hB : 8 ≤ B) (hlo : 2*B^2 ≤ n) (hhi : n < 8*B^2) :
    ∃ k t : ℕ, k < B ∧ n = k*(2*k-1)+B*(2*t+1) ∧ (2*t+1).Prime ∧
      B ≤ t ∧ t < 2*k+B ∧
      ∀ L U : ℕ, B ≤ L → 2*L^2 ≤ n → n < 2*U^2 →
        (2*L^2 - k*(2*k-1) + B-1)/(2*B) ≤ t ∧
        t < (2*U^2 - k*(2*k-1) + B-1)/(2*B) := by
  obtain ⟨k,p,hk,he,pp,pr,hl⟩ := first_scale hs hb hB hlo hhi
  obtain ⟨t,ht⟩ := pr.odd_of_ne_two (by omega)
  rw [ht] at he pp pr hl
  refine ⟨k,t,hk,he,pr,by omega,by omega,?_⟩
  intro L U hL ll uu
  have hh : k*(2*k-1) < 2*L^2 := by
    have le := Nat.mul_le_mul_left k (Nat.sub_le (2*k) 1)
    nlinarith
  have hp : 0 < 2*B := by omega
  constructor
  · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp]
    have hy : 2*L^2 - k*(2*k-1) + B-1 + (k*(2*k-1)+1) = 2*L^2+B := by omega
    linarith
  · rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hp]
    have hy : 2*U^2 - k*(2*k-1) + B-1 + (k*(2*k-1)+1) = 2*U^2+B := by omega
    linarith

lemma sieve_nodiv {n D p j : ℕ} (hn : n ∈ S) (hd : ∃ e : ℕ, D = 2^e)
    (hp : 0 < p) (up : p ≤ 2*D)
    (low : j*(2*j-1) < n) (high : n ≤ j*(2*j-1) + 2*(D*p)^2) :
    ¬ ((D*p : ℕ) : ℤ) ∣ (n : ℤ) - ((j*(2*j-1) : ℕ) : ℤ) := by
  intro h
  rw [← Nat.cast_sub low.le] at h
  have dvd : D*p ∣ n - j*(2*j-1) := by exact_mod_cast h
  obtain ⟨q, eq⟩ := dvd
  have pos := Nat.sub_pos_of_lt low
  rw [eq] at pos
  have qp : 0 < q := Nat.pos_of_mul_pos_left pos
  have dp : 0 < D*p := Nat.pos_of_mul_pos_right pos
  have uq : q ≤ 2*(D*p) := by
    apply Nat.le_of_mul_le_mul_left _ dp
    rw [← eq, show D*p*(2*(D*p)) = 2*(D*p)^2 by ring]
    omega
  obtain ⟨e,rfl⟩ := hd
  have cov := extend_cover qp uq (extend_cover hp up (binary_cover e))
  exact hn.2 ⟨_, j, ⟨pos, fun m hm => cov m (by omega)⟩, by omega⟩

lemma sieve_shift {n D p k j v : ℕ} {i : ℤ} (hn : n ∈ S)
    (hd : ∃ e : ℕ, D = 2^e) (hp : 0 < p) (up : p ≤ 2*D)
    (en : n = k*(2*k-1) + D*v) (ej : (j : ℤ) = k + D*i)
    (low : j*(2*j-1) < n) (high : n ≤ j*(2*j-1) + 2*(D*p)^2) :
    ¬ (p : ℤ) ∣ (v : ℤ) - i*(4*k-1+2*(D : ℤ)*i) := by
  have pol (u : ℕ) : ((u*(2*u-1) : ℕ) : ℤ) = 2*(u : ℤ)^2-u := by
    apply eq_sub_of_add_eq
    exact_mod_cast hex_poly u
  rintro ⟨w, hw⟩
  apply sieve_nodiv hn hd hp up low high
  refine ⟨w, ?_⟩
  rw [en, Nat.cast_add, pol, pol, ej]
  push_cast
  linear_combination (D : ℤ)*hw

lemma signed_sieve_cut {n D s t k p j : ℕ} {i : ℤ} (hn : n ∈ S)
    (hd : ∃ e : ℕ, D = 2^e) (_hs : 0 < s) (hp : 0 < p) (up : p ≤ 2*D)
    (en : n = k*(2*k-1) + D*s*(2*t+1)) (ej : (j : ℤ) = k + D*i)
    (low : j*(2*j-1) < n) (high : n ≤ j*(2*j-1) + 2*(D*p)^2) :
    ¬ (p : ℤ) ∣ 2*(s : ℤ)*t - (i*(4*k-1+2*(D : ℤ)*i)-s) := by
  rw [mul_assoc D s] at en
  intro h
  apply sieve_shift hn hd hp up en ej low high
  convert h using 1
  push_cast
  ring

lemma extra_sieve_cut {n D x v p i j : ℕ} (hn : n ∈ S)
    (hd : ∃ e : ℕ, D = 2^e) (hp : 0 < p) (up : p ≤ 2*D)
    (hv : D*v = n - x*(2*x-1)) (ej : j = x+i*D)
    (low : j*(2*j-1) < n) (high : n ≤ 2*(D*p)^2) :
    v % p ≠ (i*(4*x+2*D*i-1)) % p := by
  have xj : x ≤ j := by omega
  have xn : x*(2*x-1) ≤ n :=
    (Nat.mul_le_mul xj (show 2*x-1 ≤ 2*j-1 by omega)).trans low.le
  have en : n = x*(2*x-1) + D*v := by omega
  have ej' : (j : ℤ) = x + D*(i : ℤ) := by rw [ej]; push_cast; ring
  have cast : ((i*(4*x+2*D*i-1) : ℕ) : ℤ) = (i : ℤ)*(4*x-1+2*(D : ℤ)*i) := by
    by_cases hi : i = 0
    · simp [hi]
    have dp : 0 < D := by omega
    have h : 1 ≤ 4*x+2*D*i := by
      have : 0 < 2*D*i := by positivity
      omega
    rw [Nat.cast_mul, Nat.cast_sub h]
    push_cast
    ring
  intro hit
  apply sieve_shift hn hd hp up en ej' low (by omega)
  rw [← cast]
  have hmod : ((i*(4*x+2*D*i-1) : ℕ) : ℤ) ≡ (v : ℤ) [ZMOD p] :=
    Int.natCast_modEq_iff.mpr hit.symm
  exact Int.modEq_iff_dvd.mp hmod

/-- The low binary factor in the witness search is supplied one bit at a time. -/
lemma chain_twos (e : ℕ) :
    (List.replicate e (2 : ℕ)).prod = 2^e ∧
      ∀ (l : List ℕ) (b : ℕ) (r : List ℕ),
        List.replicate e 2 = l ++ b :: r → 1 ≤ b ∧ b ≤ 2*l.prod := by
  have prod : (List.replicate e (2 : ℕ)).prod = 2^e := by simp
  refine ⟨prod, ?_⟩
  intro l b r eq
  have mem : b ∈ List.replicate e (2 : ℕ) := by rw [eq]; simp
  have hb := (List.mem_replicate.mp mem).2
  have hl : l.prod ≠ 0 := by
    intro h
    rw [eq, List.prod_append, h, zero_mul] at prod
    exact (by positivity : (2 : ℕ)^e ≠ 0) prod.symm
  omega

/-- A certificate lists factors in multiplication order. The initial binary
part is written as copies of 2. The last cofactor may be composite. -/
lemma chain_cover (factors : List ℕ)
    (step : ∀ (l : List ℕ) (b : ℕ) (r : List ℕ),
      factors = l ++ b :: r → 1 ≤ b ∧ b ≤ 2*l.prod) :
    ∀ m : ℕ, m < 2*factors.prod → ∃ s ⊆ factors.prod.divisors, ∑ d ∈ s, d = m := by
  induction factors using List.reverseRecOn with
  | nil =>
    simpa only [List.prod_nil, pow_zero] using binary_cover 0
  | append_singleton l b ih =>
    have hb := step l b [] rfl
    have hinit : ∀ (u : List ℕ) (c : ℕ) (v : List ℕ),
        l = u ++ c :: v → 1 ≤ c ∧ c ≤ 2*u.prod := by
      intro u c v eq
      apply step u c (v ++ [b])
      rw [eq, List.append_assoc, List.cons_append]
    simpa only [List.prod_append, List.prod_singleton] using
      extend_cover hb.1 hb.2 (ih hinit)

/-- Convert a factor-list witness into the coverage witness of the sieve. -/
lemma chain_witness {n : ℕ}
    (certificate : ∃ j A : ℕ, 0 < A ∧ n = A+j*(2*j-1) ∧
      ∃ factors : List ℕ, factors.prod = A ∧
        ∀ (l : List ℕ) (b : ℕ) (r : List ℕ),
          factors = l ++ b :: r → 1 ≤ b ∧ b ≤ 2*l.prod) :
    ∃ j A : ℕ, 0 < A ∧ n = A+j*(2*j-1) ∧
      ∀ m : ℕ, m < 2*A → ∃ s ⊆ A.divisors, ∑ d ∈ s, d = m := by
  obtain ⟨j,A,ha,he,factors,rfl,step⟩ := certificate
  exact ⟨j,_,ha,he,chain_cover factors step⟩

/-- The binary tests use D = M/2. In BinaryLower and BinaryTestScout,
M ≤ 2^23. The rows of A373443-binary have M ≤ Q * 2^(2*d) ≤ 2^25.
The same k works for every prime and every retained product of two primes. -/
theorem prime_windows {n : ℕ} (hn : n ∈ S) :
    ∃ k : ℕ, k < 2^25 ∧ ∀ e : ℕ, e ≤ 24 → ∀ D : ℕ, D = 2^e →
      ∀ q : ℕ, Odd q →
      ((q.Prime ∧ q ≤ 2*D) ∨
        ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p < r ∧ q = p*r ∧ p ≤ 2*D ∧ r ≤ 2*D*p) →
      n ≤ 4*(D*q)^2 →
      IsSquare (8*(n : ZMod q)+1) →
      (n ≤ 2*(D*q)^2 ∧ ∃ v : ℕ, q*v + 4*k ≡ 1 [MOD 2*D] ∧
        q*v < 4*(D*q) ∧ 8*n+1 ≤ (4*(D*q) - q*v)^2) ∨
      (2*(D*q)^2 ≤ n ∧ ∃ u : ℕ, q*u+1 ≡ 4*k [MOD 4*D] ∧
        (q*u)^2 ≤ 8*(n-2*(D*q)^2) ∧ 8*n+1 ≤ (q*u+4*(D*q))^2) := by
  obtain ⟨k,hk,test⟩ := binary_windows hn 24
  refine ⟨k,hk,?_⟩
  intro e he D hd q odd shape size sq
  have bound : n ≤ 8*(D*q)^2 := by omega
  rcases shape with ⟨prime,le⟩ | ⟨p,r,hp,hr,_,fac,lp,lr⟩
  · exact test e he D hd q odd prime.one_lt
      (extend_cover prime.pos le (by rw [hd]; exact binary_cover e)) bound sq
  · have gt : 1 < q := by
      rw [fac]
      exact hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hr.pos)
    exact test e he D hd q odd gt
      (two_factor_cover ⟨e,hd⟩ fac hp.pos lp hr.pos lr) bound sq

/-- Select the band, including its left endpoint and excluding its right. -/
lemma pick_band {n : ℕ} (lo : 2^33 ≤ n) (hi : n < 2^57) :
    ∃ e : ℕ, 16 ≤ e ∧ e ≤ 27 ∧ 2*(2^e)^2 ≤ n ∧ n < 8*(2^e)^2 := by
  suffices ∀ i : ℕ, i ≤ 27 → n < 8*(2^i)^2 →
      ∃ e : ℕ, 16 ≤ e ∧ e ≤ i ∧ 2*(2^e)^2 ≤ n ∧ n < 8*(2^e)^2 by
    exact this 27 le_rfl (by norm_num at hi ⊢; omega)
  intro i
  induction i with
  | zero => intro _ h; norm_num at h lo; omega
  | succ i ih =>
    intro hcap hhi
    by_cases h : n < 8*(2^i)^2
    · obtain ⟨e,l,r,x,y⟩ := ih (by omega) h
      exact ⟨e,l,by omega,x,y⟩
    have h16 : 16 ≤ i+1 := by
      by_contra! hlt
      have hpow : (2:ℕ)^(i+1) ≤ 2^15 := Nat.pow_le_pow_right (by decide) (by omega)
      have hp : 8*((2:ℕ)^(i+1))^2 ≤ 8*(2^15)^2 := by gcongr
      norm_num at hp lo
      omega
    refine ⟨i+1,h16,le_rfl,?_,hhi⟩
    rw [show 2*(2^(i+1))^2 = 8*(2^i)^2 by ring]
    exact le_of_not_gt h

lemma finite_part (hf : H1) {n : ℕ} (lo : 2^33 ≤ n) (hi : n < 2^57) :
    n ∉ S := by
  intro hn
  obtain ⟨e,el,er,l,r⟩ := pick_band lo hi
  have sz : 8 ≤ (2:ℕ)^e :=
    le_trans (show 8 ≤ (2:ℕ)^16 by decide) (Nat.pow_le_pow_right (by decide) el)
  obtain ⟨k,t,hk,en,pr,tl,tr,_⟩ := sieve_band hn rfl sz l r
  obtain ⟨j,A,ha,he,hc⟩ :=
    chain_witness (hf e _ n k t el er rfl l r hk en pr tl tr (by
      constructor
      · intro D s p j i hd hb hs hp hu ej low high
        exact signed_sieve_cut (t := t) hn hd hs hp hu (by rw [← hb]; exact en) ej low high
      · intro D x v p i j hd hp up hv ej low high
        exact extra_sieve_cut hn hd hp up hv ej low high))
  exact hn.2 ⟨A,j,⟨ha,fun m hm => hc m (by omega)⟩,he⟩

lemma prime_part (hb : H2) (hp : H3) {n : ℕ} (lo : 2^57 ≤ n) (hi : n < 2^183) :
    n ∉ S := by
  intro hn
  by_cases h : n < 2^86
  · exact hb n lo h (prime_windows hn)
  apply hp n (le_of_not_gt h) hi
  constructor
  · intro p q D
    exact shared_anchor hn
  · intro q hq hl hu hd
    exact square_disc hq hl hd hu hn

lemma remainder (hf : H1) (hb : H2) (hp : H3) {n : ℕ} (lo : 2^33 ≤ n) (hi : n < 2^183) :
    ∃ p k : ℕ, IsPractical p ∧ n = p+k*(2*k-1) := by
  by_contra h
  have hn : n ∈ S := ⟨by norm_num at lo; omega, h⟩
  by_cases ht : n < 2^57
  · exact finite_part hf lo ht hn
  exact prime_part hb hp (le_of_not_gt ht) hi hn

namespace MaskExt

/- The geometric bit check from R3, restricted here to multipliers up to 2D.
For the larger strips some redundant multipliers are skipped. Deleting rows
cannot create new representations. -/
set_option maxHeartbeats 2000000 in
lemma mask_band {D lo u q len t : ℕ} (hd : ∃ e : ℕ, D = 2^e)
    (hq : q ≤ 2*D) (hl : 2*D*D ≤ lo) (tp : 0<t) (dt : t ∣ D)
    (n : ℕ) (l : lo ≤ n) (r : n ≤ u*D) :
  let masks (D u q : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) 0 (fun j M =>
      let b := j+1
      let f := min (2*D*b) (u/b)
      if u ≤ 2*D*32^2 && ((64 ≤ b && b % 2 == 0) || (96 ≤ b && b % 3 == 0) ||
          (160 ≤ b && b % 5 == 0) || (224 ≤ b && b % 7 == 0) ||
          (352 ≤ b && b % 11 == 0) || (416 ≤ b && b % 13 == 0) ||
          (544 ≤ b && b % 17 == 0) || (608 ≤ b && b % 19 == 0) ||
          (736 ≤ b && b % 23 == 0)) then M
      else M ||| ((((1 <<< (b*f))-1) / ((1 <<< b)-1)) <<< b)) q
  let one (D lo u q k len : Nat) : Bool :=
    let M := masks D u q
    let a := k*(2*k-1)/D
    let st := (lo + D - 1 - k*(2*k-1))/D
    let en := u+1-a
    let U := Nat.rec (motive := fun _ => Nat) 0 (fun i m =>
        m ||| (M <<< (i*(4*k+2*i*D-1)))) len
    let R := ((1 <<< en) - (1 <<< st))
    U &&& R == R
  let covering (D lo u q k₀ count len : Nat) : Bool :=
    Nat.rec (motive := fun _ => Bool) true (fun j ok =>
       ok && one D lo u q (j+k₀) len) count
  (∀ i < D/t, covering D lo u q (i*t) t len = true) →
    ∃ a j : ℕ, IsPractical a ∧ n = a + j*(2*j-1) := by
  intro masks one covering cert
  have geom_aux (b : ℕ) (hb : 0 < b) (f : ℕ) :
      ∃ w : ℕ, (2^b-1)*w+1 = 2^(b*f) ∧
        ∀ t : ℕ, w.testBit t = true → ∃ i < f, t = b*i := by
    have hpow : (1:ℕ) < 2^b := one_lt_pow₀ (by decide) hb.ne'
    induction f with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ f ih =>
      obtain ⟨w, hw, bits⟩ := ih
      refine ⟨2^b*w+1, ?_, ?_⟩
      · rw [Nat.mul_succ, Nat.mul_succ b f, pow_add, ← hw]
        have H := Nat.sub_add_cancel (show (1:ℕ) ≤ 2^b by omega)
        calc
          _ = ((2^b-1)*w)*(2^b) + ((2^b-1)+1) := by ring
          _ = _ := by rw [H]; ring
      · intro t h
        rw [Nat.testBit_two_pow_mul_add w hpow] at h
        split at h
        · exact ⟨0, Nat.zero_lt_succ _, by simpa using Nat.testBit_one_eq_true_iff_self_eq_zero.mp h⟩
        · obtain ⟨i, hi, he⟩ := bits (t-b) h
          exact ⟨i+1, by omega, by rw [Nat.mul_succ]; omega⟩

  have geom {b f t : ℕ} (hb : 0 < b)
      (h : ((((1 <<< (b*f))-1) / ((1 <<< b)-1)) <<< b).testBit t = true) :
      ∃ c : ℕ, 0 < c ∧ c ≤ f ∧ t = b*c := by
    obtain ⟨w, hw, bits⟩ := geom_aux b hb f
    have hpow : (1:ℕ) < 2^b := one_lt_pow₀ (by decide) hb.ne'
    have hm : (2^(b*f)-1 : ℕ) = (2^b-1)*w := by omega
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft, hm, Nat.mul_div_cancel_left _ (by omega),
      Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨i, hi, he⟩ := bits _ h.2
    exact ⟨i+1, by omega, by omega, by rw [Nat.mul_succ]; omega⟩

  have mask_ok {D u q t : ℕ} (hd : ∃ e : ℕ, D = 2^e)
      (hq : q ≤ 2*D) (h : (masks D u q).testBit t = true) : IsPractical (D*t) := by
    induction q with
    | zero => simp [masks] at h
    | succ j ih =>
      unfold masks at h
      dsimp only at h
      split at h
      · exact ih (by omega) h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ih (by omega) h
      · let b := j+1
        have bp : 0 < b := Nat.succ_pos _
        obtain ⟨c, hc, he, te⟩ := geom bp h
        have hc' : c ≤ 2*(D*b) := by
          rw [← mul_assoc]
          exact le_trans he (min_le_left _ _)
        rw [te, ← mul_assoc]
        have cover : ∀ m : ℕ, m < 2*(D*b) →
            ∃ s ⊆ (D*b).divisors, ∑ d ∈ s, d = m := by
          obtain ⟨e,rfl⟩ := hd
          exact extend_cover bp hq (binary_cover e)
        have hp := extend_cover hc hc' cover
        have dp : 0 < D := by obtain ⟨e,rfl⟩ := hd; positivity
        exact ⟨by positivity, fun m hm => hp m (hm.trans_le (Nat.le_mul_of_pos_left _ (by decide)))⟩

  have union_bit {M : ℕ} {s : ℕ → ℕ} {l i : ℕ}
      (h : (Nat.rec (motive := fun _ => ℕ) 0
        (fun j v => v ||| (M <<< s j)) l).testBit i = true) :
      ∃ j, s j ≤ i ∧ M.testBit (i-s j) = true := by
    induction l with
    | zero => simp at h
    | succ l ih =>
      dsimp only at h
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq] at h
      exact h.elim ih (fun hl => ⟨l, hl⟩)

  have run_ok (P : ℕ → Bool) (n : ℕ)
      (h : Nat.rec (motive := fun _ => Bool) true (fun j b => b && P j) n = true) :
      ∀ j < n, P j = true := by
    induction n with
    | zero => simp
    | succ n ih =>
      dsimp only at h
      rw [Bool.and_eq_true] at h
      intro j hj
      rcases eq_or_lt_of_le (show j ≤ n by omega) with rfl | l
      · exact h.2
      · exact ih h.1 _ l

  have range_bit {lo hi i : ℕ} (hl : lo ≤ i) (hh : i < hi) :
      ((1 <<< hi) - (1 <<< lo) : ℕ).testBit i = true := by
    have hi' : (2:ℕ)^lo ≤ 2^i := Nat.pow_le_pow_right (by decide) hl
    have hh' : (2:ℕ)^i ≤ 2^hi := Nat.pow_le_pow_right (by decide) hh.le
    have pos : (0:ℕ) < 2^lo := by positivity
    have lt : (2:ℕ)^lo-1 < 2^i := by omega
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
    have := Nat.testBit_two_pow_sub_succ (lt.trans_le hh') i
    rw [Nat.sub_add_cancel (by omega : (1:ℕ) ≤ 2^lo), Nat.testBit_lt_two_pow lt] at this
    simpa [hh] using this

  have valid {D lo u q len : ℕ}
      (hd : ∃ e : ℕ, D = 2^e) (hq : q ≤ 2*D) (hl : 2*D*D ≤ lo)
      (cert : ∀ k < D, one D lo u q k len = true)
      (n : ℕ) (l : lo ≤ n) (r : n ≤ u*D) :
      ∃ a j : ℕ, IsPractical a ∧ n = a + j*(2*j-1) := by
    have dp : 0 < D := by obtain ⟨e,rfl⟩ := hd; positivity
    obtain ⟨k, hk, congr⟩ : ∃ k < D, k*(2*k-1) ≡ n [MOD D] := by
      obtain ⟨e,rfl⟩ := hd
      exact hex_root n e
    let a := k*(2*k-1)/D
    have ha : a ≤ 2*D := by
      apply Nat.div_le_of_le_mul
      exact Nat.mul_le_mul (show k ≤ D by omega) (show 2*k-1 ≤ 2*D by omega)

    have l' := (Nat.le_div_iff_mul_le dp).mpr (hl.trans l)
    have u' : n/D ≤ u := Nat.div_le_of_le_mul (by rwa [mul_comm])
    let v := n/D-a
    have nv : n = k*(2*k-1)+D*v := by
      change k*(2*k-1)%D = n%D at congr
      have hm := Nat.mod_add_div (k*(2*k-1)) D
      rw [congr] at hm
      have : D*(n/D) = D*a + D*v := by rw [← mul_add, Nat.add_sub_of_le (ha.trans l')]
      have h := Nat.mod_add_div n D
      rw [this] at h
      unfold a at h
      omega
    have low : (lo + D - 1 - k*(2*k-1))/D ≤ v := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul dp).mpr
      rw [Nat.succ_mul v D, mul_comm v D]
      omega
    have br := range_bit low
      (show v < u+1-a by unfold v; omega)
    have cov := cert k hk
    simp only [one, beq_iff_eq] at cov
    have eq := congrArg (fun y : ℕ => y.testBit v) cov
    rw [Nat.testBit_and] at eq
    rw [br, Bool.and_true] at eq
    obtain ⟨i, hi, bit⟩ := union_bit
      (s := fun i => i*(4*k+2*i*D-1)) eq
    have prac := mask_ok hd hq bit
    refine ⟨_, k+i*D, prac, ?_⟩
    by_cases it : i = 0
    · simpa [it,add_comm] using nv
    · rw [hex_add k (i*D) (by positivity), nv]
      have vv := congrArg (fun y : ℕ => D*y) (Nat.sub_add_cancel hi)
      rw [mul_add] at vv
      rw [← vv]
      rw [← mul_assoc 2 i D]
      ring

  /- Check each strip of t consecutive indices separately to limit peak allocation. -/
  have tiles {D lo u q len t : ℕ} (tp : 0<t) (dt : t ∣ D)
      (h : ∀ i < D/t, covering D lo u q (i*t) t len = true) :
      ∀ k < D, one D lo u q k len = true := by
    intro k hk
    have hi : k/t < D/t := by
      rw [Nat.div_lt_iff_lt_mul tp, Nat.div_mul_cancel dt]
      exact hk
    have step := run_ok (fun j => one D lo u q (j+(k/t)*t) len)
      t (h (k/t) hi) (k%t) (Nat.mod_lt _ tp)
    rwa [mul_comm (k/t) t, Nat.mod_add_div] at step

  exact valid (len := len) hd hq hl (tiles tp dt cert) n l r

set_option maxHeartbeats 2000000 in
lemma band32 (n : ℕ) (l : 2147483648 ≤ n) (r : n ≤ 4294967296) :
    ∃ a j : ℕ, IsPractical a ∧ n = a+j*(2*j-1) := by
  refine mask_band (D := 1024) (lo := 2147483648) (u := 4194304) (q := 256) (len := 33) (t := 32)
    ⟨10,rfl⟩ (by decide) (by decide) (by decide) (by decide) n l r ?_
  intro i hi
  change i < 32 at hi
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 2000000 in
lemma band33 (n : ℕ) (l : 4294967296 ≤ n) (r : n ≤ 8589934592) :
    ∃ a j : ℕ, IsPractical a ∧ n = a+j*(2*j-1) := by
  refine mask_band (D := 2048) (lo := 4294967296) (u := 4194304) (q := 768) (len := 22) (t := 32)
    ⟨11,rfl⟩ (by decide) (by decide) (by decide) (by decide) n l r ?_
  intro i hi
  change i < 64 at hi
  interval_cases i <;> decide +kernel

theorem through33 (n : ℕ) (l : 2147483648 ≤ n) (r : n ≤ 8589934592) :
    ∃ a j : ℕ, IsPractical a ∧ n = a+j*(2*j-1) := by
  by_cases h0 : n ≤ 4294967296
  · exact band32 n l h0
  exact band33 n (by omega) r

end MaskExt

theorem main : H1 → H2 → H3 → OMA.R_oeis_a373443_R3.H2 := by
  intro hf hb hp
  intro n lo hi
  by_cases small : n ≤ 8589934592
  · exact MaskExt.through33 n lo.le small
  exact remainder hf hb hp (by norm_num; omega) hi

end OMA.R_oeis_a373443_R3_H2_R1
