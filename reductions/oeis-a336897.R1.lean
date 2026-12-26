import OMAStatements.S_oeis_a336897
import Mathlib

/-!
# A336897: dyadic edges and finite covering obstructions

Write x = 2s−1 at block start s. A length l is legal precisely when
l and x+l consist of an odd prime p and a positive power of two.
The new state is therefore d = x+2l = p+2^a. A simultaneous finite
cover of the two exponential tails at d must use p itself, and can
be tested on a bounded interval. H1 concerns the existence of a cover;
H2 is a bounded local bypass test for such incoming edges. Both are open.
-/
-- Credit: @erubboli
namespace OMA.R_oeis_a336897_R1
open OMA.S_oeis_a336897 Finset

/-- If both exponential tails are eventually composite, their terms
have an eventual common finite set of prime divisors hitting each term. -/
def H1 : Prop := ∀ d : ℕ, Odd d → 1 < d →
  (∃ B : ℕ, ∀ k ≥ B, ¬ (d+2^k).Prime ∧ ¬ (2^k-d : ℕ).Prime) →
  ∃ M B : ℕ, Odd M ∧ ∀ k ≥ B, ¬ (d+2^k).Coprime M ∧ ¬ (2^k-d : ℕ).Coprime M

/-- A covered incoming edge is either not greedy or leaves a small
prime exception. All tests for given x,l,p,a,M are finite. -/
def H2 : Prop := ∀ x l p a M : ℕ, Odd x → 2 ≤ l → p.Prime → 0 < a →
  ((l = 2^a ∧ x+l = p) ∨ (l = p ∧ x+l = 2^a)) → Odd M → p ∣ M →
  let d := x+2*l
  (∀ k : ℕ, d < k → k ≤ d+M → ¬ (d+2^k).Coprime M ∧ ¬ (2^k-d : ℕ).Coprime M) →
  (∃ j : ℕ, 2 ≤ j ∧ j < l ∧ ∃ b : ℕ, 1 ≤ b ∧ b ≤ x+l ∧
    ((j = 2^b ∧ (x+j).Prime) ∨ (j.Prime ∧ x+j = 2^b))) ∨
  (∃ b : ℕ, 1 ≤ b ∧ b ≤ d+M ∧ ((d+2^b).Prime ∨ (2^b-d : ℕ).Prime))

lemma twice (s l : ℕ) (hs : 1 ≤ s) :
    2 * blockSum s l = l * (2*s-1+l) := by
  induction l with
  | zero => simp [blockSum]
  | succ l ih =>
    unfold blockSum at *
    rw [sum_range_succ,mul_add,ih]
    have h : 2*s-1+1 = 2*s := by omega
    nlinarith

/-- Sort two factors of opposite parity to obtain a positive block. -/
lemma block_of_factors {u v m : ℕ} (lt : u < v) (odd : Odd (u+v))
    (eq : 2*m = u*v) : ∃ s, 1 ≤ s ∧ 2*s-1+u = v ∧ blockSum s u = m := by
  rw [Nat.odd_iff] at odd
  let s := (v-u+1)/2
  have hs : 1 ≤ s := by unfold s; omega
  have h : 2*s-1+u = v := by unfold s; omega
  exact ⟨s,hs,h,Nat.mul_left_cancel (by decide : 0 < 2) (by rw [twice _ _ hs,h,eq])⟩

lemma forced_factor {s l u : ℕ} (hs : 1 ≤ s) (hl : 2 ≤ l)
    (unique : HasUniqueBlockSum (blockSum s l)) (hu : 2 ≤ u) (odd : Odd u)
    (dvd : u ∣ 2*blockSum s l) : u = l ∨ u = 2*s-1+l := by
  obtain ⟨v,hv⟩ := dvd
  have hvpos : 0 < v := by
    have pos : 0 < l * (2*s-1+l) := by positivity
    rw [twice s l hs] at hv
    by_contra! h; rw [show v = 0 by omega,mul_zero] at hv; omega
  have even : Even v := by
    have h : Even (u*v) := by rw [← hv]; exact even_two_mul _
    exact (Nat.even_mul.mp h).resolve_left (Nat.not_even_iff_odd.mpr odd)
  have eq (b k : ℕ) (hb : 1 ≤ b) (hk : 2 ≤ k) (e : blockSum b k = blockSum s l) :
      (b,k) = (s,l) := unique.unique (y₁ := (b,k)) (y₂ := (s,l)) ⟨hb,hk,e⟩ ⟨hs,hl,rfl⟩
  rw [Nat.odd_iff] at odd
  rw [Nat.even_iff] at even
  rcases lt_or_ge u v with h|h
  · obtain ⟨b,hb,-,eb⟩ := block_of_factors h (by rw [Nat.odd_iff]; omega) hv
    exact Or.inl (congrArg Prod.snd (eq b u hb hu eb))
  · have hv2 : 2 ≤ v := by omega
    rw [mul_comm u v] at hv
    obtain ⟨b,hb,eu,eb⟩ := block_of_factors (by omega : v < u) (by rw [Nat.odd_iff]; omega) hv
    have z := Prod.mk.inj (eq b v hb hv2 eb)
    omega

lemma pure {p e : ℕ} (hp : 2 ≤ p) (he : 2 ≤ e) (op : Odd p)
    (only : ∀ u : ℕ, 2 ≤ u → Odd u → u ∣ e*p → u = p) :
    p.Prime ∧ ∃ a : ℕ, 0 < a ∧ e = 2^a := by
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (show p ≠ 1 by omega)
  have qp := only q hq.two_le (op.of_dvd_nat dq) (dvd_mul_of_dvd_right dq _)
  obtain ⟨k,t,ot,ht⟩ := Nat.exists_eq_two_pow_mul_odd (show e ≠ 0 by omega)
  have tpos : 1 ≤ t := by rw [Nat.odd_iff] at ot; omega
  have d : t*p ∣ e*p := by rw [ht,mul_assoc]; exact dvd_mul_left _ _
  have one : t = 1 := Nat.mul_right_cancel (by omega : 0 < p) (by
    rw [one_mul]; exact only _ (by nlinarith) (Nat.odd_mul.mpr ⟨ot,op⟩) d)
  rw [one,mul_one] at ht
  exact ⟨qp ▸ hq,k,by by_contra! h; rw [show k=0 by omega,pow_zero] at ht; omega,ht⟩

lemma unique_form {s l : ℕ} (hs : 1 ≤ s) (hl : 2 ≤ l)
    (unique : HasUniqueBlockSum (blockSum s l)) :
    ∃ p a : ℕ, p.Prime ∧ 0 < a ∧
      ((l = 2^a ∧ 2*s-1+l = p) ∨ (l = p ∧ 2*s-1+l = 2^a)) := by
  have f := fun u hu h => forced_factor hs hl unique (u := u) hu h
  have eq := twice s l hs
  by_cases h : Even l
  · have odd : Odd (2*s-1+l) := by rw [Nat.odd_iff]; rw [Nat.even_iff] at h; omega
    obtain ⟨pr,a,ha,ea⟩ := pure (by omega : 2 ≤ 2*s-1+l) hl odd (by
      intro u hu o d
      exact (f u hu o (eq.symm ▸ d)).resolve_left (fun e => Nat.not_even_iff_odd.mpr o (e.symm ▸ h)))
    exact ⟨_,a,pr,ha,Or.inl ⟨ea,rfl⟩⟩
  · have odd := Nat.not_even_iff_odd.mp h
    rw [mul_comm l] at eq
    obtain ⟨pr,a,ha,ea⟩ := pure hl (by omega : 2 ≤ 2*s-1+l) odd (by
      intro u hu o d
      rcases f u hu o (eq.symm ▸ d) with e|e
      · exact e
      rw [Nat.odd_iff] at odd o
      omega)
    exact ⟨_,a,pr,ha,Or.inr ⟨rfl,ea⟩⟩

lemma unique_product {s l p a : ℕ} (hs : 1 ≤ s) (hl : 2 ≤ l) (hp : p.Prime)
    (prod : 2 * blockSum s l = 2^a * p) : HasUniqueBlockSum (blockSum s l) := by
  have determine (b k : ℕ) (hb : 1 ≤ b) (hk : 2 ≤ k) (e : blockSum b k = blockSum s l) :
      k = min p (2^a) := by
    have eq := twice b k hb
    rw [e,prod] at eq
    have force (u) (h : 2 ≤ u) (o : Odd u) (d : u ∣ k*(2*b-1+k)) : u = p := by
      rw [← eq] at d
      have cop := (Nat.coprime_two_right.mpr o).pow_right a
      exact (hp.eq_one_or_self_of_dvd u (cop.dvd_of_dvd_mul_left d)).resolve_left (by omega)
    by_cases o : Odd k
    · have h := force k hk o (dvd_mul_right _ _)
      have : 2^a = 2*b-1+k := Nat.mul_left_cancel (by omega : 0 < k) (by rw [mul_comm k (2^a),← eq,h])
      omega
    · have op : Odd (2*b-1+k) := by rw [Nat.odd_iff] at o ⊢; omega
      have h := force _ (by omega : 2 ≤ 2*b-1+k) op (dvd_mul_left _ _)
      have : 2^a = k := Nat.mul_right_cancel hp.pos (by rw [eq,h])
      omega
  refine ⟨(s,l),⟨hs,hl,rfl⟩,?_⟩
  rintro ⟨b,k⟩ ⟨hb,hk,e⟩
  change 1 ≤ b at hb
  change 2 ≤ k at hk
  change blockSum b k = blockSum s l at e
  have same := (determine b k hb hk e).trans (determine s l hs hl rfl).symm
  subst k
  have z := congrArg (fun u : ℕ => 2*u) e
  change 2*blockSum b l = 2*blockSum s l at z
  rw [twice b l hb,twice s l hs] at z
  have := Nat.mul_left_cancel (by omega : 0 < l) z
  exact Prod.ext (show b=s by omega) rfl

lemma edge {s l a : ℕ} (hs : 1 ≤ s) (hl : 2 ≤ l)
    (data : (l = 2^a ∧ (2*s-1+l).Prime) ∨ (l.Prime ∧ 2*s-1+l = 2^a)) :
    HasUniqueBlockSum (blockSum s l) := by
  rcases data with ⟨e,h⟩|⟨h,e⟩
  · exact unique_product (a := a) hs hl h (by rw [twice _ _ hs,e])
  · exact unique_product (a := a) hs hl h (by rw [twice _ _ hs,e,mul_comm])

lemma prime_exit (s b : ℕ) (hs : 1 ≤ s) (hb : 1 ≤ b)
    (prime : (2*s-1+2^b).Prime ∨ (2^b-(2*s-1) : ℕ).Prime) :
    ∃ l : ℕ, 2 ≤ l ∧ HasUniqueBlockSum (blockSum s l) := by
  rcases prime with h|h
  · have h2 : 2 ≤ 2^b := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    exact ⟨_,h2,edge hs h2 (Or.inl ⟨rfl,h⟩)⟩
  · have h2 := h.two_le
    exact ⟨_,h2,edge (a := b) hs h2 (Or.inr ⟨h,by omega⟩)⟩

/-- Every finite odd divisor cover of the difference tail must contain
the prime of *each* incoming edge, even if its exponent is very small. -/
lemma cover {d M B : ℕ} (hm : Odd M)
    (tail : ∀ k ≥ B, ¬ (d+2^k).Coprime M ∧ ¬ (2^k-d : ℕ).Coprime M) :
    (∀ k : ℕ, d < k → ¬ (d+2^k).Coprime M ∧ ¬ (2^k-d : ℕ).Coprime M) ∧
    ∀ a p : ℕ, p.Prime → d = 2^a+p → p ∣ M := by
  have pos : 0 < M := by rw [Nat.odd_iff] at hm; omega
  have lift (a : ℕ) : ∃ k, B ≤ k ∧ d < 2^k ∧ 2^k ≡ 2^a [MOD M] := by
    let j := B+d+1
    let k := a + M.totient*j
    have lt := Nat.le_mul_of_pos_left j (Nat.totient_pos.mpr pos)
    have h : d < k ∧ B ≤ k := by unfold k; unfold j at *; omega
    refine ⟨k,h.2,h.1.trans Nat.lt_two_pow_self,?_⟩
    have cong := (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hm)).pow j
    rw [one_pow] at cong
    unfold k
    rw [pow_add,pow_mul]
    simpa using cong.mul_left (2^a)
  constructor
  · intro a ha
    obtain ⟨k,hk,gt,cong⟩ := lift a
    obtain ⟨plus,minus⟩ := tail k hk
    have add := (cong.add_left d).gcd_eq
    have sub := (cong.sub_right gt.le (ha.trans Nat.lt_two_pow_self).le).gcd_eq
    simp only [Nat.coprime_iff_gcd_eq_one,add,sub] at plus minus ⊢
    exact ⟨plus,minus⟩
  · intro a p hp eq
    obtain ⟨k,hk,gt,cong⟩ := lift a
    let g := Nat.gcd (2^k-d) M
    have gd : g ∣ M := Nat.gcd_dvd_right _ _
    have ge : g ∣ 2^k-d := Nat.gcd_dvd_left _ _
    have ne : g ≠ 1 := (tail k hk).2
    have le : 2^a ≤ 2^k := by omega
    have h : g ∣ 2^k-2^a := gd.trans ((Nat.modEq_iff_dvd' le).mp cong.symm)
    rw [show 2^k-2^a = (2^k-d)+p by omega] at h
    have gp := (Nat.dvd_add_iff_right ge).mpr h
    exact (hp.eq_one_or_self_of_dvd g gp |>.resolve_left ne) ▸ gd

/-- The finite interval in H2 really tests the entire tail: reduce the
exponent modulo φ(M), above the sign change of the difference. -/
lemma finite_cover {d M : ℕ} (hm : Odd M)
    (test : ∀ k : ℕ, d < k → k ≤ d+M → ¬ (d+2^k).Coprime M ∧ ¬ (2^k-d : ℕ).Coprime M)
    (k : ℕ) (hk : d < k) : ¬ (d+2^k).Coprime M ∧ ¬ (2^k-d : ℕ).Coprime M := by
  have pos : 0 < M := by rw [Nat.odd_iff] at hm; omega
  let j := d+1+(k-(d+1)) % M.totient
  let q := (k-(d+1))/M.totient
  have hj : d < j := by unfold j; omega
  have hb : j ≤ d+M := by
    have h := Nat.mod_lt (k-(d+1)) (Nat.totient_pos.mpr pos)
    have := Nat.totient_le M
    unfold j; omega
  have cong : 2^k ≡ 2^j [MOD M] := by
    have eq : k = j+M.totient*q := by
      have := Nat.div_add_mod (k-(d+1)) M.totient
      unfold j q; omega
    have h := (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hm)).pow q
    rw [one_pow] at h
    rw [eq,pow_add,pow_mul]
    simpa using h.mul_left (2^j)
  have add := (cong.add_left d).gcd_eq
  have sub := (cong.sub_right (hk.trans Nat.lt_two_pow_self).le (hj.trans Nat.lt_two_pow_self).le).gcd_eq
  simpa only [Nat.coprime_iff_gcd_eq_one,add,sub] using test j hj hb

/-- A prime exception to the finite covering test must occur by the
explicit cutoff used in the second conclusion of H2. -/
lemma small_exception {d M k : ℕ} (hm : Odd M)
    (test : ∀ i : ℕ, d < i → i ≤ d+M → ¬ (d+2^i).Coprime M ∧ ¬ (2^i-d : ℕ).Coprime M)
    (hit : (d+2^k).Prime ∨ (2^k-d : ℕ).Prime) : k ≤ d+M := by
  by_contra! large
  obtain ⟨plus,minus⟩ := finite_cover hm test k (by omega)
  have pos : 0 < M := by rw [Nat.odd_iff] at hm; omega
  have grow : k < 2^k := Nat.lt_two_pow_self
  rcases hit with p|p
  · have := Nat.le_of_dvd pos (p.dvd_iff_not_coprime.mpr plus)
    omega
  · have := Nat.le_of_dvd pos (p.dvd_iff_not_coprime.mpr minus)
    omega

lemma continue_walk (obstruction : H1) (bypass : H2) (s l : ℕ) (hs : 1 ≤ s)
    (least : IsLeast {j : ℕ | 2 ≤ j ∧ HasUniqueBlockSum (blockSum s j)} l) :
    ∃ j : ℕ, 2 ≤ j ∧ HasUniqueBlockSum (blockSum (s+l) j) := by
  obtain ⟨hl,unique⟩ := least.1
  obtain ⟨p,a,hp,ha,form⟩ := unique_form hs hl unique
  let x := 2*s-1
  let d := x+2*l
  have ox : Odd x := by rw [Nat.odd_iff]; unfold x; omega
  have od : Odd d := by rw [Nat.odd_iff]; unfold d x; omega
  have ds : d = 2*(s+l)-1 := by unfold d x; omega
  have rep : d = 2^a+p := by unfold d x; rcases form with h|h <;> omega
  by_contra stop
  have miss (k : ℕ) (hk : 1 ≤ k) : ¬(d+2^k).Prime ∧ ¬(2^k-d : ℕ).Prime := by
    rw [← not_or,ds]
    exact fun h => stop (prime_exit (s+l) k (by omega) hk h)
  obtain ⟨M,B,hm,tail⟩ := obstruction d od (by omega) ⟨1,miss⟩
  obtain ⟨early,incoming⟩ := cover hm tail
  rcases bypass x l p a M ox hl hp ha form hm (incoming a p hp rep) (fun k h _ => early k h) with
      ⟨j,hj,lt,b,_,_,h⟩ | ⟨b,hb,_,h⟩
  · exact lt.not_ge (least.2 (show j ∈ {u : ℕ | 2 ≤ u ∧ HasUniqueBlockSum (blockSum s u)} from
        ⟨hj,edge (a := b) hs hj h⟩))
  · exact not_or.mpr (miss b hb) h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336897.main := by
  classical
  intro obstruction bypass
  let Good := {s : ℕ // 1 ≤ s ∧ ∃ l : ℕ, 2 ≤ l ∧ HasUniqueBlockSum (blockSum s l)}
  let length := fun s : Good => Nat.find s.property.2
  have least (s : Good) : IsLeast {j : ℕ | 2 ≤ j ∧ HasUniqueBlockSum (blockSum s.val j)} (length s) :=
    ⟨Nat.find_spec s.property.2,fun _ h => Nat.find_min' s.property.2 h⟩
  let first : Good := ⟨1,le_rfl,prime_exit 1 1 le_rfl le_rfl (Or.inl (by decide))⟩
  let advance := fun s : Good => (⟨s.val + length s,Nat.le_add_right _ _ |>.trans' s.property.1,
        continue_walk obstruction bypass _ _ s.property.1 (least s)⟩ : Good)
  let orbit := fun n : ℕ => advance^[n] first
  refine ⟨fun n => (orbit n).val,rfl,fun n => ⟨length (orbit n),least (orbit n),?_⟩⟩
  dsimp only [orbit]
  rw [Function.iterate_succ_apply']

end OMA.R_oeis_a336897_R1
