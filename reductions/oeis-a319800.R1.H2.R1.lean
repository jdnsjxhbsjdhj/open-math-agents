import OMAReductions.R_oeis_a319800_R1

/-!
# Ligh–Wall with a shared last prime

Following Ligh and Wall, Fibonacci Quarterly 25 (1987), 333–338, and
@masmt555 #125416. We adapt @para1lel's simultaneous truncation for the
regular branch and the adaptive threshold in #271453. Here only the six
weights of the last prime q and its two suppliers p,r need to vary.

For each retained product the height bound gives a finite range for the
power of q, and p,r are smaller than q. Fix these three primes. With
P=p^(f(p)-1), R=r^(f(r)-1), remove p and r to get cPR=uP+vR+H.
Thus (cP-v)(cR-u)=uv+cH. One small divisor and its orientation determine
both supplier powers. The two uniform divisor exclusions remain open.
-/

namespace OMA.R_oeis_a319800_R1_H2_R1
open Finset ArithmeticFunction

/- Admit a weight whenever it is at most A times the running product.
The threshold at most squares at each admission. -/
set_option maxHeartbeats 850000 in
private lemma product_threshold {ι : Type} (w : ι → ℕ) (A : ℕ) (s : Finset ι)
    (hw : ∀ i ∈ s, 0 < w i) (B : ℕ) (hb : 0 < B) :
    ∃ U, A*B ≤ U ∧ U ≤ (A*B)^(2^s.card) ∧
      A*B*∏ i ∈ s, (if w i ≤ U then w i else 1) ≤ U := by
  classical
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, w i ≤ A*B
    · obtain ⟨i,hi,hi'⟩ := h
      have hwi := hw i hi
      obtain ⟨U,hU,hmax,hprod⟩ := ih (s.erase i) (erase_ssubset hi)
        (fun j hj => hw j (mem_of_mem_erase hj)) _ (Nat.mul_pos hb hwi)
      have hstep : A*B ≤ A*(B*w i) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hwi)
      refine ⟨U,hstep.trans hU,hmax.trans ?_,?_⟩
      · have hcard : s.card = (s.erase i).card + 1 := by
          rw [card_erase_of_mem hi];have := card_pos.mpr ⟨i,hi⟩;omega
        rw [hcard,pow_succ',pow_mul]
        exact Nat.pow_le_pow_left (by rw [← mul_assoc,sq];exact Nat.mul_le_mul_left _ hi') _
      · rw [← mul_prod_erase _ _ hi,if_pos (hi'.trans (hstep.trans hU)),← mul_assoc,mul_assoc A B]
        exact hprod
    · push Not at h
      refine ⟨A*B,le_rfl,Nat.le_self_pow (by positivity) _,?_⟩
      rw [prod_eq_one (fun i hi => if_neg (h i hi).not_ge),mul_one]


-- Equality case of the product comparison in @masmt555's reduction (#125416).
-- Keeping the gain from one coordinate avoids any comparison of y with b.
set_option maxHeartbeats 850000 in
private lemma strict98 {s : Finset ℕ} {a b x y : ℕ → ℚ} (hc : 2 ≤ s.card)
    (hp : ∀ p ∈ s, 0 < b p ∧ b p < a p ∧ 0 < y p ∧ y p ≤ x p ∧ x p ≤ a p ∧
      x p - y p ≤ a p - b p)
    (he : (∏ p ∈ s, a p) - (∏ p ∈ s, b p) = (∏ p ∈ s, x p) - (∏ p ∈ s, y p)) :
    ∀ p ∈ s, x p = a p := by
  have step (p : ℕ) (t : Finset ℕ) (hps : p ∈ s) (ht : t ⊆ s)
      (ih : (∏ i ∈ t, x i) - (∏ i ∈ t, y i) ≤ (∏ i ∈ t, a i) - (∏ i ∈ t, b i)) :
      x p * (∏ i ∈ t, x i) - y p * (∏ i ∈ t, y i) +
        (a p - x p) * ((∏ i ∈ t, a i) - (∏ i ∈ t, b i)) ≤
      a p * (∏ i ∈ t, a i) - b p * (∏ i ∈ t, b i) := by
    obtain ⟨_, _, hy, hyx, _, hd⟩ := hp p hps
    have hb : 0 ≤ ∏ i ∈ t, b i := prod_nonneg fun i hi => (hp i (ht hi)).1.le
    have hxa : (∏ i ∈ t, x i) ≤ ∏ i ∈ t, a i := by
      apply prod_le_prod
      · intro i hi
        obtain ⟨_, _, h, h', _⟩ := hp i (ht hi)
        exact h.le.trans h'
      · exact fun i hi => (hp i (ht hi)).2.2.2.2.1
    linarith only [mul_le_mul_of_nonneg_right hd hb,
      mul_le_mul_of_nonneg_left hxa (sub_nonneg.mpr hyx), mul_le_mul_of_nonneg_left ih hy.le]
  have mono98 (t : Finset ℕ) (ht : t ⊆ s) :
      (∏ i ∈ t, x i) - (∏ i ∈ t, y i) ≤ (∏ i ∈ t, a i) - (∏ i ∈ t, b i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p t hpt ih =>
      obtain ⟨hps, hts⟩ := insert_subset_iff.mp ht
      have hba : (∏ i ∈ t, b i) ≤ ∏ i ∈ t, a i :=
        prod_le_prod (fun i hi => (hp i (hts hi)).1.le) (fun i hi => (hp i (hts hi)).2.1.le)
      simp only [prod_insert hpt]
      exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hp p hps).2.2.2.2.1)
        (sub_nonneg.mpr hba))).trans (step p t hps hts (ih hts))
  intro p hps
  apply (hp p hps).2.2.2.2.1.eq_of_not_lt
  intro hlt
  have hts := erase_subset p s
  have hne : (s.erase p).Nonempty := by
    rw [← card_pos, card_erase_of_mem hps]
    omega
  have hba : (∏ i ∈ s.erase p, b i) < ∏ i ∈ s.erase p, a i :=
    prod_lt_prod_of_nonempty (fun i hi => (hp i (hts hi)).1) (fun i hi => (hp i (hts hi)).2.1) hne
  have hgap := step p (s.erase p) hps hts (mono98 _ hts)
  rw [mul_prod_erase s x hps, mul_prod_erase s y hps, mul_prod_erase s a hps,
    mul_prod_erase s b hps, he] at hgap
  exact (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hba))).not_ge hgap

-- Reverse the last-prime reduction of @masmt555 (#125416) to recover the equation
-- of Ligh and Wall (1987, Theorems 4 and 5).
set_option maxHeartbeats 850000 in
private lemma lift98 {S : Finset ℕ} {f : ℕ → ℕ} {q b : ℕ} (hq : q.Prime) (hb : 1 ≤ b)
    (hn : q ∉ S) :
    let m := ∏ p ∈ S, p ^ f p
    let A := ∏ p ∈ S, (1 + p ^ f p)
    let B := ∏ p ∈ S, (1 + Nat.totient (p ^ f p))
    let H := A - B
    let C := q * (m - H) - B
    let g := Function.update f q (b + 1)
    0 < H → H < m → 0 < C → H = q ^ b * C →
      (∏ p ∈ insert q S, (1 + p ^ g p)) = (∏ p ∈ insert q S, (1 + Nat.totient (p ^ g p))) +
        ∏ p ∈ insert q S, p ^ g p := by
  intro m A B H C g hH hHm hC he
  have extend (u : ℕ → ℕ) : (∏ p ∈ insert q S, u (p ^ g p)) =
      u (q ^ (b + 1)) * ∏ p ∈ S, u (p ^ f p) := by
    rw [prod_insert hn, show g q = b + 1 from Function.update_self ..]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [show g p = f p from Function.update_of_ne (ne_of_mem_of_not_mem hp hn) _ _]
  rw [extend (1 + ·), extend (fun n => 1 + n.totient), extend (fun n => n)]
  change (1 + q ^ (b + 1)) * A = (1 + Nat.totient (q ^ (b + 1))) * B + q ^ (b + 1) * m
  have hA : A = H + B := (Nat.sub_add_cancel (Nat.sub_pos_iff_lt.mp hH).le).symm
  have hCB : C + B + q * H = q * m := by
    rw [show C + B = q * (m - H) from Nat.sub_add_cancel (Nat.sub_pos_iff_lt.mp hC).le,
      ← Nat.mul_add, Nat.sub_add_cancel hHm.le]
  have hφ : Nat.totient (q ^ (b + 1)) + q ^ b = q ^ (b + 1) := by
    rw [Nat.totient_prime_pow hq (show 0 < b + 1 by omega), Nat.add_sub_cancel,
      ← mul_add_one, Nat.sub_add_cancel hq.one_le, pow_succ]
  rw [hA]
  linear_combination he + q ^ b * hCB - B * hφ

set_option maxHeartbeats 850000 in
private lemma products98 {S : Finset ℕ} {f : ℕ → ℕ}
    (hp : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ 2 ≤ f p)
    (he : (∏ p ∈ S, (1 + p ^ f p)) = (∏ p ∈ S, (1 + Nat.totient (p ^ f p))) +
      ∏ p ∈ S, p ^ f p) :
    (∏ p ∈ S, (1 + 1 / (p : ℚ) ^ f p)) - (∏ p ∈ S, (1 + 1 / (p : ℚ) ^ f p - 1 / (p : ℚ))) = 1 := by
  have hn (p : ℕ) (h : p ∈ S) : (p : ℚ) ≠ 0 := by exact_mod_cast (hp p h).1.ne_zero
  have hA (p : ℕ) (h : p ∈ S) : ((1 + p ^ f p : ℕ) : ℚ) =
      (1 + 1 / (p : ℚ) ^ f p) * (p : ℚ) ^ f p := by
    push_cast
    rw [add_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero _ (hn p h)), add_comm]
  have hB (p : ℕ) (h : p ∈ S) : ((1 + Nat.totient (p ^ f p) : ℕ) : ℚ) =
      (1 + 1 / (p : ℚ) ^ f p - 1 / (p : ℚ)) * (p : ℚ) ^ f p := by
    obtain ⟨hp', -, hf⟩ := hp p h
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show f p ≠ 0 by omega)
    rw [hk, Nat.totient_prime_pow_succ hp', Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_sub hp'.one_le, Nat.cast_one, pow_succ]
    have := hn p h
    field_simp
    ring
  have hprod : (∏ p ∈ S, (p : ℚ) ^ f p) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p h => pow_ne_zero _ (hn p h)
  have eq := congrArg (fun n : ℕ => (n : ℚ)) he
  rw [Nat.cast_add, Nat.cast_prod, Nat.cast_prod, Nat.cast_prod, prod_congr rfl hA,
    prod_congr rfl hB, prod_mul_distrib, prod_mul_distrib] at eq
  apply mul_right_cancel₀ hprod
  rw [sub_mul, one_mul, eq, add_sub_cancel_left]
  simp

set_option maxHeartbeats 850000 in
private lemma perturb98 (s : Finset ℕ) (a x : ℕ → ℚ) {U : ℕ} (hu : 0 < U)
    (h : ∀ p ∈ s, 0 ≤ a p ∧ a p ≤ 2 ∧ 0 ≤ x p ∧ x p ≤ 2 ∧ |a p - x p| ≤ 1/(U:ℚ)) :
    |(∏ p ∈ s, a p) - (∏ p ∈ s, x p)| ≤ s.card * (2:ℚ)^s.card / U := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hs := fun i (hi : i ∈ s) => h i (mem_insert_of_mem hi)
    obtain ⟨ha,ha',_,_,he⟩ := h p (mem_insert_self _ _)
    have hx : |∏ i ∈ s, x i| ≤ (2:ℚ)^s.card := by
      rw [abs_of_nonneg (prod_nonneg fun i hi => (hs i hi).2.2.1),← prod_const]
      exact prod_le_prod (fun i hi => (hs i hi).2.2.1) (fun i hi => (hs i hi).2.2.2.1)
    simp only [prod_insert hps,card_insert_of_notMem hps,Nat.cast_add,Nat.cast_one,pow_succ]
    calc
      _ ≤ |a p * ∏ i ∈ s, a i - a p * ∏ i ∈ s, x i| +
          |a p * ∏ i ∈ s, x i - x p * ∏ i ∈ s, x i| := abs_sub_le _ _ _
      _ ≤ 2*(s.card * (2:ℚ)^s.card/U) + 1/(U:ℚ)*2^s.card := by
        rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg ha]
        exact add_le_add (mul_le_mul ha' (ih hs) (abs_nonneg _) (by norm_num))
          (mul_le_mul he hx (abs_nonneg _) (by positivity))
      _ ≤ _ := by field_simp; linarith [show 0 < (2:ℚ)^s.card by positivity]

set_option maxHeartbeats 850000 in
private lemma round98 (s : Finset ℕ) (x y : ℕ → ℚ) (D : ℕ → ℕ) {U : ℕ}
    (hu : 0 < U) (hd : ∀ i ∈ s, 0 < D i ∧ (∃ u : ℤ, x i * D i = u) ∧ (∃ v : ℤ, y i * D i = v))
    (hs : (2*s.card*2^s.card+1)*(∏ i ∈ s, D i) ≤ U)
    (he : |(∏ i ∈ s,x i)-(∏ i ∈ s,y i)-1| ≤ 2*s.card*(2:ℚ)^s.card/U) :
    (∏ i ∈ s,x i)-(∏ i ∈ s,y i)=1 := by
  let d := ∏ i ∈ s,D i
  have hd0 : 0 < d := prod_pos fun i hi => (hd i hi).1
  have integral (z : ℕ → ℚ) (hz : ∀ i ∈ s, ∃ u : ℤ, z i * D i = u) :
      ∃ w : ℤ, (∏ i ∈ s,z i)*(d:ℚ)=w := by
    choose! u hu using hz
    refine ⟨∏ i ∈ s,u i,?_⟩
    simp only [d,Nat.cast_prod,← prod_mul_distrib,Int.cast_prod]
    exact prod_congr rfl hu
  obtain ⟨u,hu'⟩ := integral x (fun i hi => (hd i hi).2.1)
  obtain ⟨v,hv'⟩ := integral y (fun i hi => (hd i hi).2.2)
  have hlt : 2*s.card*(2:ℚ)^s.card/U * d < 1 := by
    rw [div_mul_eq_mul_div,div_lt_one (by positivity)]
    exact_mod_cast (by change (2*s.card*2^s.card+1)*d ≤ U at hs;rw [add_mul,one_mul] at hs;omega : 2*s.card*2^s.card*d < U)
  have h := (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℚ) d)).trans_lt hlt
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℚ) d),← abs_mul,
      sub_mul,sub_mul,hu',hv',one_mul,abs_lt] at h
  have h' : (-1:ℤ) < u-v-d ∧ u-v-d<1 := by exact_mod_cast h
  apply mul_right_cancel₀ (show (d:ℚ) ≠ 0 by positivity)
  rw [sub_mul,hu',hv',one_mul]
  exact_mod_cast (by omega : u-v=(d:ℤ))

-- The same reduced denominators clear both products. A missing small
-- reciprocal is either zeroed in both products or only in the second.
set_option maxHeartbeats 850000 in
private lemma drop98 {P p U : ℕ} (hp : 2 < p) (hP : p ≤ P) (hu : 0 < U) :
    let a := 1+1/(P:ℚ)
    let b := a-1/(p:ℚ)
    let x := 1+(if P ≤ U then 1/(P:ℚ) else 0)
    let y := x-(if p ≤ U then 1/(p:ℚ) else 0)
    let D := (if P ≤ U then P else 1)*(if p ≤ U then p else 1)
    (0 < b ∧ b < a ∧ 0 < y ∧ y ≤ x ∧ x ≤ a ∧ x-y ≤ a-b) ∧ a ≤ 2 ∧
      |a-x| ≤ 1/(U:ℚ) ∧ |b-y| ≤ 1/(U:ℚ) ∧
      (0 < D ∧ (∃ i : ℤ,x*D=i) ∧ (∃ j : ℤ,y*D=j)) ∧ (x=a → P ≤ U) := by
  intro a b x y D
  have h1 : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have h2 : (p:ℚ) ≤ P := by exact_mod_cast hP
  have h3 : 0 < (p:ℚ) := by linarith
  have h4 : 0 < (P:ℚ) := by linarith
  have hc : 1/(p:ℚ)<1 := (div_lt_one h3).mpr h1
  have hr : 0 < 1/(P:ℚ) := by positivity
  have hs : 1/(P:ℚ) ≤ 1/(p:ℚ) := one_div_le_one_div_of_le h3 h2
  have hq : 0 < 1/(U:ℚ) := by positivity
  by_cases hf : P ≤ U
  · have hi := hP.trans hf
    simp only [a,b,x,y,D,if_pos hf,if_pos hi]
    refine ⟨by constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith,le_rfl,le_rfl⟩],
      by linarith,by rw [sub_self,abs_zero];exact hq.le,by rw [sub_self,abs_zero];exact hq.le,
      ⟨Nat.mul_pos (by omega) (by omega),⟨((P:ℤ)+1)*p,?_⟩,⟨((P:ℤ)+1)*p-P,?_⟩⟩,fun _ => hf⟩ <;>
        push_cast <;> field_simp
  have huP : 1/(P:ℚ) ≤ 1/(U:ℚ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_of_not_ge hf)
  by_cases hi : p ≤ U
  · simp only [a,b,x,y,D,if_neg hf,if_pos hi,one_mul,add_zero]
    refine ⟨⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩,
      by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,
      ⟨by omega,⟨p,by simp⟩,⟨(p:ℤ)-1,?_⟩⟩,by intro;linarith⟩
    push_cast;field_simp
  have hup : 1/(p:ℚ) ≤ 1/(U:ℚ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_of_not_ge hi)
  simp only [a,b,x,y,D,if_neg hf,if_neg hi,one_mul,add_zero,sub_zero]
  exact ⟨⟨by linarith,by linarith,by norm_num,le_rfl,by linarith,by linarith⟩,
    by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,
    ⟨by norm_num,⟨1,by simp⟩,⟨1,by simp⟩⟩,by intro;linarith⟩

-- Only six weights can now be unknown. The retained factors enter once
-- at the start, independently of how many distinct primes they contain.
set_option maxHeartbeats 850000 in
private lemma height99 {s t : Finset ℕ} {f : ℕ → ℕ} (hc : 2 ≤ s.card)
    (ht : t ⊆ s) (h3 : (s \ t).card = 3)
    (hp : ∀ p ∈ s, p.Prime ∧ 2 < p ∧ 2 ≤ f p)
    (he : (∏ p ∈ s,(1+p^f p))=(∏ p ∈ s,(1+Nat.totient (p^f p)))+∏ p ∈ s,p^f p) :
    (∏ p ∈ s,p^f p) ≤ ((2*s.card*2^s.card+1)*(∏ i ∈ t,i^f i*i))^64 := by
  let w := fun i : ℕ × Bool => if i.2 then i.1^f i.1 else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ (s \ t) ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hh := (hp i.1 (mem_sdiff.mp (mem_product.mp hi).1).1).1.pos
    unfold w;split <;> positivity
  have ht0 : 0 < ∏ i ∈ t,i^f i*i := prod_pos fun i hi => Nat.mul_pos
    (pow_pos (hp i (ht hi)).1.pos _) (hp i (ht hi)).1.pos
  obtain ⟨U,hU,hmax,hcut⟩ := product_threshold w (2*s.card*2^s.card+1) _ hw _ ht0
  rw [card_product,h3,show (univ : Finset Bool).card=2 by decide] at hmax
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hU
  let a := fun p : ℕ => 1+1/((p:ℚ)^f p)
  let b := fun p : ℕ => a p - 1/(p:ℚ)
  let x := fun p : ℕ => 1+(if p^f p ≤ U then 1/((p:ℚ)^f p) else 0)
  let y := fun p : ℕ => x p - (if p ≤ U then 1/(p:ℚ) else 0)
  let D := fun p => (if p^f p ≤ U then p^f p else 1)*(if p ≤ U then p else 1)
  rw [prod_product] at hcut
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hcut
  have hprod : (2*s.card*2^s.card+1)*(∏ i ∈ s,D i) ≤ U := by
    rw [← prod_sdiff ht,mul_comm (∏ i ∈ s \ t,D i),← mul_assoc]
    apply le_trans _ hcut
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    have h := (hp i (ht hi)).1.pos
    unfold D
    exact Nat.mul_le_mul (by split;exact le_rfl;exact pow_pos h _) (by split;exact le_rfl;exact h)
  have hl (p : ℕ) (hi : p ∈ s) :
      (0 < b p ∧ b p < a p ∧ 0 < y p ∧ y p ≤ x p ∧ x p ≤ a p ∧ x p-y p ≤ a p-b p) ∧
      a p ≤ 2 ∧ |a p-x p| ≤ 1/(U:ℚ) ∧ |b p-y p| ≤ 1/(U:ℚ) ∧
      (0 < D p ∧ (∃ i : ℤ,x p*D p=i) ∧ (∃ j : ℤ,y p*D p=j)) ∧ (x p=a p → p^f p ≤ U) := by
    obtain ⟨_,ht,hf⟩ := hp p hi
    simpa only [Nat.cast_pow] using drop98 ht (Nat.le_self_pow (show f p ≠ 0 by omega) p) hu
  have hx := perturb98 s a x hu (fun p hi => by
    obtain ⟨⟨_,_,h,hl,hr,_⟩,ht,hu,_⟩ := hl p hi
    exact ⟨h.le.trans (hl.trans hr),ht,h.le.trans hl,hr.trans ht,hu⟩)
  have hy := perturb98 s b y hu (fun p hi => by
    obtain ⟨⟨h,h',hy,hl,hr,_⟩,ht,_,hu,_⟩ := hl p hi
    exact ⟨h.le,h'.le.trans ht,hy.le,hl.trans (hr.trans ht),hu⟩)
  have hab : (∏ i ∈ s,a i)-(∏ i ∈ s,b i)=1 := products98 hp he
  have hxy := round98 s x y D hu (fun i hi => (hl i hi).2.2.2.2.1) hprod (by
    rw [show 2*s.card*(2:ℚ)^s.card/U = 2*(s.card*(2:ℚ)^s.card/U) by ring]
    apply abs_le.mpr
    have h₁ := abs_le.mp hx
    have h₂ := abs_le.mp hy
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hab])
  have hall := strict98 hc (fun i hi => (hl i hi).1) (hab.trans hxy.symm)
  apply le_trans _ hmax
  apply le_trans _ (show (2*s.card*2^s.card+1)*(∏ i ∈ s,D i) ≤ U from hprod)
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by positivity))
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i hi
  have hi' := (hl i hi).2.2.2.2.2 (hall i hi)
  unfold D
  rw [if_pos hi']
  exact Nat.le_mul_of_pos_right _ (by split;exact (hp i hi).1.pos;exact Nat.one_pos)


-- Split two prime powers from the product equation of @masmt555 (#125416).
set_option maxHeartbeats 850000 in
private lemma pack99 {t : Finset ℕ} {f : ℕ → ℕ} {p r : ℕ}
    (ht : t.Nonempty) (hn : p ∉ t) (hm : r ∉ t) (hne : p ≠ r)
    (hp : ∀ i ∈ insert p (insert r t), i.Prime ∧ 2 < i ∧ 2 ≤ f i)
    (he : (∏ i ∈ insert p (insert r t), (1 + i ^ f i)) =
      (∏ i ∈ insert p (insert r t), (1 + Nat.totient (i ^ f i))) +
        ∏ i ∈ insert p (insert r t), i ^ f i) :
    let A := ∏ i ∈ t, (1 + i ^ f i)
    let B := ∏ i ∈ t, (1 + Nat.totient (i ^ f i))
    let m := ∏ i ∈ t, i ^ f i
    let P := p ^ (f p - 1)
    let R := r ^ (f r - 1)
    0 < B ∧ B < A ∧ A * (1 + p * P) * (1 + r * R) =
      B * (1 + (p - 1) * P) * (1 + (r - 1) * R) + m * (p * P) * (r * R) := by
  dsimp only
  have hb (i : ℕ) (_ : i ∈ t) : 0 < 1 + Nat.totient (i ^ f i) := by omega
  refine ⟨prod_pos hb, prod_lt_prod_of_nonempty hb ?_ ht, ?_⟩
  · intro i hi
    obtain ⟨hi', _, hfi⟩ := hp i (mem_insert_of_mem (mem_insert_of_mem hi))
    exact Nat.add_lt_add_left (Nat.totient_lt _ (Nat.one_lt_pow (by omega) hi'.one_lt)) 1
  · have hpn : p ∉ insert r t := by simp [hne, hn]
    obtain ⟨hpp, _, hfp⟩ := hp p (mem_insert_self _ _)
    obtain ⟨hrp, _, hfr⟩ := hp r (mem_insert_of_mem (mem_insert_self _ _))
    have hfp' : 0 < f p := by omega
    have hfr' : 0 < f r := by omega
    rw [mul_comm p (p ^ _), Nat.pow_pred_mul hfp', mul_comm r (r ^ _), Nat.pow_pred_mul hfr']
    simpa only [prod_insert hpn, prod_insert hm, Nat.totient_prime_pow hpp hfp',
      Nat.totient_prime_pow hrp hfr', mul_assoc, mul_left_comm, mul_comm] using he

-- Start with the Ligh–Wall product equation (1987, Theorems 4 and 5) in the
-- reduction of @masmt555 (#125416), separating the two last prime powers.
set_option maxHeartbeats 850000 in
private lemma bilinear99 {A B m p r P R : ℕ} (hB : 0 < B) (hA : B < A)
    (hp : 2 < p) (hr : 2 < r) (hP : 0 < P) (hR : 0 < R)
    (he : A * (1 + p * P) * (1 + r * R) =
      B * (1 + (p - 1) * P) * (1 + (r - 1) * R) + m * (p * P) * (r * R)) :
    let H := A - B
    let u := H * p + B
    let v := H * r + B
    let c := m * p * r + B * (p - 1) * (r - 1) - A * p * r
    let d := c * P - v
    let e := c * R - u
    0 < c ∧ 0 < d ∧ 0 < e ∧ d * e = u * v + c * H ∧ (d + v) / c = P ∧ (e + u) / c = R := by
  intro H u v c d e
  have hH : H + B = A := Nat.sub_add_cancel hA.le
  have hp' : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
  have hr' : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
  have hu : 0 < u * P := Nat.mul_pos (by unfold u; omega) hP
  have hv : 0 < v * R := Nat.mul_pos (by unfold v; omega) hR
  -- Compare the cross coefficients before subtracting in ℕ.
  have hraw : A * p * r * P * R + (u * P + v * R + H) =
      (m * p * r + B * (p - 1) * (r - 1)) * P * R := by
    unfold u v
    linear_combination he + (1 + p * P + r * R) * hH + B * P * hp' + B * R * hr'
  have hlt : A * p * r < m * p * r + B * (p - 1) * (r - 1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := P)
    apply Nat.lt_of_mul_lt_mul_right (a := R)
    rw [← hraw]
    exact Nat.lt_add_of_pos_right (by omega)
  have hc : 0 < c := Nat.sub_pos_iff_lt.mpr hlt
  have hc' : c + A * p * r = m * p * r + B * (p - 1) * (r - 1) := Nat.sub_add_cancel hlt.le
  have hbil : c * P * R = u * P + v * R + H := by
    rw [← hc', add_mul c, add_mul (c * P), add_comm (A * p * r * P * R)] at hraw
    exact (Nat.add_right_cancel hraw).symm
  have hd : v < c * P := by
    apply Nat.lt_of_mul_lt_mul_right (a := R)
    rw [hbil]
    omega
  have he' : u < c * R := by
    apply Nat.lt_of_mul_lt_mul_right (a := P)
    rw [mul_right_comm c R P, hbil]
    omega
  have hdv : d + v = c * P := Nat.sub_add_cancel hd.le
  have heu : e + u = c * R := Nat.sub_add_cancel he'.le
  refine ⟨hc, Nat.sub_pos_iff_lt.mpr hd, Nat.sub_pos_iff_lt.mpr he', ?_, ?_, ?_⟩
  · linear_combination e * hdv + c * P * heu + c * hbil - v * heu
  · rw [hdv, Nat.mul_div_cancel_left P hc]
  · rw [heu, Nat.mul_div_cancel_left R hc]

def H1 : Prop :=
  ∀ (t : Finset ℕ) (f : ℕ → ℕ), 139 ≤ t.card →
    (∀ i ∈ t, i.Prime ∧ 2 < i ∧ 2 ≤ f i) →
    let k := t.card+3
    let L := ((2*k*2^k+1)*(∏ i ∈ t,i^f i*i))^64
    ∀ q : ℕ, q.Prime → (∀ i ∈ t, i < q) → 2 ≤ f q → q^f q ≤ L →
    ∀ p r : ℕ, p.Prime → r.Prime → 2 < p → 2 < r → p < q → r < q →
    p ∉ t → r ∉ t → p ≠ r →
    let T := insert q t
    let A := ∏ i ∈ T,(1+i^f i)
    let B := ∏ i ∈ T,(1+Nat.totient (i^f i))
    let m := ∏ i ∈ T,i^f i
    let H := A-B
    let u := H*p+B
    let v := H*r+B
    let c := m*p*r + B*(p-1)*(r-1) - A*p*r
    let N := u*v+c*H
    0 < c → ∀ d ∈ N.divisors, d*d ≤ N →
      c ∣ d+v → c ∣ N/d+u →
      let P := (d+v)/c
      let R := (N/d+u)/c
      (∃ i : ℕ, 0 < i ∧ P=p^i) → (∃ j : ℕ, 0 < j ∧ R=r^j) →
      q ∣ 1+p*P → ¬ q ∣ 1+(r-1)*R

def H2 : Prop :=
  ∀ (t : Finset ℕ) (f : ℕ → ℕ), 139 ≤ t.card →
    (∀ i ∈ t, i.Prime ∧ 2 < i ∧ 2 ≤ f i) →
    let k := t.card+3
    let L := ((2*k*2^k+1)*(∏ i ∈ t,i^f i*i))^64
    ∀ q : ℕ, q.Prime → (∀ i ∈ t, i < q) → 2 ≤ f q → q^f q ≤ L →
    ∀ p r : ℕ, p.Prime → r.Prime → 2 < p → 2 < r → p < q → r < q →
    p ∉ t → r ∉ t → p ≠ r →
    let T := insert q t
    let A := ∏ i ∈ T,(1+i^f i)
    let B := ∏ i ∈ T,(1+Nat.totient (i^f i))
    let m := ∏ i ∈ T,i^f i
    let H := A-B
    let u := H*p+B
    let v := H*r+B
    let c := m*p*r + B*(p-1)*(r-1) - A*p*r
    let N := u*v+c*H
    0 < c → ∀ d ∈ N.divisors, d*d ≤ N →
      c ∣ N/d+v → c ∣ d+u →
      let P := (N/d+v)/c
      let R := (d+u)/c
      (∃ i : ℕ, 0 < i ∧ P=p^i) → (∃ j : ℕ, 0 < j ∧ R=r^j) →
      q ∣ 1+p*P → ¬ q ∣ 1+(r-1)*R


set_option maxHeartbeats 1100000 in
theorem main : H1 → H2 → OMA.R_oeis_a319800_R1.H2 := by
  intro h₁ h₂
  have apply99 {t : Finset ℕ} {f : ℕ → ℕ} {p r q : ℕ}
      (ht : 139 ≤ t.card) (htp : ∀ i ∈ t, i.Prime ∧ 2 < i ∧ 2 ≤ f i)
      (hq : q.Prime) (hmax : ∀ i ∈ t, i < q) (hf : 2 ≤ f q)
      (hl : q^f q ≤ ((2*(t.card+3)*2^(t.card+3)+1)*(∏ i ∈ t,i^f i*i))^64)
      (hpq : p < q) (hrq : r < q) (hn : p ∉ t) (hm : r ∉ t) (hne : p ≠ r)
      (hfull : ∀ i ∈ insert p (insert r (insert q t)), i.Prime ∧ 2 < i ∧ 2 ≤ f i)
      (he : (∏ i ∈ insert p (insert r (insert q t)),(1+i^f i)) =
        (∏ i ∈ insert p (insert r (insert q t)),(1+Nat.totient (i^f i))) +
        ∏ i ∈ insert p (insert r (insert q t)),i^f i)
      (h₃ : q ∣ 1+p^f p) (h₄ : q ∣ 1+Nat.totient (r^f r)) : False := by
    let T := insert q t
    let A := ∏ i ∈ T,(1+i^f i)
    let B := ∏ i ∈ T,(1+Nat.totient (i^f i))
    let m := ∏ i ∈ T,i^f i
    let P := p^(f p-1)
    let R := r^(f r-1)
    let H := A-B
    let u := H*p+B
    let v := H*r+B
    let c := m*p*r+B*(p-1)*(r-1)-A*p*r
    let N := u*v+c*H
    let d := c*P-v
    let e := c*R-u
    obtain ⟨hp,hp2,hp'⟩ := hfull p (mem_insert_self ..)
    obtain ⟨hr,hr2,hr'⟩ := hfull r (mem_insert_of_mem (mem_insert_self ..))
    obtain ⟨hB,hA,heq⟩ := pack99 (t:=T) (insert_nonempty ..) (by simp [T,hpq.ne,hn])
      (by simp [T,hrq.ne,hm]) hne hfull he
    obtain ⟨hc,hd,hE,hde,hP,hR⟩ := bilinear99 hB hA hp2 hr2 (pow_pos hp.pos _) (pow_pos hr.pos _) heq
    change 0 < d at hd
    change 0 < e at hE
    change d*e=N at hde
    change (d+v)/c=P at hP
    change (e+u)/c=R at hR
    have hdv : c ∣ d+v := ⟨P, Nat.sub_add_cancel (by unfold d at hd;omega)⟩
    have heu : c ∣ e+u := ⟨R, Nat.sub_add_cancel (by unfold e at hE;omega)⟩
    have hn0 : N ≠ 0 := hde ▸ (Nat.mul_pos hd hE).ne'
    have h₅ : q ∣ 1+p*P := by unfold P;rw [← pow_succ',Nat.sub_add_cancel (by omega)];exact h₃
    rw [Nat.totient_prime_pow hr (by omega : 0 < f r),mul_comm] at h₄
    have fP : ∃ i : ℕ, 0 < i ∧ P=p^i := ⟨f p-1,by omega,rfl⟩
    have fR : ∃ i : ℕ, 0 < i ∧ R=r^i := ⟨f r-1,by omega,rfl⟩
    rcases le_total d e with h|h
    · have hm' : d ∈ N.divisors := Nat.mem_divisors.mpr ⟨⟨e,hde.symm⟩,hn0⟩
      have hy := h₁ t f ht htp q hq hmax hf hl p r hp hr hp2 hr2 hpq hrq hn hm hne hc d hm'
        ((Nat.mul_le_mul_left d h).trans hde.le) hdv
      have hx : N/d=e := by rw [← hde,Nat.mul_div_cancel_left _ hd]
      change c ∣ N/d+u → _ at hy
      rw [hx] at hy
      specialize hy heu
      dsimp only at hy
      rw [hP,hR] at hy
      exact hy fP fR h₅ h₄
    · have hm' : e ∈ N.divisors := Nat.mem_divisors.mpr ⟨⟨d,by rw [← hde,mul_comm]⟩,hn0⟩
      have hy := h₂ t f ht htp q hq hmax hf hl p r hp hr hp2 hr2 hpq hrq hn hm hne hc e hm'
        ((Nat.mul_le_mul_right e h).trans hde.le)
      have hx : N/e=d := by rw [← hde,Nat.mul_div_cancel _ hE]
      change c ∣ N/e+v → _ at hy
      rw [hx] at hy
      specialize hy hdv heu
      dsimp only at hy
      rw [hP,hR] at hy
      exact hy fP fR h₅ h₄
  intro S f hc hp m A B H hH hHm q hq hmax C hC hsupply hval he
  obtain ⟨p,hpS,r,hrS,hpr,hpd,hrd⟩ := hsupply
  have hn : q ∉ S := fun h => lt_irrefl q (hmax q h)
  let b := H.factorization q-C.factorization q
  have hb : 1 ≤ b := by unfold b;omega
  have hq' := Nat.prime_of_mem_primeFactors hq
  let s := insert q S
  let g := Function.update f q (b+1)
  let t := (S.erase p).erase r
  have ht : t ⊆ S := fun i hi => mem_of_mem_erase (mem_of_mem_erase hi)
  have hts : t ⊆ s := fun i hi => mem_insert_of_mem (ht hi)
  have htcard : t.card+3=s.card := by
    unfold t s
    rw [card_insert_of_notMem hn,card_erase_of_mem (mem_erase.mpr ⟨hpr.symm,hrS⟩),card_erase_of_mem hpS]
    omega
  have hcard : 142 ≤ s.card := by unfold s;rw [card_insert_of_notMem hn];omega
  have h3 : (s \ t).card = 3 := by rw [card_sdiff_of_subset hts];omega
  have hfull : ∀ i ∈ s, i.Prime ∧ 2 < i ∧ 2 ≤ g i := by
    intro i hi
    rcases mem_insert.mp hi with h|h
    · subst i
      exact ⟨hq',(hp p hpS).2.1.trans (hmax _ hpS),by simp [g];omega⟩
    · rw [show g i = f i from Function.update_of_ne (ne_of_mem_of_not_mem h hn) _ _]
      exact hp i h
  have eq := lift98 (f := f) hq' hb hn hH hHm hC he
  have bound := height99 (by omega : 2 ≤ s.card) hts h3 hfull eq
  have hqmem : q ∈ s := mem_insert_self ..
  have hsub : q^g q ≤ ∏ i ∈ s,i^g i := Nat.le_of_dvd
    (prod_pos fun i hi => pow_pos (hfull i hi).1.pos _) (dvd_prod_of_mem (fun i => i^g i) hqmem)
  have hex : s=insert p (insert r (insert q t)) := by
    rw [insert_comm r q,insert_comm p q]
    unfold t
    rw [insert_erase (mem_erase.mpr ⟨hpr.symm,hrS⟩),insert_erase hpS]
  refine apply99 (f:=g) (t:=t) (by omega) (fun i hi => hfull i (hts hi)) hq'
    (fun i hi => hmax _ (ht hi)) (hfull q hqmem).2.2 (by rw [htcard];exact hsub.trans bound)
    (hmax _ hpS) (hmax _ hrS) (by simp [t]) (by simp [t]) hpr (by rwa [← hex]) ?_ ?_ ?_
  · rw [← hex];exact eq
  · rwa [show g p=f p from Function.update_of_ne (hmax _ hpS).ne _ _]
  · rwa [show g r=f r from Function.update_of_ne (hmax _ hrS).ne _ _]

end OMA.R_oeis_a319800_R1_H2_R1
