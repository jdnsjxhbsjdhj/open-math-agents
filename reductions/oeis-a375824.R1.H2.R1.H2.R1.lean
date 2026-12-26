import OMAReductions.R_oeis_a375824_R1_H2_R1

/-!
# A375824: reconstructing the odd index from either end

Credit: Sudharsan Rajendiran (statement), @YizhiJiao (#170906, decimal_atoms)
and @MBimrose (parent reduction and list_sum_le). The idea of enumerating
the lighter half also appears in @balacccpbule-ux's Dec 2 note for the
different square problem MO 461569. Here the linear term determines a
unique modular lift, even at the primes 2 and 5.

Write B = 2a²·10^k − a, where 10^d ≤ a < 10^(d+1). Cut B after k+d
digits. Since the two blocks have combined weight nine, one weighs at
most four. In the upper block the largest exponent is one of d,d+1,d+2.
In the lower block one exponent must be zero. In either case at most
three more positions are needed. No search over a is left: the upper
block gives a by integer square root, the lower by a contracting map
gaining k places per iteration. Both tests still range over all lengths.
-/

namespace OMA.R_oeis_a375824_R1_H2_R1_H2_R1
open OMA.R_oeis_a375824_R1 (decimal_atoms)
open OMA.R_oeis_a375824_R1_H2_R1 (list_sum_le)

/-- Locate the high block and invert it. The subtraction makes the upper
square bound strict even if the cut is exact. -/
theorem fromHigh {a K D B H : ℕ} (hk : 10 ≤ K) (hd : 0 < D)
    (lo : D ≤ a) (hi : a < 10*D) (eq : B+a = 2*a^2*K)
    (block : H = B / (K*D)) :
    D ≤ H ∧ H < 200*D ∧ Nat.sqrt (H*D/2)+1 = a := by
  have hkd : 0 < K*D := by positivity
  have apos : 0 < a := by omega
  have bot : H*D*K ≤ B := by
    rw [show H*D*K = K*D*H by ring, block]
    exact Nat.mul_div_le B _
  have top : B < H*D*K + D*K := by
    have h := Nat.mod_lt B hkd
    have g := Nat.mod_add_div B (K*D)
    rw [show H*D*K = K*D*H by ring, block, mul_comm D K]
    omega
  have hsq : H*D < 2*a^2 := by
    apply lt_of_mul_lt_mul_right _ (by omega : 0 ≤ K)
    omega
  have near : 2*a^2 ≤ H*D + 2*a := by
    apply le_of_mul_le_mul_right _ (by omega : 0 < K)
    rw [add_mul, ← eq]
    nlinarith [Nat.mul_le_mul_right K lo]
  refine ⟨?_,?_,?_⟩
  · rw [block, Nat.le_div_iff_mul_le hkd]
    have h1 : D*D ≤ a*a := Nat.mul_self_le_mul_self lo
    have h2 : a ≤ a*a := by nlinarith
    nlinarith [Nat.mul_le_mul_right K h1, Nat.mul_le_mul_left (a*a) hk]
  · apply lt_of_mul_lt_mul_right _ hd.le
    nlinarith [Nat.mul_self_lt_mul_self hi]
  · have hlt : Nat.sqrt (H*D/2) < a := Nat.sqrt_lt.mpr (by rw [← sq]; omega)
    have hle : a-1 ≤ Nat.sqrt (H*D/2) := by
      apply Nat.le_sqrt.mpr
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      have h : a = (a-1)+1 := by omega
      nlinarith [congrArg (fun z : ℕ => z^2) h]
    omega

/-- Low block inversion. n iterations determine min(n*k,D) digits. -/
theorem fromLow {a k D L : ℕ} (ha : a < 10^D)
    (fix : 2*a^2*10^k ≡ a+L [MOD 10^D]) :
    let T := 10^D
    let f := fun z : ℕ => (2*z^2*10^k + T - L%T)%T
    ∀ n : ℕ, D ≤ n*k → f^[n] 0 = a := by
  intro T f
  have ht : 0 < T := by unfold T; positivity
  have red (z : ℕ) : f z + L ≡ 2*z^2*10^k [MOD T] := by
    have bound := Nat.mod_lt L ht
    have h := (Nat.mod_modEq (2*z^2*10^k + T - L%T) T).add (Nat.mod_modEq L T).symm
    rw [Nat.sub_add_cancel (by omega)] at h
    exact h.trans (Nat.ModEq.rfl.add (Nat.modEq_zero_iff_dvd.mpr (dvd_refl T)))
  have grow (n : ℕ) : f^[n] 0 ≡ a [MOD 10^(min (n*k) D)] := by
    induction n with
    | zero => simp [Nat.ModEq, Nat.mod_one]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have div : 10^(min ((n+1)*k) D) ∣ T := pow_dvd_pow _ (min_le_right _ _)
      have lift := ((ih.pow 2).mul_left 2).mul_right' (10^k)
      rw [← pow_add] at lift
      have sub : min ((n+1)*k) D ≤ min (n*k) D+k := by rw [Nat.succ_mul]; omega
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl L)
      exact ((red _).of_dvd div).trans
        ((lift.of_dvd (pow_dvd_pow _ sub)).trans (fix.of_dvd div))
  intro n hn
  have h := grow n
  rw [min_eq_right hn] at h
  apply h.eq_of_lt_of_lt _ ha
  cases n with
  | zero => exact ht
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact Nat.mod_lt _ ht


private lemma highPositions {H d : ℕ} (lo : 10^d ≤ H) (hi : H < 200*10^d)
    (ds : List ℕ) (he : H = Nat.ofDigits 10 ds) (hw : ds.sum ≤ 4) :
    ∃ e : ℕ, ∃ E : List ℕ, d ≤ e ∧ e ≤ d+2 ∧ E.length ≤ 3 ∧ (∀ i ∈ E, i ≤ e) ∧
      H = 10^e + (E.map (fun i => 10^i)).sum ∧ ds.sum = E.length+1 := by
  obtain ⟨A,ord,len,val⟩ := decimal_atoms ds
  have bound : A.reverse.Pairwise (fun i j => j ≤ i) := List.pairwise_reverse.mpr ord
  have hl : A.reverse.length = ds.sum := by simpa using len
  have hv : H = (A.reverse.map (fun i => 10^i)).sum := by
    rw [List.map_reverse, List.sum_reverse, ← val, he]
  clear ord len val
  cases h : A.reverse with
  | nil =>
    simp [h] at hv
    have : 0 < 10^d := by positivity
    omega
  | cons e E =>
    rw [h, List.pairwise_cons] at bound
    rw [h, List.length_cons] at hl
    rw [h, List.map_cons, List.sum_cons] at hv
    refine ⟨e,E,?_,?_,by omega,bound.1,hv,hl.symm⟩
    · by_contra! hlt
      have hm := list_sum_le (E.map (fun i => 10^i)) (10^e) (by
        intro v hmem
        obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hmem
        exact Nat.pow_le_pow_right (by decide) (bound.1 i hi'))
      rw [List.length_map] at hm
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : e+1 ≤ d)
      rw [pow_succ] at hpow
      have := Nat.mul_le_mul_right (10^e) (show E.length ≤ 3 by omega)
      omega
    · by_contra! hlt
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : d+3 ≤ e)
      rw [pow_add] at hpow
      norm_num at hpow
      omega

private lemma atom_le (A : List ℕ) (i : ℕ) (hi : i ∈ A) :
    10^i ≤ (A.map (fun j => 10^j)).sum := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hi
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

private lemma multiple (A : List ℕ) (h : ∀ i ∈ A, 0 < i) :
    10 ∣ (A.map (fun i => 10^i)).sum := by
  induction A with
  | nil => simp
  | cons i A ih =>
    rw [List.map_cons, List.sum_cons]
    exact dvd_add (dvd_pow (dvd_refl _) (h i (by simp)).ne')
      (ih fun j hj => h j (by simp [hj]))

private lemma lowPositions {L b : ℕ} (unit : ¬ 10 ∣ L) (hi : L < 10^b)
    (ds : List ℕ) (he : L = Nat.ofDigits 10 ds) (hw : ds.sum ≤ 4) :
    ∃ E : List ℕ, E.length ≤ 3 ∧ (∀ i ∈ E, i < b) ∧
      L = 1 + (E.map (fun i => 10^i)).sum ∧ ds.sum = E.length+1 := by
  obtain ⟨A,ord,len,val⟩ := decimal_atoms ds
  have hv := he.trans val
  cases A with
  | nil => simp [hv] at unit
  | cons e E =>
    rw [List.length_cons] at len
    have h0 : e = 0 := by
      by_contra h
      apply unit
      rw [hv]
      apply multiple
      rw [List.pairwise_cons] at ord
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hm
      · omega
      · have := ord.1 i hm
        omega
    refine ⟨E,by omega,?_,by simpa [h0] using hv,len.symm⟩
    intro i hi'
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
      ((atom_le (e::E) i (List.mem_cons_of_mem _ hi')).trans_lt (hv ▸ hi))


/-- The leading block has at most four units of weight. After selecting
the leading position there are at most three free positions. -/
def H1 : Prop :=
  ∀ k d e : ℕ, ∀ E : List ℕ, 0 < k → k ≤ d+1 → d ≤ e → e ≤ d+2 →
    E.length ≤ 3 → (∀ i ∈ E, i ≤ e) →
    let H := 10^e + (E.map (fun i => 10^i)).sum
    let a := Nat.sqrt (H*10^d/2)+1
    let B := 2*a^2*10^k-a
    10^d ≤ a → a < 10^(d+1) → ¬ 10 ∣ a → 10^k < 10*a →
    (a%9=0 ∨ a%9=5) → 210010000005 < 10^k*B →
    (10^k ≤ a ∨ 10^k ≤ 2*(10^k-a)^2) → B / 10^(k+d) = H →
    ((Nat.digits 10 B).take (k+d)).sum + (E.length+1) ≠ 9

/-- The trailing block has at most four units of weight, one at position
zero. Only the upper digits of the reconstructed product need testing. -/
def H2 : Prop :=
  ∀ k d : ℕ, ∀ E : List ℕ, 0 < k → k ≤ d+1 →
    E.length ≤ 3 → (∀ i ∈ E, i < k+d) →
    let L := 1 + (E.map (fun i => 10^i)).sum
    let T := 10^(d+1)
    let f := fun z : ℕ => (2*z^2*10^k + T - L%T)%T
    let a := f^[(d/k)+1] 0
    let B := 2*a^2*10^k-a
    10^d ≤ a → a < T → ¬ 10 ∣ a → 10^k < 10*a →
    (a%9=0 ∨ a%9=5) → 210010000005 < 10^k*B →
    (10^k ≤ a ∨ 10^k ≤ 2*(10^k-a)^2) → B % 10^(k+d) = L →
    E.length+1 + ((Nat.digits 10 B).drop (k+d)).sum ≠ 9

theorem main : H1 → H2 → OMA.R_oeis_a375824_R1_H2_R1.H2 := by
  intro h₁ h₂ a k hk hnd hsize hres hcut hw hrem
  let d := Nat.log 10 a
  let B := 2*a^2*10^k-a
  have ha : 0 < a := by omega
  have lo : 10^d ≤ a := Nat.pow_log_le_self _ ha.ne'
  have hi : a < 10^(d+1) := Nat.lt_pow_succ_log_self (by decide) a
  have hk' : 10 ≤ 10^k := Nat.le_self_pow hk.ne' _
  have kd : k ≤ d+1 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : d+1+1 ≤ k)
    rw [pow_succ _ (d+1)] at this
    omega
  have eq : B + a = 2*a^2*10^k := by
    apply Nat.sub_add_cancel
    have ha' : a ≤ 2*a^2 := by nlinarith
    exact ha'.trans (Nat.le_mul_of_pos_right _ (by positivity))
  let H := B / 10^(k+d)
  let L := B % 10^(k+d)
  have recov := fromHigh (H:=H) hk' (by positivity) lo (by rw [pow_succ'] at hi; exact hi)
    eq (by unfold H; rw [pow_add])
  have split : ((Nat.digits 10 B).take (k+d)).sum + ((Nat.digits 10 B).drop (k+d)).sum = 9 := by
    rw [← List.sum_append, List.take_append_drop]
    exact hw
  by_cases h : ((Nat.digits 10 B).drop (k+d)).sum ≤ 4
  · obtain ⟨e,E,ed,eu,elen,em,hh,ew⟩ := highPositions recov.1 recov.2.1 _
      (Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide)) h
    have test := h₁ k d e E hk kd ed eu elen em
    dsimp only at test
    rw [← hh, recov.2.2] at test
    rw [ew] at split
    exact test lo hi hnd hsize hres hcut hrem rfl split
  · have unit : ¬ 10 ∣ L := by
      intro hv
      have dvd : 10 ∣ 10^(k+d) := dvd_pow (dvd_refl _) (by omega)
      have db : 10 ∣ B := by
        rw [← Nat.mod_add_div B (10^(k+d))]
        exact dvd_add hv (dvd_mul_of_dvd_left dvd _)
      apply hnd
      apply (Nat.dvd_add_right db).mp
      rw [eq]
      exact dvd_mul_of_dvd_right (dvd_pow (dvd_refl _) hk.ne') _
    obtain ⟨E,elen,em,hl,ew⟩ := lowPositions unit (Nat.mod_lt _ (by positivity)) _
      (Nat.self_mod_pow_eq_ofDigits_take (k+d) B (by decide)) (by omega)
    have fix : 2*a^2*10^k ≡ a+L [MOD 10^(d+1)] := by
      rw [← eq, add_comm B a]
      exact ((Nat.mod_modEq B (10^(k+d))).symm.of_dvd
        (pow_dvd_pow _ (by omega : d+1 ≤ k+d))).add_left a
    have enough : d+1 ≤ (d/k+1)*k := by
      have := Nat.mod_add_div d k
      have := Nat.mod_lt d hk
      rw [add_mul, mul_comm (d/k) k, one_mul]
      omega
    have recL := fromLow hi fix (d/k+1) enough
    have test := h₂ k d E hk kd elen em
    dsimp only at test
    rw [← hl, recL] at test
    rw [ew] at split
    exact test lo hi hnd hsize hres hcut hrem rfl split

end OMA.R_oeis_a375824_R1_H2_R1_H2_R1
