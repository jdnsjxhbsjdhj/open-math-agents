import OMAReductions.R_oeis_a387731_R2

-- Reduction oeis-a387731.R2.H1.R1 of step oeis-a387731.R2.H1
-- Credit: @GTXFerrari

/-!
# A387731 and the number of primes in a prefix

If a composite p fills the least unused slot at odd index j, every
prime below p has already appeared. Beyond a short initial range there
are more than sqrt(6p) such primes. Thus a linear bound on the delay
of composite terms, together with a square-root bound on the number
of prime terms, rules out this event. Neither hypothesis assumes a
parity law or makes any reference to least unused values.

Reference for the rule and the initial numerical comparison is
https://oeis.org/A387731 (Rémy Sigrist). The certificate below
is verified directly against the defining Lean recurrence.
-/

namespace OMA.R_oeis_a387731_R2_H1_R1
open OMA.S_oeis_a387731 Finset

/-- A composite at a late odd position has value at least one third of
its position. This makes no assertion that a given composite occurs. -/
def H1 : Prop :=
  ∀ n : ℕ, 291 < 2*n+5 → ¬ Nat.Prime (a (2*n+5)) → 2*n+5 ≤ 3*a (2*n+5)

/-- There are few prime labels in the history, counted without multiplicity. -/
def H2 : Prop :=
  ∀ j : ℕ, 291 ≤ j+3 → ((hist j).toFinset.filter Nat.Prime).card ^ 2 ≤ 2*(j+3)

section

/-- A central binomial coefficient has no prime divisor greater than
2n and contributes at most 2n for each prime, including its powers. -/
theorem prime_product {n m : ℕ} (hn : 4 ≤ n) (hm : 2*n < m) :
    4^n < m ^ (((range m).filter Nat.Prime).card + 1) := by
  let S := (range (2*n+1)).filter Nat.Prime
  let f := fun p : ℕ => p ^ n.centralBinom.factorization p
  have h : ∏ p ∈ S, f p = n.centralBinom := by
    rw [← Nat.prod_pow_factorization_centralBinom n]
    apply prod_filter_of_ne
    intro p _ h
    by_contra hnp
    exact h (by simp [f,Nat.factorization_eq_zero_of_not_prime _ hnp])
  have hc : n.centralBinom ≤ m ^ S.card := by
    calc
      _ = ∏ p ∈ S, f p := h.symm
      _ ≤ ∏ _p ∈ S, m := by
        refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
        intro p _
        exact (Nat.pow_factorization_choose_le (p := p) (k := n)
          (show 0 < 2*n by omega)).trans hm.le
      _ = m ^ S.card := by simp
  have hs : S.card ≤ ((range m).filter Nat.Prime).card :=
    card_le_card (filter_subset_filter _ (range_mono hm))
  apply (Nat.four_pow_lt_mul_centralBinom n hn).trans_le
  rw [pow_succ, Nat.mul_comm n]
  exact Nat.mul_le_mul (hc.trans (Nat.pow_le_pow_right (by omega) hs)) (by omega)

theorem log_margin (k : ℕ) (hk : 10 ≤ k) : 8*(k+1)^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ (2:ℕ) k]
    nlinarith

/- Elementary explicit lower bound. The finite ranges count primes
once at their left endpoints. -/
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem prime_supply (m : ℕ) (hm : 98 ≤ m) :
    6*m < ((range m).filter Nat.Prime).card ^ 2 := by
  have small (b : ℕ) (hb : b ≤ m)
      (hu : 6*m < ((range b).filter Nat.Prime).card ^ 2) :
      6*m < ((range m).filter Nat.Prime).card ^ 2 :=
    hu.trans_le (Nat.pow_le_pow_left
      (card_le_card (filter_subset_filter _ (range_mono hb))) 2)
  by_cases h98 : m ≤ 104
  · apply small 98 (by omega)
    rw [show ((range 98).filter Nat.Prime).card = 25 by decide +kernel]
    omega
  by_cases h105 : m ≤ 121
  · apply small 105 (by omega)
    rw [show ((range 105).filter Nat.Prime).card = 27 by decide +kernel]
    omega
  by_cases h122 : m ≤ 149
  · apply small 122 (by omega)
    rw [show ((range 122).filter Nat.Prime).card = 30 by decide +kernel]
    omega
  by_cases h150 : m ≤ 204
  · apply small 150 (by omega)
    rw [show ((range 150).filter Nat.Prime).card = 35 by decide +kernel]
    omega
  by_cases h205 : m ≤ 352
  · apply small 205 (by omega)
    rw [show ((range 205).filter Nat.Prime).card = 46 by decide +kernel]
    omega
  by_cases h353 : m ≤ 816
  · apply small 353 (by omega)
    rw [show ((range 353).filter Nat.Prime).card = 70 by decide +kernel]
    omega
  by_cases h817 : m ≤ 1023
  · apply small 817 (by omega)
    rw [show ((range 817).filter Nat.Prime).card = 141 by decide +kernel]
    omega
  let k := Nat.log 2 m
  let t := ((range m).filter Nat.Prime).card
  let n := (m-1)/2
  have hk : 10 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega : 2^10 ≤ m)
  have hkm : 8*(k+1)^2 ≤ m :=
    (log_margin k hk).trans (Nat.pow_log_le_self 2 (by omega))
  have hp : 2*n < (k+1)*(t+1) := by
    have hn : 4 ≤ n := by unfold n; omega
    have hnm : 2*n < m := by unfold n; omega
    have hh : (2:ℕ)^(2*n) < 2^((k+1)*(t+1)) := by
      rw [pow_mul, pow_mul]
      exact (prime_product hn hnm).trans_le
        (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le _)
    exact lt_of_not_ge fun hh' => hh.not_ge (Nat.pow_le_pow_right (by decide) hh')
  have hl : m ≤ (k+1)*(t+2) := by
    have hs : m ≤ 2*n+2 := by unfold n; omega
    nlinarith
  have ht : 14 ≤ t := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left (k+1) h]
  have hs := Nat.pow_le_pow_left hl 2
  rw [mul_pow] at hs
  have ha : 6*(t+2)^2 < 8*t^2 := by nlinarith
  have hb : 6*m*m < t^2*m := by
    calc
      _ ≤ 6*((k+1)^2*(t+2)^2) := by nlinarith
      _ < (k+1)^2*(8*t^2) := by nlinarith [Nat.mul_lt_mul_of_pos_left ha (show 0 < (k+1)^2 by positivity)]
      _ ≤ t^2*m := by nlinarith [Nat.mul_le_mul_left (t^2) hkm]
  exact (Nat.mul_lt_mul_right (by omega : 0 < m)).mp hb

/-- A row checks just the candidates that come before x in the
descending-then-ascending order. -/
theorem certified_choice {p q x : ℕ} {t : List ℕ}
    (hx : ok (p :: q :: t) p q x)
    (hex : ∀ k, (if x < p then x+1 else 0) ≤ k →
      k < (if x < p then p else x) → ¬ ok (p :: q :: t) p q k) :
    next (p :: q :: t) = x := by
  classical
  let S := (range p).filter (ok (p :: q :: t) p q)
  let T := {k | p < k ∧ ok (p :: q :: t) p q k}
  change (if h : S.Nonempty then S.max' h else sInf T) = x
  by_cases h : x < p
  · have hx' : x ∈ S := mem_filter.mpr ⟨mem_range.mpr h,hx⟩
    have hs : S.Nonempty := ⟨x,hx'⟩
    rw [dif_pos hs]
    refine le_antisymm (le_of_not_gt ?_) (le_max' S _ hx')
    intro hlt
    obtain ⟨hk,ho⟩ := mem_filter.mp (max'_mem S hs)
    exact hex _ (by simpa [h] using hlt) (by simpa [h] using mem_range.mp hk) ho
  have hs : ¬S.Nonempty := by
    rintro ⟨k,hk⟩
    obtain ⟨hk,ho⟩ := mem_filter.mp hk
    have hkp := mem_range.mp hk
    exact hex _ (by simp [h]) (by simp [h]; omega) ho
  have hne : x ≠ p := fun he => hx.2.1 (by simp [he])
  have hx' : x ∈ T := ⟨by omega,hx⟩
  have hm : sInf T ∈ T := Nat.sInf_mem ⟨x,hx'⟩
  rw [dif_neg hs]
  refine le_antisymm (Nat.sInf_le hx') (le_of_not_gt ?_)
  intro hlt
  exact hex _ (by simp [h]) (by simpa [h] using hlt) hm.2

/- Each 16-bit word stores one proposed value and one smaller gap
witness. The starting mask has bits 0, 1, 2, 3 set. Every proposal is
tested for admissibility and every earlier candidate is excluded. -/
set_option maxHeartbeats 4600000 in
set_option maxRecDepth 8192 in
theorem short (n x : ℕ) (hs : 2*n+5 ≤ 291) (hx : a (2*n+5) = x)
    (hm : ∀ k, 0 < k → k < x → k ∈ hist (2*n+1)) : x.Prime := by
  let valid (M p q k : ℕ) := decide (0 < k ∧ M.testBit k = false ∧
    k.gcd p = 1 ∧ 1 < k.gcd q)
  let row (M p q y : ℕ) :=
    let lo := if y < p then y+1 else 0
    let hi := if y < p then p else y
    valid M p q y && ((List.range (hi-lo)).all fun j => !(valid M p q (lo+j)))
  let run : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
      (fun _ _ _ _ _ => true)
      (fun _ prev i M p q b =>
        let y := b % 1024
        let z := (b >>> 10) % 64
        row M p q y &&
          decide (i%2 = 0 ∨ y.Prime ∨ (0 < z ∧ z < y ∧ M.testBit z = false)) &&
          prev (i+1) (M ||| 2^y) y p (b >>> 16))
  let fits (M : ℕ) (l : List ℕ) := ∀ k : ℕ, M.testBit k = true ↔ k = 0 ∨ k ∈ l
  have certified (M p q y : ℕ) (t : List ℕ) (hf : fits M (p :: q :: t))
      (hr : row M p q y = true) : next (p :: q :: t) = y := by
    have hv (k : ℕ) : valid M p q k = true ↔ ok (p :: q :: t) p q k := by
      simp only [valid,decide_eq_true_eq,ok]
      rw [← Bool.not_eq_true, hf]
      grind
    let lo := if y < p then y+1 else 0
    let hi := if y < p then p else y
    obtain ⟨hv',hbad⟩ := (Bool.and_eq_true _ _).mp hr
    apply certified_choice ((hv y).mp hv')
    intro k hk hk' hoke
    change lo ≤ k at hk
    change k < hi at hk'
    have hno := List.all_eq_true.mp hbad (k-lo) (List.mem_range.mpr (by omega))
    have hyk := (hv k).mpr hoke
    change (!valid M p q (lo+(k-lo))) = true at hno
    rw [Nat.add_sub_of_le hk,hyk] at hno
    contradiction
  have sound (r j M p q b : ℕ) (t : List ℕ) (hh : hist j = p :: q :: t)
      (hf : fits M (p :: q :: t)) (hr : run r (j+4) M p q b = true)
      (hle : j ≤ 2*n+1) (hlt : 2*n+1 < j+r) : x.Prime := by
    induction r generalizing j M p q b t with
    | zero => omega
    | succ r ih =>
      let y := b % 1024
      let z := (b >>> 10) % 64
      change (row M p q y &&
        decide ((j+4)%2 = 0 ∨ y.Prime ∨ (0 < z ∧ z < y ∧ M.testBit z = false)) &&
        run r (j+4+1) (M ||| 2^y) y p (b >>> 16)) = true at hr
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hr
      obtain ⟨⟨hrow,hchk⟩,htail⟩ := hr
      have he : next (p :: q :: t) = y := certified M p q y t hf hrow
      have hsuc : hist (j+1) = y :: p :: q :: t := by rw [hist, hh, he]
      by_cases hj : j = 2*n+1
      · have hyv : a (2*n+5) = y := by
          rw [a,if_neg (show ¬ 2*n+5 ≤ 3 by omega),
            show 2*n+5-3 = j+1 by omega,hsuc]
          rfl
        have hyx : y = x := hyv.symm.trans hx
        rcases hchk with hb|hp|⟨hz,hzy,hz'⟩
        · omega
        · rwa [← hyx]
        · have hmem := hm z hz (by omega)
          rw [← hj,hh] at hmem
          have := (hf z).mpr (Or.inr hmem)
          simp [hz'] at this
      have fits' : fits (M ||| 2^y) (y :: p :: q :: t) := by
        intro k
        simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
          decide_eq_true_eq,List.mem_cons]
        have hprev := hf k
        grind
      rw [show j+4+1 = j+1+4 by omega] at htail
      exact ih (j+1) _ y p _ (q :: t) hsuc fits' htail (by omega) (by omega)
  obtain ⟨b,hb⟩ : ∃ b : ℕ, run 288 4 15 3 2 b = true := by
    refine ⟨0x961f962496259630963196369637963c963d96429643964e964f96549655965a965b96609661966c966d9672967396789679967e967f944694479562956394a494a594c294c394e094e194fe94ff951c951d954295439520952194ba94bb94d094d194fc94fd9596959795c295c395d895d9942a942b952c952d953a953b95589559956a956b95709571957c957d9582958395889589958e958f959c959d943a943b952695279530953195449545954e954f9442944394c894c994ce94cf94d494d594da94db94e694e794ec94ed94f294f394f894f995049505950a950b95109511951695179522952395289529952e952f953495359540954195469547954c954d95529553955e955f9564956595729573943494359508950995129513953e953f9554955590247c1f7c9a7c9b7cd87cd97cca7ccb781e741d74907491747c747d74867487749e749f74aa74ab74b074b174b674b774bc74bd74a074a174ae74af74b874b974cc74cd74d674d774ea74eb74f474f575027503751e751f74287429747a747b74807481748c748d749274937498749974dc74dd74a874a9701c340d345a345b3484348534123413345e345f344a344b34623463346834693476347734103411345434553472347334163417344434453450345134563457345c345d346e346f34743475348e348f34783479300c2c0b2c362c372c402c412c2c2c2d2c1a2c1b2c202c212c262c272c322c332c382c392c3e2c3f2c4c2c4d2c302c31280a1c071c141c151c221c231c181c1918061405140e140f140814091004, ?_⟩
    decide +kernel
  have hstart : fits 15 [3,2,1] := by
    intro k
    change ((2:ℕ)^0 ||| 2^1 ||| 2^2 ||| 2^3).testBit k = true ↔ k = 0 ∨ k ∈ [3,2,1]
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false]
    omega
  exact sound 288 0 15 3 2 b [1] rfl hstart hb (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a387731_R2.H1 := by
  intro delay count n p hval hfill
  by_cases hi : 2*n+5 ≤ 291
  · exact short n p hi hval hfill
  by_contra hp
  have hd := delay n (by omega) (by rwa [hval])
  rw [hval] at hd
  have hsub : (range p).filter Nat.Prime ⊆
      (hist (2*n+1)).toFinset.filter Nat.Prime := by
    intro k hk
    obtain ⟨hlt, hpr⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (hfill k hpr.pos (mem_range.mp hlt)),hpr⟩
  have hlt := (prime_supply p (by omega)).trans_le
    (Nat.pow_le_pow_left (card_le_card hsub) 2)
  have hu := count (2*n+1) (by omega)
  omega

end
end OMA.R_oeis_a387731_R2_H1_R1
