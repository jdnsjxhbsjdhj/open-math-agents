import OMAReductions.R_oeis_a354803_R2

-- Reduction oeis-a354803.R2.H1.R1 of step oeis-a354803.R2.H1
-- Credit: @MonMothma1ABY

/-!
# From individual prime jumps to simultaneous clean windows

Scott R. Shannon's A354803, formalized by Sudharsan Rajendiran.
https://oeis.org/A354803

The first-multiple viewpoint comes from @brennanmceachran's notes on
A354803. The parent reduction also credits @mariebks, @Cameron-Lyons and
@KoaOkano. A prime is clean at a step if it has no proper multiple yet.

Assign a prime p at most p units of weight, backed by a step from at least
p to at least p plus the weight while p is clean. The witnessing times may
be unrelated. The first proper multiple supplies the full weight whenever
its predecessor is at least p, but later arguments only need the inequalities.

A lower bound on the total weight yields many large weights. A greedy
disjoint cover finds one proportional interval with enough such primes.
The earliest witness in that interval then works for all of them at once.
-/

namespace OMA.R_oeis_a354803_R2_H1_R1

open OMA.S_oeis_a354803 Finset

/-- A lower bound on the average available jump, along arbitrarily
large cutoffs. Every prime can use a different time. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ B : ℕ, ∃ N : ℕ, B < N ∧ ∃ w : ℕ → ℕ,
    N * N.primesLE.card ≤ C * ∑ p ∈ N.primesLE, w p ∧
    ∀ p ∈ N.primesLE, w p ≤ p ∧ (0 < w p → ∃ t : ℕ,
      p ≤ a (t+1) ∧ p + w p ≤ a (t+2) ∧
      ∀ j ≤ t, p ∣ a (j+1) → a (j+1) = p)

/-- The prime counting function is eventually doubling-bounded. -/
def H2 : Prop :=
  ∃ A : ℕ, 0 < A ∧ ∃ L : ℕ, ∀ n ≥ L, (2*n).primesLE.card ≤ A * n.primesLE.card

/-- Truncate the weights below N/(2C). The retained set still contains
at least a 1/(2C) fraction of the elements. -/
theorem many_heavy {N C : ℕ} (hN : 0 < N) (S : Finset ℕ) (w : ℕ → ℕ)
    (hs : N * S.card ≤ C * ∑ p ∈ S, w p) (hw : ∀ p ∈ S, w p ≤ N) :
    S.card ≤ (2*C) * (S.filter (fun p => N ≤ 2*C*w p)).card := by
  let G := S.filter (fun p => N ≤ 2*C*w p)
  have h : (2*C) * ∑ p ∈ S, w p ≤ S.card * N + (2*C) * G.card * N := by
    calc
      _ = ∑ p ∈ S, (2*C) * w p := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ S, (N + if N ≤ 2*C*w p then (2*C)*N else 0) := by
        apply Finset.sum_le_sum
        intro p hp
        split
        · exact (Nat.mul_le_mul_left _ (hw p hp)).trans (Nat.le_add_left _ _)
        · omega
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
        simp only [smul_eq_mul, G]
        ring
  apply Nat.le_of_mul_le_mul_right _ hN
  change S.card * N ≤ (2*C)*G.card*N
  rw [mul_assoc] at h
  rw [mul_comm N] at hs
  omega

/-- Repeatedly take the interval starting at the least remaining point.
A family of underfull intervals cannot cover more than its ambient budget. -/
theorem disjoint_budget {d : ℕ} (hd : 0 < d) (S P : Finset ℕ)
    (hs : ∀ q ∈ S, d ≤ q)
    (hc : ∀ q ∈ S, ((Ico q (q + q/d)).filter Nat.Prime) ⊆ P)
    (hb : ∀ q ∈ S, d * (S ∩ Ico q (q + q/d)).card <
      ((Ico q (q + q/d)).filter Nat.Prime).card) :
    d * S.card ≤ P.card := by
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    let q := S.min' hS
    have hq : q ∈ S := S.min'_mem hS
    let I := Ico q (q + q/d)
    have hqi : q ∈ I := mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right (Nat.div_pos (hs q hq) hd)⟩
    have sub : S \ I ⊂ S := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      exact (mem_sdiff.mp (h hq)).2 hqi
    have hleft : d * (S ∩ I).card ≤ (P ∩ I).card := by
      refine (hb q hq).le.trans (card_le_card ?_)
      exact fun p hp => mem_inter.mpr ⟨hc q hq hp,(mem_filter.mp hp).1⟩
    have hright : d * (S \ I).card ≤ (P \ I).card := by
      apply ih _ sub _ (fun p hp => hs p (mem_sdiff.mp hp).1)
      · intro p hp r hr
        obtain ⟨hps, hpi⟩ := mem_sdiff.mp hp
        have hqp : q ≤ p := S.min'_le p hps
        have hpr := (mem_Ico.mp (mem_filter.mp hr).1).1
        refine mem_sdiff.mpr ⟨hc p hps hr, fun hri => hpi ?_⟩
        exact mem_Ico.mpr ⟨hqp, lt_of_le_of_lt hpr (mem_Ico.mp hri).2⟩
      · intro p hp
        refine lt_of_le_of_lt (Nat.mul_le_mul_left d (card_le_card ?_)) (hb p (mem_sdiff.mp hp).1)
        exact fun r hr => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hr).1).1,(mem_inter.mp hr).2⟩
    rw [← card_inter_add_card_sdiff S I, Nat.mul_add, ← card_inter_add_card_sdiff P I]
    exact Nat.add_le_add hleft hright

/-- The earliest witness among the selected primes leaves all of them clean. -/
theorem synchronize {Q : Finset ℕ} (hQ : Q.Nonempty) {p b : ℕ}
    (hw : ∀ q ∈ Q, ∃ t : ℕ, p ≤ a (t+1) ∧ b ≤ a (t+2) ∧
      ∀ j ≤ t, q ∣ a (j+1) → a (j+1) = q) :
    ∃ t : ℕ, p ≤ a (t+1) ∧ b ≤ a (t+2) ∧
      ∀ q ∈ Q, ∀ j ≤ t, q ∣ a (j+1) → a (j+1) = q := by
  choose! f hf using hw
  obtain ⟨r,hr,hmin⟩ := Q.exists_min_image f hQ
  exact ⟨f r, (hf r hr).1, (hf r hr).2.1,
    fun q hq j hj => (hf q hq).2.2 j (hj.trans (hmin q hq))⟩

theorem main : H1 → H2 → OMA.R_oeis_a354803_R2.H1 := by
  rintro ⟨C,hC,weight⟩ ⟨A,hA,L,doubling⟩
  let d := A * (2*C) + 1
  have hd : 0 < d := by unfold d; omega
  have hcd : 2*C ≤ d := by
    have := Nat.le_mul_of_pos_left (2*C) hA
    unfold d
    omega
  refine ⟨d, hd, ?_⟩
  intro B
  obtain ⟨N,hN,w,hmass,hw⟩ := weight (L + 2 + 2*C*(B+d))
  have hpos : 0 < N := by omega
  let S := N.primesLE.filter (fun p => N ≤ 2*C*w p)
  have hdense : N.primesLE.card ≤ 2*C*S.card :=
    many_heavy hpos _ w hmass (fun p hp => (hw p hp).1.trans (Nat.mem_primesLE.mp hp).1)
  have hSc : 0 < S.card := by
    have hn2 : 2 ∈ N.primesLE := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
    exact Nat.pos_of_mul_pos_left ((card_pos.mpr ⟨2,hn2⟩).trans_le hdense)
  have hbudget : (2*N).primesLE.card < d * S.card := by
    have ha := (doubling N (by omega)).trans (Nat.mul_le_mul_left A hdense)
    unfold d
    rw [Nat.add_mul, one_mul, mul_assoc]
    omega
  have aux (q : ℕ) (hq : q ∈ S) :
      q ∈ N.primesLE ∧ B+d < w q ∧ w q ≤ q ∧ q/d ≤ w q := by
    obtain ⟨hp,hbig⟩ := mem_filter.mp hq
    have hwq := (hw q hp).1
    have hl : B+d < w q := by
      by_contra! he
      have := hbig.trans (Nat.mul_le_mul_left (2*C) he)
      omega
    have hu := (Nat.mem_primesLE.mp hp).1.trans (hbig.trans (Nat.mul_le_mul_right (w q) hcd))
    exact ⟨hp,hl,hwq,Nat.div_le_of_le_mul hu⟩
  have lower (q : ℕ) (hq : q ∈ S) : d ≤ q := by
    obtain ⟨_,h1,h2,_⟩ := aux q hq
    omega
  have cover (q : ℕ) (hq : q ∈ S) :
      ((Ico q (q+q/d)).filter Nat.Prime) ⊆ (2*N).primesLE := by
    intro r hr
    obtain ⟨hi,hp⟩ := mem_filter.mp hr
    have hqN := (Nat.mem_primesLE.mp (aux q hq).1).1
    have := (mem_Ico.mp hi).2
    have := Nat.div_le_self q d
    exact Nat.mem_primesLE.mpr ⟨by omega,hp⟩
  have good : ∃ p ∈ S, ((Ico p (p+p/d)).filter Nat.Prime).card ≤
      d * (S ∩ Ico p (p+p/d)).card := by
    by_contra! h
    exact hbudget.not_ge (disjoint_budget hd S _ lower cover h)
  obtain ⟨p,hp,hi⟩ := good
  let Q := S ∩ Ico p (p+p/d)
  have hpQ : p ∈ Q := mem_inter.mpr ⟨hp,
    mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right (Nat.div_pos (lower p hp) hd)⟩⟩
  have allq (q : ℕ) (hq : q ∈ Q) : ∃ t : ℕ, p ≤ a (t+1) ∧ p+p/d ≤ a (t+2) ∧
      ∀ j ≤ t, q ∣ a (j+1) → a (j+1) = q := by
    obtain ⟨hqs,hqi⟩ := mem_inter.mp hq
    have hpq := (mem_Ico.mp hqi).1
    obtain ⟨hqn,hlo,_,hu⟩ := aux q hqs
    obtain ⟨t,hx,hy,hcl⟩ := (hw q hqn).2 (by omega)
    exact ⟨t,hpq.trans hx,(Nat.add_le_add hpq ((Nat.div_le_div_right hpq).trans hu)).trans hy,hcl⟩
  obtain ⟨T,hx,hy,hclean⟩ := synchronize ⟨p,hpQ⟩ allq
  obtain ⟨hpn,hlo,hwp,_⟩ := aux p hp
  refine ⟨T,p,by omega,(Nat.mem_primesLE.mp hpn).2,hclean p hpQ,hx,hy,Q,hi,?_⟩
  intro q hq
  obtain ⟨hqs,hqi⟩ := mem_inter.mp hq
  exact ⟨(Nat.mem_primesLE.mp (aux q hqs).1).2,(mem_Ico.mp hqi).1,(mem_Ico.mp hqi).2,hclean q hq⟩

end OMA.R_oeis_a354803_R2_H1_R1
