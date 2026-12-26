import OMAReductions.R_Erdos238_erdos_238_R1_H2_R1

open Filter Finset
open scoped Classical

namespace OMA.R_Erdos238_erdos_238_R1_H2_R1_H2_R1

/-- Small block marginal bound, accessible via an upper bound sieve
for each of the finitely many prime pair differences and a union bound. -/
def H1 : Prop := ∀ a c : ℕ, 0 < a → 0 < c → ∃ b : ℕ, 0 < b ∧
  ∀ k : ℕ, ∀ᶠ N : ℕ in atTop,
    let W := (Nat.log 2 (N + 1) + 1)^2
    let U := Ico (N / 2) (N - min (N / 4) (a * W))
    let L := W / b + 1
    let hit (i u : ℕ) := ∃ p : ℕ, p ∈ Ico (u + i * L) (u + (i + 1) * L) ∧
      p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q - p ≤ c
    letI : DecidablePred (hit k) := fun _ => Classical.propDecidable _
    4 * (U.filter (hit k)).card ≤ U.card

/-- One-sided decorrelation with fixed additive slack. Conditioning on
earlier misses raises the probability of a hit by at most one quarter.
The cross-multiplied form also covers an empty conditioning set. -/
def H2 : Prop := ∀ a c b : ℕ, 0 < a → 0 < c → 0 < b →
  ∀ k : ℕ, ∀ᶠ N : ℕ in atTop,
    let W := (Nat.log 2 (N + 1) + 1)^2
    let U := Ico (N / 2) (N - min (N / 4) (a * W))
    let L := W / b + 1
    let hit (i u : ℕ) := ∃ p : ℕ, p ∈ Ico (u + i * L) (u + (i + 1) * L) ∧
      p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q - p ≤ c
    letI : DecidablePred (hit k) := fun _ => Classical.propDecidable _
    let S := @Finset.filter ℕ (fun u => ∀ i < k, ¬ hit i u) (fun _ => Classical.propDecidable _) U
    4 * (S.filter (hit k)).card * U.card ≤
      S.card * (4 * (U.filter (hit k)).card + U.card)

lemma explicit_mem {U : Finset ℕ} {P : ℕ → Prop} {u : ℕ} :
    u ∈ @Finset.filter ℕ P (fun _ => Classical.propDecidable _) U ↔ u ∈ U ∧ P u := by
  letI : DecidablePred P := fun _ => Classical.propDecidable _
  exact mem_filter

theorem main : H1 → H2 → OMA.R_Erdos238_erdos_238_R1_H2_R1.H2 := by
  let scale (N : ℕ) := (Nat.log 2 (N + 1) + 1)^2
  let starts (a N : ℕ) := Ico (N / 2) (N - min (N / 4) (a * scale N))
  let hit (c L k u : ℕ) : Prop :=
    ∃ p : ℕ, p ∈ Ico (u + k * L) (u + (k + 1) * L) ∧ p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q - p ≤ c
  let survivors (U : Finset ℕ) (c L k : ℕ) :=
    @Finset.filter ℕ (fun u => ∀ i < k, ¬ hit c L i u) (fun _ => Classical.propDecidable _) U
  intro hm hd a c ha hc
  obtain ⟨b, hb, hm⟩ := hm a c ha hc
  have iter (k : ℕ) : ∀ᶠ N : ℕ in atTop,
      (starts a N).card ≤ 2^k * (survivors (starts a N) c (scale N / b + 1) k).card := by
    induction k with
    | zero => simp [survivors]
    | succ k ih =>
      filter_upwards [ih, hm k, hd a c b ha hc hb k] with N hi h₁ h₂
      let W := (Nat.log 2 (N + 1) + 1)^2
      let U := Ico (N / 2) (N - min (N / 4) (a * W))
      let L := W / b + 1
      let hit (i u : ℕ) := ∃ p : ℕ, p ∈ Ico (u + i * L) (u + (i + 1) * L) ∧
        p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q - p ≤ c
      letI : DecidablePred (hit k) := fun _ => Classical.propDecidable _
      let S := @Finset.filter ℕ (fun u => ∀ i < k, ¬ hit i u) (fun _ => Classical.propDecidable _) U

      dsimp only at h₁ h₂
      change U.card ≤ 2^k * S.card at hi
      change 4 * (U.filter (hit k)).card ≤ U.card at h₁
      change 4 * (S.filter (hit k)).card * U.card ≤
        S.card * (4 * (U.filter (hit k)).card + U.card) at h₂
      change U.card ≤ 2^(k+1) * (survivors U c L (k+1)).card
      by_cases hu : U.card = 0
      · rw [hu]; exact Nat.zero_le _
      have loss : 2 * (S.filter (hit k)).card ≤ S.card := by
        apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hu)
        nlinarith [Nat.mul_le_mul_left S.card h₁]
      have sub : S.filter (fun u => ¬ hit k u) ⊆ survivors U c L (k+1) := by
        intro u hu'
        obtain ⟨hs, hp⟩ := mem_filter.mp hu'
        obtain ⟨hh, hprev⟩ := explicit_mem.mp hs
        refine explicit_mem.mpr ⟨hh, fun i h => ?_⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hlt
        · exact hp
        · exact hprev i hlt
      rw [pow_succ, mul_assoc]
      refine hi.trans (Nat.mul_le_mul_left _ ?_)
      have hsum := card_filter_add_card_filter_not (s := S) (hit k)
      have hsub := card_le_card sub
      omega
  let K := a * b
  refine ⟨2^K, by positivity, ?_⟩
  filter_upwards [iter K] with N hi
  let L := scale N / b + 1
  have hlen : a * scale N < K * L := by
    dsimp [K, L]
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left ((Nat.div_lt_iff_lt_mul hb).mp
      (Nat.lt_succ_self (scale N / b)) |>.trans_eq (Nat.mul_comm _ _)) ha
  refine hi.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro u hu
  obtain ⟨hU, hs⟩ := explicit_mem.mp hu
  refine mem_filter.mpr ⟨hU, ?_⟩
  intro p hp q hq pp pq hpq
  by_contra! hclose
  obtain ⟨hup, hpu⟩ := mem_Icc.mp hp
  change p ≤ u + min (N / 4) (a * scale N) at hpu
  have hlt : p - u < K * L := by
    have := min_le_right (N / 4) (a * scale N)
    omega
  have hl : 0 < L := Nat.succ_pos _
  let i := (p - u) / L
  have hik : i < K := (Nat.div_lt_iff_lt_mul hl).mpr hlt
  apply hs i hik
  refine ⟨p, mem_Ico.mpr ?_, pp, q, pq, hpq, hclose⟩
  change u + i * L ≤ p ∧ p < u + (i + 1) * L
  have hlo : i * L ≤ p - u := Nat.div_mul_le_self _ _
  have hhi : p - u < (i + 1) * L := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self i)
  omega

end OMA.R_Erdos238_erdos_238_R1_H2_R1_H2_R1
