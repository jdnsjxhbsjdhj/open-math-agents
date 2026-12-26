import OMAReductions.R_Erdos396_erdos_396_R10_H2_R1_H2_R1

/-! Counting exceptional residues by extending a block one digit at a time. -/
open Finset
namespace Digit396

def Often (C : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ L : ℕ, ∀ N : ℕ, L ≤ N → ∃ E : Finset ℕ, C * E.card ≤ N ∧
    ∀ n ∈ range N, n ∉ E → P n

lemma combine {C : ℕ} {P Q R : ℕ → Prop} (h : Often (2*C) P)
    (g : Often (2*C) Q) (f : ∀ n, P n → Q n → R n) : Often C R := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := g
  refine ⟨max a b, fun N hn => ?_⟩
  obtain ⟨S, hs, ps⟩ := ha N (le_trans (le_max_left _ _) hn)
  obtain ⟨T, ht, pt⟩ := hb N (le_trans (le_max_right _ _) hn)
  refine ⟨S ∪ T, ?_, fun n hn' he => ?_⟩
  · apply le_trans (Nat.mul_le_mul_left C (card_union_le S T))
    rw [Nat.mul_add]
    rw [Nat.mul_assoc] at hs ht
    omega
  · rw [mem_union, not_or] at he
    exact f n (ps n hn' he.1) (pt n hn' he.2)

def extendSet (s : Finset ℕ) (m d : ℕ) :=
  (s ×ˢ range d).image (fun x => x.1 + m * x.2)

lemma extCard (s : Finset ℕ) (m d : ℕ) : (extendSet s m d).card ≤ s.card * d := by
  unfold extendSet
  exact card_image_le.trans (by rw [card_product, card_range])

lemma extMem {s : Finset ℕ} {m d n : ℕ} (h : n % m ∈ s) (hd : n / m < d) :
    n ∈ extendSet s m d :=
  mem_image.mpr ⟨(n % m, n / m), mem_product.mpr ⟨h, mem_range.mpr hd⟩,
    Nat.mod_add_div n m⟩

lemma liftResidue {C m : ℕ} (s : Finset ℕ) (h : 2*C*s.card ≤ m)
    {P : ℕ → Prop} (f : ∀ n, n % m ∉ s → P n) : Often C P := by
  refine ⟨m, fun N hn => ⟨extendSet s m (N / m + 1), ?_, ?_⟩⟩
  · apply le_trans (Nat.mul_le_mul_left C (extCard _ _ _))
    have hh := Nat.mul_le_mul_right (N / m + 1) h
    rw [Nat.mul_add, Nat.mul_one] at hh
    have := Nat.mul_div_le N m
    rw [← Nat.mul_assoc]
    rw [Nat.mul_assoc 2, Nat.mul_add, Nat.mul_one] at hh
    nlinarith
  · intro n hn' he
    exact f n fun hr => he (extMem hr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp hn').le)))

def Hit (p n i : ℕ) := p ^ i ≤ 2 * (n % p ^ i)

lemma block (q a r : ℕ) :
    ∃ s : Finset ℕ, s.card ≤ (q+2)^a * (q+1)^r ∧
      ∀ n : ℕ, n % (q+2)^(a+r) ∉ s →
        ∃ i, a < i ∧ i ≤ a+r ∧ Hit (q+2) n i := by
  induction r with
  | zero =>
    exact ⟨range ((q+2)^a), by simp, fun n h =>
      False.elim (h (mem_range.mpr (Nat.mod_lt _ (by simp))))⟩
  | succ r ih =>
    obtain ⟨s, hs, good⟩ := ih
    let m := (q+2)^(a+r)
    refine ⟨extendSet s m (q+1), (extCard _ _ _).trans ?_, ?_⟩
    · rw [pow_succ (q+1), ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hs
    intro n hn
    by_cases h : n % m ∈ s
    · refine ⟨a+r+1, by omega, le_rfl, ?_⟩
      rw [← Nat.add_assoc, pow_succ] at hn
      have hd : q+1 ≤ n % (m*(q+2)) / m := by
        apply le_of_not_gt
        intro ht
        apply hn
        apply extMem _ ht
        rwa [Nat.mod_mod_of_dvd _ (dvd_mul_right m _)]
      unfold Hit
      rw [pow_succ]
      have := (Nat.mul_le_mul_left m hd).trans (Nat.mul_div_le _ _)
      change m*(q+2) ≤ 2*(n % (m*(q+2)))
      nlinarith
    · obtain ⟨i, hi, hi', hh⟩ := good n h
      exact ⟨i, hi, by omega, hh⟩

lemma ratio (q r : ℕ) : (q+1+r)*(q+1)^r ≤ (q+1)*(q+2)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ, ← Nat.mul_assoc (q+1) ((q+2)^r)]
    apply le_trans _ (Nat.mul_le_mul_right (q+2) ih)
    calc
      _ = ((q+1+(r+1))*(q+1))*(q+1)^r := by ring
      _ ≤ ((q+1+r)*(q+2))*(q+1)^r := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring

lemma many (q u C : ℕ) : ∃ a : ℕ, Often C (fun n =>
    ∃ s : Finset ℕ, s.card = u ∧ ∀ i ∈ s, 1 ≤ i ∧ i ≤ a ∧ Hit (q+2) n i) := by
  induction u generalizing C with
  | zero =>
    exact ⟨0, 0, fun N _ => ⟨∅, by simp, fun n _ _ => ⟨∅, by simp⟩⟩⟩
  | succ u ih =>
    obtain ⟨a, ha⟩ := ih (2*C)
    let r := (q+1)*(2*(2*C))
    obtain ⟨s, hs, good⟩ := block q a r
    have hr : 2*(2*C)*(q+1)^r ≤ (q+2)^r := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos q)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.le_add_left r (q+1))).trans (ratio q r)
    have bound : 2*(2*C)*s.card ≤ (q+2)^(a+r) := by
      apply le_trans (Nat.mul_le_mul_left _ hs)
      rw [pow_add, Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ hr
    refine ⟨a+r, combine ha (liftResidue s bound good) ?_⟩
    rintro n ⟨t, ht, hits⟩ ⟨i, hi, hi', hit⟩
    refine ⟨insert i t, ?_, ?_⟩
    · rw [card_insert_of_notMem (fun h => (not_lt_of_ge (hits i h).2.1) hi), ht]
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact ⟨by omega, hi', hit⟩
      obtain ⟨hj₁, hj₂, hj₃⟩ := hits j hj
      exact ⟨hj₁, by omega, hj₃⟩

def Good (k t p n : ℕ) :=
  k < n % p ^ t ∧ (k + 1).factorial.factorization p + t ≤
    ((Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card

lemma singleBase (k C p t : ℕ) (hp : p.Prime) (ht : 2*(2*C)*(k+1) ≤ t) :
    Often C (Good k t p) := by
  have bound : 2*(2*C)*(range (k+1)).card ≤ p^t := by
    rw [card_range]
    exact ht.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le t))
  have low : Often (2*C) (fun n => k < n % p^t) :=
    liftResidue (range (k+1)) bound (fun n hn => by simp at hn; omega)
  obtain ⟨q, hq⟩ : ∃ q : ℕ, p = q+2 := ⟨p-2, by have := hp.two_le; omega⟩
  subst p
  obtain ⟨a, ha⟩ := many q ((k+1).factorial.factorization (q+2) + t) (2*C)
  refine combine low ha ?_
  rintro n hn ⟨s, hs, hits⟩
  refine ⟨hn, hs ▸ ?_⟩
  apply card_le_card
  intro i hi
  obtain ⟨h₁, _, h₂⟩ := hits i hi
  have hlog := Nat.le_log_of_pow_le hp.one_lt
    (le_trans h₂ (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁, Nat.lt_succ_of_le hlog⟩, h₂⟩

lemma allBases (k B C : ℕ) : ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    Often C (fun n => ∀ p : ℕ, p.Prime → p ≤ B → Good k t p n) := by
  induction B generalizing C with
  | zero =>
    refine ⟨0, fun t _ => ⟨0, fun N _ => ⟨∅, by simp, ?_⟩⟩⟩
    intro n _ _ p hp h
    have := hp.two_le
    omega
  | succ B ih =>
    obtain ⟨T, hT⟩ := ih (2*C)
    refine ⟨T + 2*(2*(2*C))*(k+1), fun t ht => ?_⟩
    have last : Often (2*C) (fun n => (B+1).Prime → Good k t (B+1) n) := by
      by_cases hp : (B+1).Prime
      · obtain ⟨L, hL⟩ := singleBase k (2*C) (B+1) t hp (by omega)
        refine ⟨L, fun N hn => ?_⟩
        obtain ⟨E, he, g⟩ := hL N hn
        exact ⟨E, he, fun n h h' _ => g n h h'⟩
      exact ⟨0, fun N _ => ⟨∅, by simp, fun n _ _ h => (hp h).elim⟩⟩
    refine combine (hT t (by omega)) last ?_
    intro n h g p hp hpb
    rcases Nat.eq_or_lt_of_le hpb with rfl | hlt
    · exact g hp
    exact h p hp (by omega)

end Digit396

open Digit396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R1_H2_R1.H2 := by
  intro k B D _
  obtain ⟨T, hT⟩ := allBases k B (2*D)
  have big : Often (2*D) (fun n => B^2 ≤ n) :=
    ⟨2*D*B^2, fun N hn => ⟨range (B^2), by simpa using hn,
      fun n _ he => le_of_not_gt (fun h => he (mem_range.mpr h))⟩⟩
  exact ⟨T, combine big (hT T le_rfl) (fun _ h g => ⟨h, g⟩)⟩
