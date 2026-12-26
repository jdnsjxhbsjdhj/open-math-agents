import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Uses: #345920
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/345920
-- The generic certificate checker and four-set normalization are from the merged H1 proof.
-- The two configurations and their certificates below are for H2.

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

open Finset

/-- A branch-and-bound certificate. A leaf holds a scale and integer multipliers for the join
inequalities `v i + v j - v (i ||| j) ≤ 1` and the push inequalities `v i ≤ v (i ||| g)`. -/
inductive Cert where
  | leaf (D : ℕ) (J P : List (ℕ × ℕ × ℕ))
  | split (i : ℕ) (a b : Cert)

def posP : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (m, i, _) :: r, x => (bif x == i then m else 0) + posP r x

def posJ : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (m, i, j) :: r, x => (bif x == i then m else 0) + (bif x == j then m else 0) + posJ r x

def pos (J P : List (ℕ × ℕ × ℕ)) (x : ℕ) : ℕ := posJ J x + posP P x

def neg : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (m, i, j) :: r, x => (bif x == i ||| j then m else 0) + neg r x

def rhs : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _, _) :: r => m + rhs r

def mem : List ℕ → ℕ → Bool
  | [], _ => false
  | a :: r, x => a == x || mem r x

lemma mem_iff (l : List ℕ) (x : ℕ) : mem l x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [mem]
  | cons a r ih => simp only [mem, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons, @eq_comm ℕ a x]

def wt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: r, x => (x % 2) * a + wt r (x / 2)

/-- Total loss and total gain of the residual coefficients over the indices below `n`. -/
def loss (Z O : List ℕ) (p q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => loss Z O p q n +
      (bif mem O n then q n else bif mem Z n then 0 else q n - p n)

def gain (O : List ℕ) (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => gain O p n + (bif mem O n then p n else 0)

def inJ (N : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (_, i, j) :: r => Nat.blt i N && Nat.blt j N && Nat.blt (i ||| j) N && inJ N r

def inG (G : List ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (_, _, g) :: r => mem G g && inG G r

def Cert.ok (N : ℕ) (G ws : List ℕ) (al be : ℕ) : Cert → List ℕ → List ℕ → Bool
  | .leaf D J P, Z, O =>
      inJ N J && inJ N P && inG G P &&
      Nat.blt (loss Z O (fun x => D * (al * wt ws x) + pos J P x)
          (fun x => D * be + (neg J x + neg P x)) N + rhs J)
        (D + gain O (fun x => D * (al * wt ws x) + pos J P x) N)
  | .split i a b, Z, O => a.ok N G ws al be (i :: Z) O && b.ok N G ws al be Z (i :: O)

lemma sum_ind (N i : ℕ) (hi : i < N) (m : ℕ) (v : ℕ → ℤ) :
    ∑ x ∈ range N, ((bif x == i then m else 0 : ℕ) : ℤ) * v x = m * v i := by
  rw [sum_eq_single i]
  · simp
  · intro b _ hb
    have h : (b == i) = false := beq_eq_false_iff_ne.mpr hb
    simp [h]
  · intro h
    exact absurd (mem_range.mpr hi) h

lemma sum_push (N : ℕ) (G : List ℕ) (v : ℕ → ℤ)
    (push : ∀ g ∈ G, ∀ i, v i ≤ v (i ||| g)) :
    ∀ P : List (ℕ × ℕ × ℕ), inJ N P = true → inG G P = true →
      ∑ x ∈ range N, ((posP P x : ℤ) - neg P x) * v x ≤ 0
  | [], _, _ => by simp [posP, neg]
  | (m, i, g) :: r, h, h' => by
      simp only [inJ, inG, Bool.and_eq_true, Nat.blt_eq, mem_iff] at h h'
      have ih := sum_push N G v push r h.2 h'.2
      have e : ∑ x ∈ range N, ((posP ((m, i, g) :: r) x : ℤ) - neg ((m, i, g) :: r) x) * v x =
          ∑ x ∈ range N, ((bif x == i then m else 0 : ℕ) : ℤ) * v x -
          ∑ x ∈ range N, ((bif x == i ||| g then m else 0 : ℕ) : ℤ) * v x +
          ∑ x ∈ range N, ((posP r x : ℤ) - neg r x) * v x := by
        rw [← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        simp only [pos, posP, posJ, neg, Nat.cast_add]
        ring
      rw [e, sum_ind N i h.1.1.1, sum_ind N _ h.1.2]
      have := mul_le_mul_of_nonneg_left (push g h'.1 i) (Int.natCast_nonneg m)
      linarith

lemma sum_rows (N : ℕ) (G : List ℕ) (v : ℕ → ℤ)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (push : ∀ g ∈ G, ∀ i, v i ≤ v (i ||| g)) (P : List (ℕ × ℕ × ℕ))
    (hP : inJ N P = true) (hG : inG G P = true) :
    ∀ J : List (ℕ × ℕ × ℕ), inJ N J = true →
      ∑ x ∈ range N, ((pos J P x : ℤ) - (neg J x + neg P x : ℕ)) * v x ≤ rhs J
  | [], _ => by simpa [pos, posJ, neg, rhs] using sum_push N G v push P hP hG
  | (m, i, j) :: r, h => by
      simp only [inJ, Bool.and_eq_true, Nat.blt_eq] at h
      have ih := sum_rows N G v join push P hP hG r h.2
      have e : ∑ x ∈ range N,
            ((pos ((m, i, j) :: r) P x : ℤ) - (neg ((m, i, j) :: r) x + neg P x : ℕ)) * v x =
          ∑ x ∈ range N, ((bif x == i then m else 0 : ℕ) : ℤ) * v x +
          ∑ x ∈ range N, ((bif x == j then m else 0 : ℕ) : ℤ) * v x -
          ∑ x ∈ range N, ((bif x == i ||| j then m else 0 : ℕ) : ℤ) * v x +
          ∑ x ∈ range N, ((pos r P x : ℤ) - (neg r x + neg P x : ℕ)) * v x := by
        rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        simp only [pos, posP, posJ, neg, Nat.cast_add]
        ring
      rw [e, sum_ind N i h.1.1.1, sum_ind N j h.1.1.2, sum_ind N _ h.1.2]
      have := mul_le_mul_of_nonneg_left (join i j) (Int.natCast_nonneg m)
      simp only [rhs]
      push_cast at ih ⊢
      linarith

lemma sum_low (Z O : List ℕ) (p q : ℕ → ℕ) (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (hZ : ∀ i ∈ Z, v i = 0) (hO : ∀ i ∈ O, v i = 1) :
    ∀ n : ℕ, (gain O p n : ℤ) - loss Z O p q n ≤ ∑ x ∈ range n, ((p x : ℤ) - q x) * v x
  | 0 => by simp [gain, loss]
  | n + 1 => by
      have ih := sum_low Z O p q v bit hZ hO n
      rw [sum_range_succ]
      simp only [gain, loss, Nat.cast_add]
      cases h1 : mem O n
      · cases h2 : mem Z n
        · simp only [cond_false]
          rcases bit n with h | h <;> rw [h] <;> push_cast <;> omega
        · rw [hZ n ((mem_iff Z n).mp h2)]
          simp
          linarith
      · rw [hO n ((mem_iff O n).mp h1)]
        simp only [cond_true]
        linarith

lemma Cert.sound (N : ℕ) (G ws : List ℕ) (al be : ℕ) (v : ℕ → ℤ)
    (bit : ∀ i, v i = 0 ∨ v i = 1) (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (push : ∀ g ∈ G, ∀ i, v i ≤ v (i ||| g)) :
    ∀ (c : Cert) (Z O : List ℕ), c.ok N G ws al be Z O = true →
      (∀ i ∈ Z, v i = 0) → (∀ i ∈ O, v i = 1) →
      0 ≤ ∑ x ∈ range N, ((al : ℤ) * wt ws x - be) * v x
  | .leaf D J P, Z, O, h, hZ, hO => by
      simp only [Cert.ok, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      have a := sum_low Z O (fun x => D * (al * wt ws x) + pos J P x)
          (fun x => D * be + (neg J x + neg P x)) v bit hZ hO N
      have b := sum_rows N G v join push P h2 h3 J h1
      have e : ∑ x ∈ range N, (((D * (al * wt ws x) + pos J P x : ℕ) : ℤ) -
            ((D * be + (neg J x + neg P x) : ℕ) : ℤ)) * v x =
          D * ∑ x ∈ range N, ((al : ℤ) * wt ws x - be) * v x +
          ∑ x ∈ range N, ((pos J P x : ℤ) - (neg J x + neg P x : ℕ)) * v x := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        push_cast
        ring
      rw [e] at a
      have h4' := (Nat.cast_lt (α := ℤ)).mpr h4
      push_cast at h4'
      by_contra! hneg
      have : (D : ℤ) * ∑ x ∈ range N, ((al : ℤ) * wt ws x - be) * v x ≤ D * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg D)
      push_cast at a b
      linarith
  | .split i c d, Z, O, h, hZ, hO => by
      simp only [Cert.ok, Bool.and_eq_true] at h
      rcases bit i with hi | hi
      · exact Cert.sound N G ws al be v bit join push c _ _ h.1
          (by simpa using ⟨hi, hZ⟩) hO
      · exact Cert.sound N G ws al be v bit join push d _ _ h.2 hZ
          (by simpa using ⟨hi, hO⟩)

def dec (K x : ℕ) : Finset (Fin K) := univ.filter (fun a => x.testBit a.val)

lemma mem_dec {K x : ℕ} (a : Fin K) : a ∈ dec K x ↔ x.testBit a.val = true := by simp [dec]

lemma dec_or (K i j : ℕ) : dec K (i ||| j) = dec K i ∪ dec K j := by
  ext a
  simp [mem_dec]

lemma dec_inj {K x y : ℕ} (hx : x < 2 ^ K) (hy : y < 2 ^ K) (h : dec K x = dec K y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < K
  · have := Finset.ext_iff.mp h ⟨i, hi⟩
    simp only [mem_dec] at this
    exact Bool.eq_iff_iff.mpr this
  · have hK : 2 ^ K ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hK), Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hK)]

lemma dec_image (K : ℕ) : (range (2 ^ K)).image (dec K) = univ := by
  apply eq_univ_of_card
  rw [card_image_of_injOn, card_range]
  · simp
  · intro x hx y hy h
    exact dec_inj (by simpa using hx) (by simpa using hy) h

lemma sum_dec (K : ℕ) (D : Finset (Finset (Fin K))) (s : Finset (Fin K) → ℤ) :
    ∑ U ∈ D, s U = ∑ x ∈ range (2 ^ K), s (dec K x) * (if dec K x ∈ D then (1 : ℤ) else 0) := by
  have h : ∑ U ∈ D, s U = ∑ U : Finset (Fin K), s U * (if U ∈ D then (1 : ℤ) else 0) := by
    simp [mul_ite]
  rw [h, ← dec_image K, sum_image]
  intro x hx y hy h
  exact dec_inj (by simpa using hx) (by simpa using hy) h

def pull {m c : ℕ} (e : Fin c ↪ Fin m) (X : Finset (Fin m)) : Finset (Fin c) :=
  univ.filter (fun i => e i ∈ X)

lemma mem_pull {m c : ℕ} (e : Fin c ↪ Fin m) (X : Finset (Fin m)) (i : Fin c) :
    i ∈ pull e X ↔ e i ∈ X := by simp [pull]

lemma score_sum {m c : ℕ} (F : Finset (Finset (Fin m))) (e : Fin c ↪ Fin m)
    (w : Fin c → ℤ) :
    ∑ X ∈ F, ∑ i, w i * (if e i ∈ X then (1 : ℤ) else -1) =
      ∑ i, w i * (2 * ((F.filter (e i ∈ ·)).card : ℤ) - F.card) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  congr 1
  have h : ∀ X ∈ F, (if e i ∈ X then (1 : ℤ) else -1) =
      2 * (if e i ∈ X then (1 : ℤ) else 0) - 1 := by
    intro X _
    split_ifs <;> norm_num
  rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, sum_boole]
  simp

lemma local_criterion {m c : ℕ} (F : Finset (Finset (Fin m))) (e : Fin c ↪ Fin m)
    (w : Fin c → ℤ) (hw0 : ∀ i, 0 ≤ w i) (hwp : 0 < ∑ i, w i)
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (loc : ∀ D : Finset (Finset (Fin c)), (∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D) →
      (∀ H : Finset (Fin c), H.map e ∈ F → ∀ U ∈ D, U ∪ H ∈ D) →
      0 ≤ ∑ U ∈ D, ∑ i, w i * (if i ∈ U then (1 : ℤ) else -1)) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin m), B = univ.map e := ⟨_, rfl⟩
  have pos : 0 ≤ ∑ X ∈ F, ∑ i, w i * (if e i ∈ X then (1 : ℤ) else -1) := by
    have maps : ∀ X ∈ F, X \ B ∈ F.image (· \ B) := fun X hX => mem_image_of_mem _ hX
    rw [← sum_fiberwise_of_maps_to maps]
    apply sum_nonneg
    intro K _
    have inj : ∀ X ∈ F.filter (fun X => X \ B = K), ∀ Y ∈ F.filter (fun X => X \ B = K),
        pull e X = pull e Y → X = Y := by
      intro X hX Y hY h
      have hx := (mem_filter.mp hX).2
      have hy := (mem_filter.mp hY).2
      ext a
      by_cases ha : a ∈ B
      · rw [hB] at ha
        obtain ⟨i, _, rfl⟩ := mem_map.mp ha
        rw [← mem_pull, ← mem_pull, h]
      · have h1 : a ∈ X \ B ↔ a ∈ Y \ B := by rw [hx, hy]
        simpa [ha] using h1
    have key := loc ((F.filter (fun X => X \ B = K)).image (pull e)) (by
      intro U hU V hV
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hU
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hV
      obtain ⟨hXF, hXK⟩ := mem_filter.mp hX
      obtain ⟨hYF, hYK⟩ := mem_filter.mp hY
      refine mem_image.mpr ⟨X ∪ Y, mem_filter.mpr ⟨huc X hXF Y hYF, ?_⟩, ?_⟩
      · rw [union_sdiff_distrib, hXK, hYK, union_self]
      · ext i
        simp [mem_pull]) (by
      intro H hH U hU
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hU
      obtain ⟨hXF, hXK⟩ := mem_filter.mp hX
      have hz : H.map e \ B = ∅ := by
        rw [hB]
        exact sdiff_eq_empty_iff_subset.mpr (map_subset_map.mpr (subset_univ _))
      refine mem_image.mpr ⟨X ∪ H.map e, mem_filter.mpr ⟨huc X hXF _ hH, ?_⟩, ?_⟩
      · rw [union_sdiff_distrib, hXK, hz, union_empty]
      · ext i
        simp [mem_pull])
    rw [sum_image inj] at key
    simpa only [mem_pull] using key
  by_contra! h
  rw [score_sum] at pos
  have up : ∑ i, w i * (2 * ((F.filter (e i ∈ ·)).card : ℤ) - F.card) ≤ ∑ i, w i * (-1) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw0 i)
    have := h (e i)
    omega
  rw [← sum_mul] at up
  linarith


def wf (ws : List ℕ) (i : ℕ) : ℕ := ws.getD i 0

structure Conf where
  G : List ℕ
  ws : List ℕ
  al : ℕ
  be : ℕ
  c : Cert

/-- The full check of one configuration on `K` points. -/
def Conf.ok (K : ℕ) (t : Conf) : Bool :=
  t.c.ok (2 ^ K) t.G t.ws t.al t.be [] [] &&
  (decide (0 < t.al) && decide (2 * t.be = t.al * ∑ i : Fin K, wf t.ws i) &&
    decide (0 < ∑ i : Fin K, wf t.ws i) &&
    (List.range (2 ^ K)).all fun x =>
      Nat.beq (wt t.ws x) (∑ i : Fin K, bif x.testBit i.val then wf t.ws i else 0))

lemma Conf.sound {m K : ℕ} (t : Conf) (ht : t.ok K = true) (F : Finset (Finset (Fin m)))
    (e : Fin K ↪ Fin m) (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (hG : ∀ g ∈ t.G, (dec K g).map e ∈ F) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  classical
  simp only [Conf.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ht
  obtain ⟨hc, ⟨⟨hal, hbe⟩, hwp⟩, hw⟩ := ht
  apply local_criterion F e (fun i => (wf t.ws i : ℤ)) (fun i => Int.natCast_nonneg _)
    (by exact_mod_cast hwp) huc
  intro D closed gens
  let v (i : ℕ) : ℤ := if dec K i ∈ D then 1 else 0
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join (i j) : v i + v j - v (i ||| j) ≤ 1 := by
    dsimp only [v]
    rw [dec_or]
    by_cases a : dec K i ∈ D <;> by_cases b : dec K j ∈ D
    · simp [a, b, closed _ a _ b]
    all_goals simp only [a, b, if_true, if_false]; split_ifs <;> omega
  have push : ∀ g ∈ t.G, ∀ i, v i ≤ v (i ||| g) := by
    intro g hg i
    dsimp only [v]
    rw [dec_or]
    by_cases a : dec K i ∈ D
    · simp [a, gens _ (hG g hg) _ a]
    · simp only [a, if_false]; split_ifs <;> omega
  have key := Cert.sound (2 ^ K) t.G t.ws t.al t.be v bit join push t.c [] [] hc (by simp) (by simp)
  rw [sum_dec]
  have e1 : ∀ x ∈ range (2 ^ K), (t.al : ℤ) * ((∑ i : Fin K, (wf t.ws i : ℤ) *
        (if i ∈ dec K x then (1 : ℤ) else -1)) * (if dec K x ∈ D then (1 : ℤ) else 0)) =
      2 * (((t.al : ℤ) * wt t.ws x - t.be) * v x) := by
    intro x hx
    have h1 := Nat.eq_of_beq_eq_true (hw x (mem_range.mp hx))
    have h2 : ∑ i : Fin K, (wf t.ws i : ℤ) * (if i ∈ dec K x then (1 : ℤ) else -1) =
        2 * wt t.ws x - ∑ i : Fin K, (wf t.ws i : ℤ) := by
      rw [h1]
      push_cast
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hb : x.testBit i.val = true
      · have h' : i ∈ dec K x := (mem_dec i).mpr hb
        simp only [h', hb, if_true, cond_true]
        ring
      · have h' : i ∉ dec K x := fun h => hb ((mem_dec i).mp h)
        simp only [Bool.not_eq_true] at hb
        simp only [h', hb, if_false, cond_false]
        push_cast
        ring
    have h3 : (2 : ℤ) * t.be = t.al * ∑ i : Fin K, (wf t.ws i : ℤ) := by exact_mod_cast hbe
    rw [h2]
    change _ * (_ * v x) = _
    linear_combination (v x) * h3
  have e2 : (t.al : ℤ) * ∑ x ∈ range (2 ^ K), ((∑ i : Fin K, (wf t.ws i : ℤ) *
        (if i ∈ dec K x then (1 : ℤ) else -1)) * (if dec K x ∈ D then (1 : ℤ) else 0)) =
      2 * ∑ x ∈ range (2 ^ K), ((t.al : ℤ) * wt t.ws x - t.be) * v x := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl e1
  have h5 : 0 ≤ (t.al : ℤ) * ∑ x ∈ range (2 ^ K), ((∑ i : Fin K, (wf t.ws i : ℤ) *
        (if i ∈ dec K x then (1 : ℤ) else -1)) * (if dec K x ∈ D then (1 : ℤ) else 0)) := by
    rw [e2]; linarith
  exact nonneg_of_mul_nonneg_right h5 (by exact_mod_cast hal)

def conf0 : Conf where
  G := [7, 25, 30]
  ws := [4, 3, 3, 3, 3]
  al := 1
  be := 8
  c :=
  (.split 0 (.split 1 (.leaf 1 [] [(4,4,25), (1,4,7), (2,6,25), (1,7,25), (1,3,30), (3,2,25),
      (4,8,7), (1,12,25), (1,9,30), (1,12,7), (3,16,30), (1,17,7), (2,18,7), (2,20,7),
      (2,16,25), (2,24,7), (1,8,30), (2,2,7), (1,5,30), (2,10,25)])
  (.leaf 1 [(2,1,10), (2,1,12), (2,1,18), (2,1,20), (1,2,24), (1,4,24)] [(4,2,25), (1,5,25),
      (4,4,25), (1,9,7), (2,6,30), (2,1,25), (4,8,7), (1,17,7), (1,8,30), (4,16,7), (1,16,30),
      (8,1,30), (1,3,25), (2,1,7)]))
  (.split 1 (.leaf 1 [(1,3,8), (1,5,8), (1,6,16), (1,2,17), (1,4,9), (1,2,24), (1,4,24),
      (1,6,8)] [(3,2,25), (3,4,25), (1,20,25), (2,8,7), (2,10,7), (1,12,7), (2,0,25), (4,16,7),
      (1,20,7), (2,18,25), (4,0,30), (1,12,25), (8,7,25), (10,0,7)])
  (.leaf 1 [(1,6,16), (2,1,10), (1,4,24), (2,1,12), (1,6,8), (2,1,18), (2,1,20), (1,2,24)]
      [(4,2,25), (4,4,25), (1,9,7), (1,3,25), (2,0,25), (4,8,7), (1,5,25), (4,16,7), (1,17,7),
      (4,0,30), (8,1,30), (2,0,7)])))

lemma conf0_ok : conf0.ok 5 = true := by decide +kernel

def conf1 : Conf where
  G := [21, 25, 30]
  ws := [14, 4, 12, 12, 16]
  al := 1
  be := 29
  c :=
  (.split 0 (.split 1 (.split 2 (.leaf 1 [] [(5,6,25), (1,16,25), (3,8,25), (8,6,21), (14,8,21),
      (3,9,21), (13,10,21), (5,12,21), (1,14,21), (12,16,21), (9,18,21), (1,20,21), (2,4,25),
      (11,3,25), (1,24,21), (15,4,30), (3,5,30)])
  (.leaf 2 [(4,6,9), (2,2,9), (14,6,10), (16,3,14), (6,5,10), (6,6,18), (2,2,5), (6,10,18),
      (3,12,16), (6,3,18)] [(2,20,21), (1,4,21), (2,6,21), (8,8,21), (7,12,21), (23,16,21),
      (2,24,21), (34,2,25), (30,2,30), (26,8,25), (58,23,25), (33,4,25), (90,2,21)]))
  (.leaf 1 [(1,1,6), (1,4,9), (1,1,10), (2,5,9), (5,1,12), (7,4,10), (13,1,14), (2,6,16),
      (1,1,16), (1,4,18), (5,1,18), (1,8,20), (5,6,8), (7,8,16), (3,10,16), (8,4,24), (1,5,8)]
      [(2,3,25), (2,10,30), (5,6,21), (3,8,30), (3,18,21), (10,2,30), (13,1,25), (15,2,25),
      (29,1,30), (9,3,21), (25,21,25), (38,1,21)]))
  (.leaf 1 [(3,5,8), (1,3,8), (4,3,14), (3,4,9), (3,3,12), (3,1,12), (2,6,8), (1,3,6), (1,4,8),
      (7,6,10), (5,1,18), (1,8,20), (3,4,18), (3,10,16), (9,8,16), (1,1,16), (10,4,24),
      (6,1,14)] [(11,2,21), (3,6,21), (1,18,21), (3,10,25), (2,3,21), (13,0,25), (14,2,25),
      (15,0,30), (29,21,30), (25,21,25), (67,0,21)]))

lemma conf1_ok : conf1.ok 5 = true := by decide +kernel

lemma labels {m : ℕ} (x a b c d : Fin m)
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) (xd : x ≠ d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ e : Fin 5 ↪ Fin m, e 0 = x ∧ e 1 = a ∧ e 2 = b ∧ e 3 = c ∧ e 4 = d := by
  have inj : Function.Injective (![x,a,b,c,d] : Fin 5 → Fin m) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [xa,xb,xc,xd,ab,ac,ad,bc,bd,cd,Ne.symm xa,Ne.symm xb,Ne.symm xc,
        Ne.symm xd,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]
  exact ⟨⟨_, inj⟩, rfl, rfl, rfl, rfl, rfl⟩

lemma finish {m : ℕ} (F : Finset (Finset (Fin m))) (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (x a b c d : Fin m)
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) (xd : x ≠ d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (hV : {a,b,c,d} ∈ F)
    (h : ({x,a,b} ∈ F ∧ {x,c,d} ∈ F) ∨ ({x,b,d} ∈ F ∧ {x,c,d} ∈ F)) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  obtain ⟨e, ex, ea, eb, ec, ed⟩ := labels x a b c d xa xb xc xd ab ac ad bc bd cd
  have h25 : (dec 5 25).map e ∈ F := by
    rw [show dec 5 25 = {0,3,4} by decide +kernel]
    simpa [ex,ec,ed] using h.elim And.right And.right
  have h30 : (dec 5 30).map e ∈ F := by
    rw [show dec 5 30 = {1,2,3,4} by decide +kernel]
    simpa [ea,eb,ec,ed] using hV
  rcases h with h | h
  · apply conf0.sound conf0_ok F e huc
    simp only [conf0, List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl | rfl)
    · rw [show dec 5 7 = {0,1,2} by decide +kernel]
      simpa [ex,ea,eb] using h.1
    · exact h25
    · exact h30
  · apply conf1.sound conf1_ok F e huc
    simp only [conf1, List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl | rfl)
    · rw [show dec 5 21 = {0,2,4} by decide +kernel]
      simpa [ex,eb,ed] using h.1
    · exact h25
    · exact h30

lemma pair {m : ℕ} {S : Finset (Fin m)} {y : Fin m} (h : S.card = 2) (hy : y ∈ S) :
    ∃ a, a ≠ y ∧ S = {a,y} := by
  obtain ⟨a, ha⟩ := card_eq_one.mp (show (S.erase y).card = 1 by rw [card_erase_of_mem hy,h])
  have hn : a ≠ y := (mem_erase.mp (show a ∈ S.erase y by rw [ha]; simp)).1
  refine ⟨a, hn, ?_⟩
  rw [← insert_erase hy, ha, pair_comm]

theorem prove : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  classical
  intro m F U A B x huc hU ha hb ca cb hne au bu xa xb he
  let V := U.erase x
  let P := A.erase x
  let Q := B.erase x
  have hv : V.card = 4 := by rw [show V = U.erase x from rfl, card_erase_of_mem (au xa), hU]
  have hp : P.card = 2 := by rw [show P = A.erase x from rfl, card_erase_of_mem xa, ca]
  have hq : Q.card = 2 := by rw [show Q = B.erase x from rfl, card_erase_of_mem xb, cb]
  have pv : P ⊆ V := fun _ h => mem_erase.mpr ⟨(mem_erase.mp h).1, au (mem_erase.mp h).2⟩
  have qv : Q ⊆ V := fun _ h => mem_erase.mpr ⟨(mem_erase.mp h).1, bu (mem_erase.mp h).2⟩
  have xne {t : Fin m} (ht : t ∈ V) : x ≠ t := (mem_erase.mp ht).1.symm
  have ap : insert x P = A := insert_erase xa
  have bq : insert x Q = B := insert_erase xb
  by_cases hd : Disjoint P Q
  · obtain ⟨a,b,ab,ep⟩ := card_eq_two.mp hp
    obtain ⟨c,d,cd,eq⟩ := card_eq_two.mp hq
    have pa : a ∈ P := by rw [ep]; simp
    have pb : b ∈ P := by rw [ep]; simp
    have qc : c ∈ Q := by rw [eq]; simp
    have qd : d ∈ Q := by rw [eq]; simp
    have n {s t : Fin m} (hs : s ∈ P) (ht : t ∈ Q) : s ≠ t :=
      fun e => disjoint_left.mp hd hs (e.symm ▸ ht)
    have all : P ∪ Q = V :=
      eq_of_subset_of_card_le (union_subset pv qv) (by rw [card_union_of_disjoint hd,hp,hq,hv])
    apply finish F huc x a b c d (xne (pv pa)) (xne (pv pb)) (xne (qv qc)) (xne (qv qd))
      ab (n pa qc) (n pa qd) (n pb qc) (n pb qd) cd
    · change V ∈ F at he
      have quad : P ∪ Q = {a,b,c,d} := by
        ext t
        simp [ep, eq, or_left_comm, or_comm, or_assoc]
      rw [← all, quad] at he
      exact he
    · left
      rw [ep] at ap
      rw [eq] at bq
      exact ⟨ap ▸ ha, bq ▸ hb⟩
  · obtain ⟨d,pd,qd⟩ := not_disjoint_iff.mp hd
    obtain ⟨b,bd,ep⟩ := pair hp pd
    obtain ⟨c,cd,eq⟩ := pair hq qd
    have bc : b ≠ c := by
      intro e
      apply hne
      rw [← ap, ← bq, ep, eq, e]
    have pb : b ∈ P := by rw [ep]; simp
    have qc : c ∈ Q := by rw [eq]; simp
    have sub : P ∪ Q ⊆ V := union_subset pv qv
    have triple : P ∪ Q = {b,c,d} := by
      ext t
      simp [ep, eq, or_assoc, or_left_comm, or_comm]
    have size : (P ∪ Q).card = 3 := by
      rw [triple]
      exact card_eq_three.mpr ⟨b,c,d,bc,bd,cd,rfl⟩
    obtain ⟨a,ea⟩ := card_eq_one.mp (show (V \ (P ∪ Q)).card = 1 by
      rw [card_sdiff_of_subset sub, hv, size])
    obtain ⟨av,an⟩ := mem_sdiff.mp (show a ∈ V \ (P ∪ Q) by rw [ea]; simp)
    have n {t : Fin m} (ht : t ∈ P ∪ Q) : a ≠ t := fun e => an (e.symm ▸ ht)
    apply finish F huc x a b c d (xne av) (xne (pv pb)) (xne (qv qc)) (xne (pv pd))
      (n (mem_union_left _ pb)) (n (mem_union_right _ qc)) (n (mem_union_left _ pd)) bc bd cd
    · have all : insert a (P ∪ Q) = V := by
        rw [← singleton_union, ← ea, sdiff_union_of_subset sub]
      change V ∈ F at he
      rw [← all, triple] at he
      exact he
    · right
      rw [ep] at ap
      rw [eq] at bq
      exact ⟨ap ▸ ha, bq ▸ hb⟩

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2.prove
