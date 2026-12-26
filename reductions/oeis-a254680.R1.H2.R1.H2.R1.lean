import OMAReductions.R_oeis_a254680_R1_H2_R1

-- Reduction oeis-a254680.R1.H2.R1.H2.R1 of step oeis-a254680.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a254680_R1_H2_R1_H2_R1

open OMA.S_oeis_a254680

lemma large_count (n : ℕ) (hn : 0 < n) : ∃ m : ℕ, 0 < m ∧ m ≤ 92*n^2 ∧ n < r m := by
  let box := Finset.range (8*n) ×ˢ Finset.range (3*n) ×ˢ Finset.range (4*n)
  let values := Finset.range (92*n^2+1)
  let F : ℕ × ℕ × ℕ → ℕ := fun p =>
    p.1 * (p.1 + 1) / 2 + (2 * p.2.1) ^ 2 + p.2.2 * (3 * p.2.2 + 1) / 2
  have hmaps : ∀ p ∈ box, F p ∈ values := by
    rintro ⟨x, y, z⟩ h
    simp only [box, Finset.mem_product, Finset.mem_range] at h
    obtain ⟨hx, hy, hz⟩ := h
    have hX : x*(x+1) ≤ 64*n^2 := by
      calc
        _ ≤ 8*n * (8*n) := Nat.mul_le_mul hx.le hx
        _ = _ := by ring
    have hY : (2*y)^2 ≤ 36*n^2 := by
      calc
        _ ≤ (2*(3*n))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hy.le) 2
        _ = _ := by ring
    have hZ : z*(3*z+1) ≤ 48*n^2 := by
      calc
        _ ≤ 4*n * (12*n) := Nat.mul_le_mul hz.le (by omega)
        _ = _ := by ring
    simp only [F, values, Finset.mem_range]
    omega
  have hcard : values.card * n < box.card := by
    simp only [values, box, Finset.card_product, Finset.card_range]
    calc
      _ < 96*n^2*n := Nat.mul_lt_mul_of_pos_right (by nlinarith) hn
      _ = _ := by ring
  obtain ⟨m, hm, hcount⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
  have hmr : n < r m := by
    apply lt_of_lt_of_le hcount
    unfold r
    apply Finset.card_le_card
    rintro ⟨x, y, z⟩ hp
    obtain ⟨_, he⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨?_, he⟩
    change x*(x+1)/2 + (2*y)^2 + z*(3*z+1)/2 = m at he
    have hs (t : ℕ) : t ≤ t*t := by cases t <;> nlinarith
    have hx : 2*x ≤ x*(x+1) := by nlinarith [hs x]
    have hy : y ≤ (2*y)^2 := by nlinarith [hs y]
    have hz : 2*z ≤ z*(3*z+1) := by nlinarith [hs z]
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  refine ⟨m, ?_, Nat.le_of_lt_succ (Finset.mem_range.mp hm), hmr⟩
  by_contra! hm0
  have hzero : m = 0 := by omega
  rw [hzero] at hmr
  have hr0 : r 0 = 1 := by decide
  omega


-- Coefficient extraction and restriction to a finite box adapted from @shanyao114.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a254680.R1.H1.lean#L57-L135 (via LTS Wiki)
lemma coeff_eq_card {α : Type*} (S : Finset α) (v : α → ℕ) (B m : ℕ)
    (hB : S.card < B) :
    ((∑ p ∈ S, B ^ v p) / B ^ m) % B = (S.filter (fun p => v p = m)).card := by
  have hBpos : 0 < B := by omega
  have hBm : 0 < B ^ m := pow_pos hBpos m
  have hf1 : (S.filter (fun p => ¬ v p < m)).filter (fun p => v p = m) = S.filter (fun p => v p = m) := by
    ext p; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
  have hf2 : (S.filter (fun p => ¬ v p < m)).filter (fun p => ¬ v p = m) = S.filter (fun p => m < v p) := by
    ext p; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, by omega⟩, fun h => ⟨⟨h.1, by omega⟩, by omega⟩⟩
  have hsplit : ∑ p ∈ S, B ^ v p =
      (∑ p ∈ S.filter (fun p => v p < m), B ^ v p) +
      ((∑ p ∈ S.filter (fun p => v p = m), B ^ v p) +
       (∑ p ∈ S.filter (fun p => m < v p), B ^ v p)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p => v p < m)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun p => ¬ v p < m)) (fun p => v p = m), hf1, hf2]
  have hlt : ∑ p ∈ S.filter (fun p => v p < m), B ^ v p < B ^ m := by
    cases m with
    | zero =>
      have : S.filter (fun p => v p < 0) = ∅ := by ext p; simp
      rw [this]; simp
    | succ k =>
      calc ∑ p ∈ S.filter (fun p => v p < k + 1), B ^ v p
          ≤ ∑ _p ∈ S.filter (fun p => v p < k + 1), B ^ k :=
            Finset.sum_le_sum fun p hp =>
              Nat.pow_le_pow_right hBpos (by simp only [Finset.mem_filter] at hp; omega)
        _ = (S.filter (fun p => v p < k + 1)).card * B ^ k := by simp
        _ ≤ S.card * B ^ k := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ < B * B ^ k := Nat.mul_lt_mul_of_pos_right hB (pow_pos hBpos k)
        _ = B ^ (k + 1) := by rw [pow_succ, mul_comm]
  have heq : ∑ p ∈ S.filter (fun p => v p = m), B ^ v p =
      (S.filter (fun p => v p = m)).card * B ^ m := by
    calc ∑ p ∈ S.filter (fun p => v p = m), B ^ v p
        = ∑ _p ∈ S.filter (fun p => v p = m), B ^ m :=
          Finset.sum_congr rfl fun p hp => by simp only [Finset.mem_filter] at hp; rw [hp.2]
      _ = (S.filter (fun p => v p = m)).card * B ^ m := by simp
  have hdvd : B ^ (m + 1) ∣ ∑ p ∈ S.filter (fun p => m < v p), B ^ v p :=
    Finset.dvd_sum fun p hp =>
      pow_dvd_pow B (by simp only [Finset.mem_filter] at hp; omega)
  rcases hdvd with ⟨q, hq⟩
  have htot : ∑ p ∈ S, B ^ v p =
      (∑ p ∈ S.filter (fun p => v p < m), B ^ v p) +
      ((S.filter (fun p => v p = m)).card + q * B) * B ^ m := by
    rw [hsplit, heq, hq]; ring
  rw [htot, Nat.add_mul_div_right _ _ hBm, Nat.div_eq_of_lt hlt, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_of_le_of_lt (Finset.card_filter_le _ _) hB)]

lemma filter_card_eq_r {m : ℕ} (hm : m ≤ 65535) :
    ((Finset.range 512 ×ˢ Finset.range 128 ×ˢ Finset.range 256).filter
      (fun p => p.1 * (p.1 + 1) / 2 + (2 * p.2.1) ^ 2 + p.2.2 * (3 * p.2.2 + 1) / 2 = m)).card = OMA.S_oeis_a254680.r m := by
  unfold OMA.S_oeis_a254680.r
  apply congrArg Finset.card
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  have h1 : x ≤ x * (x + 1) / 2 := by
    rcases x with _ | k
    · simp
    · have : 2 * (k + 1) ≤ (k + 1) * (k + 1 + 1) := by nlinarith
      omega
  have h2 : y ≤ (2 * y) ^ 2 := by nlinarith
  have h3 : z ≤ z * (3 * z + 1) / 2 := by
    rcases z with _ | k
    · simp
    · have : 2 * (k + 1) ≤ (k + 1) * (3 * (k + 1) + 1) := by nlinarith
      omega
  constructor
  · rintro ⟨_, hval⟩
    exact ⟨⟨by omega, by omega, by omega⟩, hval⟩
  · rintro ⟨_, hval⟩
    have hx : x < 512 := by
      by_contra h
      have : 512 * 513 ≤ x * (x + 1) := by nlinarith
      omega
    have hy : y < 128 := by by_contra h; nlinarith
    have hz : z < 256 := by
      by_contra h
      have : 256 * 769 ≤ z * (3 * z + 1) := by nlinarith
      omega
    exact ⟨⟨hx, hy, hz⟩, hval⟩

-- Binary summation and multiplication adapted from @shanyao114.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a254680.R1.H1.lean#L36-L55 (via LTS Wiki)
lemma packed_counts (G : (ℕ → ℕ) → ℕ → ℕ → ℕ)
    (h0 : ∀ f a, G f 0 a = 33554432 ^ f a)
    (hs : ∀ f d a, G f (d+1) a = G f d a + G f d (a + 2 ^ d))
    (P : ℕ)
    (hp : P = G (fun x => x*(x+1)/2) 9 0 *
      (G (fun y => (2*y)^2) 7 0 * G (fun z => z*(3*z+1)/2) 8 0))
    (m : ℕ) (hm : m ≤ 65535) : (P / 33554432 ^ m) % 33554432 = r m := by
  have sumG (f : ℕ → ℕ) (d a : ℕ) :
      G f d a = ∑ i ∈ Finset.range (2 ^ d), 33554432 ^ f (a+i) := by
    induction d generalizing a with
    | zero => simp [h0]
    | succ d ih =>
      rw [hs, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
      simp only [add_assoc]
  let v := fun p : ℕ × ℕ × ℕ =>
    p.1*(p.1+1)/2 + (2*p.2.1)^2 + p.2.2*(3*p.2.2+1)/2
  have hP : P = ∑ p ∈ Finset.range 512 ×ˢ Finset.range 128 ×ˢ Finset.range 256,
      33554432 ^ v p := by
    rw [hp, sumG, sumG, sumG]
    rw [show (2^9 : ℕ) = 512 from rfl, show (2^7 : ℕ) = 128 from rfl,
      show (2^8 : ℕ) = 256 from rfl]
    simp_rw [zero_add, Finset.sum_product]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only [v]
    rw [← pow_add, ← pow_add, Nat.add_assoc]
  rw [hP, coeff_eq_card _ _ _ _ (by simp)]
  exact filter_card_eq_r hm

/-- Check the witness list against successive indices starting with 102. -/
lemma witness_block (ws : List ℕ) (P : ℕ)
    (hP : ∀ m : ℕ, m ≤ 65535 → (P / 33554432 ^ m) % 33554432 = r m)
    (hc : ((ws.zipIdx 102).all fun q =>
      Nat.ble 1 q.1 && Nat.ble q.1 65535 &&
        Nat.beq ((P / 33554432 ^ q.1) % 33554432) q.2) = true)
    (n : ℕ) (hn : 102 ≤ n) (h : n < 102 + ws.length) :
    ∃ m : ℕ, 0 < m ∧ r m = n := by
  have hi : n-102 < ws.length := by omega
  have mem : (ws[n-102], n) ∈ ws.zipIdx 102 :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨hn, List.getElem?_eq_getElem hi⟩
  have eqn := List.all_eq_true.mp hc _ mem
  simp only [Bool.and_eq_true] at eqn
  obtain ⟨⟨hlo,hhi⟩,he⟩ := eqn
  refine ⟨ws[n-102], Nat.le_of_ble_eq_true hlo, ?_⟩
  rw [← hP _ (Nat.le_of_ble_eq_true hhi)]
  exact Nat.eq_of_beq_eq_true he

-- Adapted from the interval certificate of @shanyao114 using larger ranges and radix.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a254680.R1.H1.lean#L13-L34 (via LTS Wiki)
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma finite_counts (n : ℕ) (hn : 102 ≤ n) (h : n ≤ 218) : ∃ m : ℕ, 0 < m ∧ r m = n := by
  let G := fun (f : ℕ → ℕ) (d : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun a => 33554432 ^ f a) (fun k g a => g a + g (a + 2^k)) d
  let P := G (fun x => x*(x+1)/2) 9 0 *
    (G (fun y => (2*y)^2) 7 0 * G (fun z => z*(3*z+1)/2) 8 0)
  let ws : List ℕ := [13662, 14696, 15382, 15172, 15416, 17782, 16957, 13557, 15846, 18231,
     16992, 16511, 16747, 18062, 17582, 20751, 18686, 18601, 20361, 19057,
     19672, 20851, 21786, 22391, 23042, 21516, 21037, 23061, 23522, 22066,
     20281, 22206, 25517, 26001, 24701, 25847, 24321, 25062, 29346, 24776,
     30486, 28122, 30217, 27676, 28254, 25426, 29242, 34331, 29706, 34386,
     29412, 29906, 30837, 33402, 33127, 32681, 30371, 39532, 35387, 34247,
     36711, 37686, 38726, 39947, 35996, 37152, 38082, 35436, 38992, 36822,
     35131, 33701, 34722, 39597, 42222, 46996, 36416, 43731, 41827, 42086,
     47267, 42152, 43522, 45137, 43956, 48807, 43137, 45551, 44957, 44336,
     44866, 45467, 50452, 46931, 47007, 48697, 52167, 52201, 55547, 56997,
     53366, 51257, 59747, 57437, 55781, 57552, 52981, 55261, 53961, 61021,
     57426, 64356, 61311, 64829, 55576, 63157, 53706]
  have checked : ((ws.zipIdx 102).all fun q =>
      Nat.ble 1 q.1 && Nat.ble q.1 65535 &&
        Nat.beq ((P / 33554432 ^ q.1) % 33554432) q.2) = true := by
    unfold ws P G
    decide +kernel
  exact witness_block ws P (packed_counts G (fun _ _ => rfl) (fun _ _ _ => rfl) P rfl)
    checked n hn (by change n < 102 + 117; omega)


-- Look only at levels skipped at their first crossing. A hit of any of the
-- three neighboring levels contributes one to the mass of the band.
lemma first_crossing (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 92*n^2 ∧ n ≤ r m ∧ ∀ j, 0 < j → j < m → r j < n := by
  obtain ⟨u, hu, hbu, hru⟩ := large_count n hn
  have e : ∃ m, 0 < m ∧ n ≤ r m := ⟨u, hu, hru.le⟩
  obtain ⟨hp, hq⟩ := Nat.find_spec e
  refine ⟨Nat.find e, hp, (Nat.find_min' e ⟨hu, hru.le⟩).trans hbu, hq, ?_⟩
  exact fun j hj hjm => lt_of_not_ge fun h => Nat.find_min e hjm ⟨hj, h⟩

lemma stop_at_mass (s : ℕ → ℕ) (n L : ℕ) (hzero : s 0 = 0)
    (hstep : ∀ t, s (t+1) ≤ s t + 1) (hend : n ≤ s L) :
    ∃ t ≤ L, s t = n := by
  have hex : ∃ t, n ≤ s t := ⟨L, hend⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hend, ?_⟩
  apply le_antisymm _ (Nat.find_spec hex)
  match he : Nat.find hex with
  | 0 => omega
  | k+1 =>
    have hk := Nat.find_min hex (show k < Nat.find hex by omega)
    have hs := hstep k
    omega

lemma band_step (m n t : ℕ) (hn : 0 < n) :
    let f := (fun t v : ℕ => ((Finset.range t).filter (fun j => r (m+j) = v)).card)
    f (t+1) (n-1) + f (t+1) n + f (t+1) (n+1) ≤
      f t (n-1) + f t n + f t (n+1) + 1 := by
  dsimp only
  simp only [Finset.card_filter, Finset.sum_range_succ]
  split_ifs <;> omega

-- For fixed band mass, the deficit in collision pairs forces many
-- occurrences of the middle level. The slack is (a-c)^2 + 3*b^2.
lemma collision_bound (a b c : ℕ) :
    (a+b+c)^2 ≤ 2*(a^2+b^2+c^2) + 2*(a+b+c)*b := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - c)]

-- A lower bound on the number of visits to the three-level band.
def H1 : Prop :=
  ∀ n : ℕ, 218 < n → ∀ m : ℕ, 0 < m → m ≤ 92*n^2 → n < r m →
    (∀ j, 0 < j → j < m → r j < n) →
    let f := (fun t v : ℕ => ((Finset.range t).filter (fun j => r (m+j) = v)).card)
    let L := 16*n^2 + 1
    n ≤ f L (n-1) + f L n + f L (n+1)

-- Among the first n visits to the band, two independently sampled
-- visits agree in level with probability strictly below one half.
def H2 : Prop :=
  ∀ n : ℕ, 218 < n → ∀ m : ℕ, 0 < m → m ≤ 92*n^2 → n < r m →
    (∀ j, 0 < j → j < m → r j < n) →
    let f := (fun t v : ℕ => ((Finset.range t).filter (fun j => r (m+j) = v)).card)
    ∀ t ≤ 16*n^2 + 1, f t (n-1) + f t n + f t (n+1) = n →
      2*((f t (n-1))^2 + (f t n)^2 + (f t (n+1))^2) < n^2

lemma bounded_witness (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 218 < n) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 108*n^2 ∧ r k = n := by
  have hp : 0 < n := by omega
  obtain ⟨m, hm, hbound, hge, hfirst⟩ := first_crossing n hp
  rcases hge.eq_or_lt with he | hgt
  · exact ⟨m, hm, by omega, he.symm⟩
  let f := (fun t v : ℕ => ((Finset.range t).filter (fun j => r (m+j) = v)).card)
  let s := fun t => f t (n-1) + f t n + f t (n+1)
  obtain ⟨t, ht, he⟩ := stop_at_mass s n (16*n^2 + 1)
    (by simp [s, f]) (fun t => band_step m n t hp) (h₁ n hn m hm hbound hgt hfirst)
  have hc := h₂ n hn m hm hbound hgt hfirst t ht he
  have hb := collision_bound (f t (n-1)) (f t n) (f t (n+1))
  change 2*((f t (n-1))^2 + (f t n)^2 + (f t (n+1))^2) < n^2 at hc
  change f t (n-1) + f t n + f t (n+1) = n at he
  rw [he] at hb
  have hpos : 0 < f t n := by
    by_contra! h
    have hz : 2*n*f t n = 0 := by rw [Nat.eq_zero_of_le_zero h, mul_zero]
    rw [hz, add_zero] at hb
    exact (not_le_of_gt hc) hb
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  obtain ⟨hjt, hvalue⟩ := Finset.mem_filter.mp hj
  have hj' := Finset.mem_range.mp hjt
  exact ⟨m+j, by omega, by omega, hvalue⟩

theorem main : H1 → H2 → OMA.R_oeis_a254680_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn hp hne
  by_cases h : n ≤ 218
  · exact finite_counts n (by omega) h
  obtain ⟨k, hk, _, hr⟩ := bounded_witness h₁ h₂ n (by omega)
  exact ⟨k, hk, hr⟩

end OMA.R_oeis_a254680_R1_H2_R1_H2_R1
