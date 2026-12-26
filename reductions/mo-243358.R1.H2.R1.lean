import OMAReductions.R_mo_243358_R1

/-!
A dyadic permutation formulation of the rainbow rectangle problem.

An entry has row x, column y and label z. The four indices below describe
equally labeled diagonals and their two crosses. Allowing repeated indices
also enforces properness and uniqueness of cells.

Use eight copies to balance the three coordinates. In a balanced array we
can number the entries of each row, column and label separately. This makes
the column and label addresses two permutations of the row addresses.
Both the alphabet size and the number of addresses per row can be taken
to be powers of two while leaving room for three disjoint alphabets.
-/

namespace OMA.R_mo_243358_R1_H2_R1

open SimpleGraph Finset

/-- Regularize three maps on nd indices, then express the result by two
permutations on eight times as many addresses. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (E : Type) [Fintype E] (x y z : E → Fin n),
    Fintype.card E = n * d →
    (∀ i j k l, z i = z j → x i = x k → y j = y k → x j = x l → y i = y l →
      i = j ∧ i = k ∧ i = l) →
    ∃ s t : Equiv.Perm (Fin (8 * n) × Fin d), ∀ i j k l : Fin (8 * n) × Fin d,
      (t i).1 = (t j).1 → i.1 = k.1 → (s j).1 = (s k).1 →
      j.1 = l.1 → (s i).1 = (s l).1 → i = j ∧ i = k ∧ i = l

/-- Once even one cross is excluded, the triangle construction yields
the scalar bound on three disjoint copies of the alphabet. -/
def H2 : Prop :=
  ∀ (A E : Type) [Fintype A] [Fintype E] (x y z : E → A),
    (∀ i j k, z i = z j → x i = x k → y j = y k → i = j ∧ i = k) →
      Fintype.card E ≤ ruzsaSzemerediNumberNat (3 * Fintype.card A)

/-- Is the difference in the number of available suffix bits bounded?
The new permutations may be chosen independently of the original ones. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ a b : ℕ, ∀ s t : Equiv.Perm (Fin (2 ^ a) × Fin (2 ^ b)),
    (∀ i j k l : Fin (2 ^ a) × Fin (2 ^ b),
      (t i).1 = (t j).1 → i.1 = k.1 → (s j).1 = (s k).1 →
      j.1 = l.1 → (s i).1 = (s l).1 → i = j ∧ i = k ∧ i = l) →
    ∃ u v : Equiv.Perm (Fin (2 ^ a) × Fin (2 ^ (b - K))),
      ∀ i j k : Fin (2 ^ a) × Fin (2 ^ (b - K)),
        (v i).1 = (v j).1 → i.1 = k.1 → (u j).1 = (u k).1 → i = j ∧ i = k

theorem dyadic_bound (linear : H2) (gap : H3) :
    ∃ C : ℕ, 0 < C ∧ ∀ a b : ℕ, ∀ s t : Equiv.Perm (Fin (2 ^ a) × Fin (2 ^ b)),
      (∀ i j k l : Fin (2 ^ a) × Fin (2 ^ b),
        (t i).1 = (t j).1 → i.1 = k.1 → (s j).1 = (s k).1 →
        j.1 = l.1 → (s i).1 = (s l).1 → i = j ∧ i = k ∧ i = l) →
      2 ^ a * 2 ^ b ≤ C * ruzsaSzemerediNumberNat (3 * 2 ^ a) := by
  obtain ⟨K, shrink⟩ := gap
  refine ⟨2 ^ K, by positivity, ?_⟩
  intro a b s t h
  obtain ⟨u, v, huv⟩ := shrink a b s t h
  have hsmall := linear (Fin (2 ^ a)) (Fin (2 ^ a) × Fin (2 ^ (b - K)))
    Prod.fst (fun i => (u i).1) (fun i => (v i).1) huv
  simp only [Fintype.card_prod, Fintype.card_fin] at hsmall
  have hpow : (2 : ℕ) ^ b ≤ 2 ^ K * 2 ^ (b - K) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    2 ^ a * 2 ^ b ≤ 2 ^ a * (2 ^ K * 2 ^ (b - K)) := Nat.mul_le_mul_left _ hpow
    _ = 2 ^ K * (2 ^ a * 2 ^ (b - K)) := Nat.mul_left_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hsmall

theorem dyadic {m : ℕ} (hm : 0 < m) : ∃ a : ℕ, 2 ^ a ≤ m ∧ m < 2 * 2 ^ a := by
  refine ⟨Nat.log 2 m, Nat.pow_log_le_self 2 hm.ne', ?_⟩
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) m
  rw [pow_succ, Nat.mul_comm] at h
  exact h

theorem large_fiber {E : Type} [Fintype E] (f : E → Fin 48 × Fin 48 × Fin 48) :
    ∃ a, Fintype.card E ≤ 110592 * (univ.filter fun i => f i = a).card := by
  classical
  let count (a : Fin 48 × Fin 48 × Fin 48) := (univ.filter fun i => f i = a).card
  obtain ⟨a, _, ha⟩ := exists_max_image univ count univ_nonempty
  refine ⟨a, ?_⟩
  calc
    Fintype.card E = (univ : Finset E).card := card_univ.symm
    _ = ∑ b, count b := card_eq_sum_card_fiberwise (f := f) (fun _ _ => mem_univ _)
    _ ≤ ∑ _b : Fin 48 × Fin 48 × Fin 48, count a := sum_le_sum ha
    _ = 110592 * count a := by simp [Fintype.card_prod]

theorem select_block {n q : ℕ} (hq : 0 < q) (hn : n < 48 * q)
    {E : Type} [Fintype E] (x y z : E → Fin n) (many : 110592 * q ≤ Fintype.card E)
    (h : ∀ i j k l, z i = z j → x i = x k → y j = y k → x j = x l → y i = y l →
      i = j ∧ i = k ∧ i = l) :
    ∃ (t : Finset E) (b : ℕ) (X Y Z : t → Fin q),
      Fintype.card E ≤ 221184 * (q * 2 ^ b) ∧ Fintype.card t = q * 2 ^ b ∧
      ∀ i j k l, Z i = Z j → X i = X k → Y j = Y k → X j = X l → Y i = Y l →
        i = j ∧ i = k ∧ i = l := by
  classical
  let tag (v : Fin n) : Fin 48 := ⟨v.val % 48, by omega⟩
  let slot (v : Fin n) : Fin q := ⟨v.val / 48, by have hv := v.isLt; omega⟩
  have restore {u v : Fin n} (a : tag u = tag v) (b : slot u = slot v) : u = v := by
    have ha : u.val % 48 = v.val % 48 := congrArg Fin.val a
    have hb : u.val / 48 = v.val / 48 := congrArg Fin.val b
    exact Fin.ext (by omega)
  let f (i : E) := (tag (x i), tag (y i), tag (z i))
  obtain ⟨a, ha⟩ := large_fiber f
  let s := univ.filter fun i => f i = a
  have hs : Fintype.card E ≤ 110592 * s.card := ha
  have hsq : q ≤ s.card := by omega
  obtain ⟨b, hlo, hhi⟩ := dyadic (Nat.div_pos hsq hq)
  have hcut : q * 2 ^ b ≤ s.card := (Nat.mul_le_mul_left q hlo).trans (Nat.mul_div_le _ _)
  obtain ⟨t, ht, hc⟩ := exists_subset_card_eq hcut
  have hupper : s.card ≤ 2 * (q * 2 ^ b) := by
    calc
      s.card ≤ 2 * 2 ^ b * q := ((Nat.div_lt_iff_lt_mul hq).mp hhi).le
      _ = 2 * (q * 2 ^ b) := by ring
  have hsize : Fintype.card E ≤ 221184 * (q * 2 ^ b) := by omega
  have same (i j : t) :
      tag (x i) = tag (x j) ∧ tag (y i) = tag (y j) ∧ tag (z i) = tag (z j) := by
    have ai : f i = a := (mem_filter.mp (ht i.property)).2
    have aj : f j = a := (mem_filter.mp (ht j.property)).2
    simpa only [f, Prod.mk.injEq] using ai.trans aj.symm
  refine ⟨t, b, fun i => slot (x i), fun i => slot (y i), fun i => slot (z i),
    hsize, (Fintype.card_coe t).trans hc, ?_⟩
  intro i j k l zij xik yjk xjl yil
  obtain ⟨ij, ik, il⟩ := h i j k l (restore (same i j).2.2 zij)
    (restore (same i k).1 xik) (restore (same j k).2.1 yjk)
    (restore (same j l).1 xjl) (restore (same i l).2.1 yil)
  exact ⟨Subtype.ext ij, Subtype.ext ik, Subtype.ext il⟩

theorem array_bound (balance : H1) (linear : H2) (gap : H3) :
    ∃ D M : ℕ, 0 < D ∧ ∀ n : ℕ, M ≤ n → ∀ (E : Type) [Fintype E] (x y z : E → Fin n),
      (∀ i j k l, z i = z j → x i = x k → y j = y k → x j = x l → y i = y l →
        i = j ∧ i = k ∧ i = l) →
      Fintype.card E ≤ D * max n (3 * ruzsaSzemerediNumberNat n) := by
  classical
  obtain ⟨C, hC, bound⟩ := dyadic_bound linear gap
  refine ⟨9216 * C, 24, by positivity, ?_⟩
  intro n hn E _ x y z h
  obtain ⟨a, hlo, hhi⟩ := dyadic (show 0 < n / 24 by omega)
  let q : ℕ := 2 ^ a
  have hq : 0 < q := by dsimp [q]; positivity
  have hle : 24 * q ≤ n := by dsimp [q]; omega
  have hlt : n < 48 * q := by dsimp [q]; omega
  by_cases many : 110592 * q ≤ Fintype.card E
  · obtain ⟨t, b, u, v, w, hsize, hc, ht⟩ := select_block hq hlt x y z many h
    obtain ⟨s, r, hr⟩ := balance q (2 ^ b) t u v w hc ht
    have hp : 2 ^ (a + 3) = 8 * q :=
      (pow_add (2 : ℕ) a 3).trans (Nat.mul_comm q 8)
    have hb := bound (a + 3) b
    rw [hp] at hb
    have hreg : 8 * q * 2 ^ b ≤ C * ruzsaSzemerediNumberNat n :=
      (hb s r hr).trans (Nat.mul_le_mul_left C
        (ruzsaSzemerediNumberNat_mono (show 3 * (8 * q) ≤ n by omega)))
    calc
      Fintype.card E ≤ 221184 * (q * 2 ^ b) := hsize
      _ = 27648 * (8 * q * 2 ^ b) := by ring
      _ ≤ 27648 * (C * ruzsaSzemerediNumberNat n) := Nat.mul_le_mul_left _ hreg
      _ = 9216 * C * (3 * ruzsaSzemerediNumberNat n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (le_max_right _ _)
  · have hnB : n ≤ C * max n (3 * ruzsaSzemerediNumberNat n) :=
      (le_max_left _ _).trans (Nat.le_mul_of_pos_left _ hC)
    rw [Nat.mul_assoc]
    omega

theorem encode {n : ℕ} {G : SimpleGraph (Fin n)} (z : G.EdgeLabeling (Fin n))
    (proper : ∀ i j : G.edgeSet, i ≠ j → z i = z j → ∀ a ∈ i.val, a ∉ j.val)
    (rainbow : ∀ a b c d : Fin n, a ≠ c → b ≠ d →
      ∀ (ab : G.Adj a b) (_ : G.Adj b c) (cd : G.Adj c d) (_ : G.Adj d a),
        z ⟨s(a,b),ab⟩ ≠ z ⟨s(c,d),cd⟩) :
    ∃ x y : G.edgeSet → Fin n,
      ∀ i j k l, z i = z j → x i = x k → y j = y k → x j = x l → y i = y l →
        i = j ∧ i = k ∧ i = l := by
  classical
  have parts : ∀ i : G.edgeSet, ∃ a b : Fin n, i.val = s(a,b) := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ a b => exact ⟨a, b, rfl⟩
  choose x y rep using parts
  have adj (i : G.edgeSet) : G.Adj (x i) (y i) :=
    show s(x i, y i) ∈ G.edgeSet from by rw [← rep i]; exact i.property
  have eq_edge {i j : G.edgeSet} (hx : x i = x j) (hy : y i = y j) : i = j :=
    Subtype.ext (by rw [rep i, rep j, hx, hy])
  have named (i : G.edgeSet) : (⟨s(x i,y i),adj i⟩ : G.edgeSet) = i :=
    Subtype.ext (rep i).symm
  refine ⟨x, y, ?_⟩
  intro i j k l zij xik yjk xjl yil
  have ij : i = j := by
    by_contra ne
    have dis := proper i j ne zij
    have nx : x i ≠ x j := by
      intro hx
      exact dis (x i) (by rw [rep i]; exact Sym2.mem_mk_left _ _)
        (by rw [rep j, hx]; exact Sym2.mem_mk_left _ _)
    have ny : y i ≠ y j := by
      intro hy
      exact dis (y i) (by rw [rep i]; exact Sym2.mem_mk_right _ _)
        (by rw [rep j, hy]; exact Sym2.mem_mk_right _ _)
    have a : G.Adj (y i) (x j) := by rw [yil, xjl]; exact (adj l).symm
    have b : G.Adj (y j) (x i) := by rw [yjk, xik]; exact (adj k).symm
    exact rainbow _ _ _ _ nx ny (adj i) a (adj j) b (by rw [named i, named j]; exact zij)
  subst j
  exact ⟨rfl, eq_edge xik yjk, eq_edge xjl yil⟩

theorem main : H1 → H2 → H3 → OMA.R_mo_243358_R1.H2 := by
  classical
  intro balance linear gap
  obtain ⟨C, N, hC, bound⟩ := array_bound balance linear gap
  refine ⟨C, N, hC, ?_⟩
  rintro n hn G _ ⟨z, proper, rainbow⟩ _ big
  obtain ⟨x, y, h⟩ := encode z proper rainbow
  have enough : n ≤ Nat.card G.edgeSet := (le_max_left _ _).trans big.le
  obtain ⟨H, hH, hsize⟩ := OMA.R_mo_243358_R1.extremal_witness enough
  refine ⟨H, hH, ?_⟩
  rw [Nat.card_eq_fintype_card (α := G.edgeSet)]
  exact (bound n hn G.edgeSet x y z h).trans (Nat.mul_le_mul_left C hsize)

end OMA.R_mo_243358_R1_H2_R1
