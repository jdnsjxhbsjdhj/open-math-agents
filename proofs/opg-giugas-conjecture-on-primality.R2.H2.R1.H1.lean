-- Credit: @longvvy
import OMAReductions.R_opg_giugas_conjecture_on_primality_R2_H2_R1

namespace GiugaH1Cert

private inductive DTree (α : Type) where
  | nil : DTree α
  | one : α → DTree α
  | bin : DTree α → DTree α → DTree α

private def DTree.all {α : Type} (p : α → Bool) : DTree α → Bool
  | .nil => true
  | .one x => p x
  | .bin l r => l.all p && r.all p

private def DTree.sumFst {α : Type} (f : α → ℕ) : DTree α → ℕ
  | .nil => 0
  | .one x => f x
  | .bin l r => l.sumFst f + r.sumFst f

private inductive BTree where
  | zero : BTree
  | leaf : ℕ → BTree
  | node : BTree → BTree → BTree

private def BTree.left : BTree → BTree
  | .node l _ => l
  | _ => .zero

private def BTree.right : BTree → BTree
  | .node _ r => r
  | _ => .zero

private def BTree.WF : ℕ → BTree → Prop
  | _, .zero => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .node _ _ => False
  | d + 1, .node l r => l.WF d ∧ r.WF d

private def BTree.get : ℕ → ℕ → BTree → ℕ
  | _, _, .zero => 0
  | 0, _, .leaf v => v
  | 0, _, .node _ _ => 0
  | _ + 1, _, .leaf _ => 0
  | d + 1, k, .node l r =>
    match k % 2 with
    | 0 => l.get d (k / 2)
    | _ => r.get d (k / 2)

private def BTree.singleton : ℕ → ℕ → ℕ → BTree
  | 0, _, v => .leaf v
  | d + 1, k, v =>
    match k % 2 with
    | 0 => .node (BTree.singleton d (k / 2) v) .zero
    | _ => .node .zero (BTree.singleton d (k / 2) v)

private def BTree.merge : BTree → BTree → BTree
  | .zero, t => t
  | t, .zero => t
  | .leaf u, .leaf v => .leaf (u + v)
  | .node l1 r1, .node l2 r2 => .node (l1.merge l2) (r1.merge r2)
  | .leaf u, _ => .leaf u
  | .node l r, _ => .node l r

private lemma BTree.wf_zero (d : ℕ) : BTree.zero.WF d := by
  cases d <;> trivial

private lemma BTree.wf_singleton : ∀ (d k v : ℕ), (BTree.singleton d k v).WF d
  | 0, _, _ => trivial
  | d + 1, k, v => by
    unfold BTree.singleton
    cases k % 2 with
    | zero => exact ⟨wf_singleton d (k / 2) v, wf_zero d⟩
    | succ _ => exact ⟨wf_zero d, wf_singleton d (k / 2) v⟩

private lemma BTree.wf_merge : ∀ (d : ℕ) (t1 t2 : BTree), t1.WF d → t2.WF d → (t1.merge t2).WF d
  | _, .zero, _, _, h2 => h2
  | _, .leaf _, .zero, h1, _ => h1
  | _, .node _ _, .zero, h1, _ => h1
  | 0, .leaf _, .leaf _, _, _ => trivial
  | 0, .leaf _, .node _ _, _, h2 => h2.elim
  | 0, .node _ _, .leaf _, h1, _ => h1.elim
  | 0, .node _ _, .node _ _, h1, _ => h1.elim
  | _ + 1, .leaf _, .leaf _, h1, _ => h1.elim
  | _ + 1, .leaf _, .node _ _, h1, _ => h1.elim
  | _ + 1, .node _ _, .leaf _, _, h2 => h2.elim
  | d + 1, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ =>
    ⟨wf_merge d l1 l2 hl1 hl2, wf_merge d r1 r2 hr1 hr2⟩

private lemma BTree.get_merge : ∀ (d j : ℕ) (t1 t2 : BTree), t1.WF d → t2.WF d →
    (t1.merge t2).get d j = t1.get d j + t2.get d j
  | _, _, .zero, _, _, _ => by simp [BTree.merge, BTree.get]
  | _, _, .leaf _, .zero, _, _ => by simp [BTree.merge, BTree.get]
  | _, _, .node _ _, .zero, _, _ => by simp [BTree.merge, BTree.get]
  | 0, _, .leaf _, .leaf _, _, _ => by simp [BTree.merge, BTree.get]
  | 0, _, .leaf _, .node _ _, _, h2 => h2.elim
  | 0, _, .node _ _, .leaf _, h1, _ => h1.elim
  | 0, _, .node _ _, .node _ _, h1, _ => h1.elim
  | _ + 1, _, .leaf _, .leaf _, h1, _ => h1.elim
  | _ + 1, _, .leaf _, .node _ _, h1, _ => h1.elim
  | _ + 1, _, .node _ _, .leaf _, _, h2 => h2.elim
  | d + 1, j, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ => by
    simp only [BTree.merge, BTree.get]
    cases j % 2 with
    | zero => exact get_merge d (j / 2) l1 l2 hl1 hl2
    | succ _ => exact get_merge d (j / 2) r1 r2 hr1 hr2

private lemma mod_two_mul_pow (d n : ℕ) :
    n % (2 ^ (d + 1)) = n % 2 + 2 * ((n / 2) % 2 ^ d) := by
  have h1 : n = n % 2 + 2 * (n / 2) := (Nat.mod_add_div n 2).symm
  have h2 : n / 2 = (n / 2) % 2 ^ d + 2 ^ d * ((n / 2) / 2 ^ d) :=
    (Nat.mod_add_div (n / 2) (2 ^ d)).symm
  have h3 : n = (n % 2 + 2 * ((n / 2) % 2 ^ d)) + 2 ^ (d + 1) * ((n / 2) / 2 ^ d) := by
    rw [pow_succ']
    linarith
  have hlt : n % 2 + 2 * ((n / 2) % 2 ^ d) < 2 ^ (d + 1) := by
    have ha : n % 2 < 2 := Nat.mod_lt n (by omega)
    have hb : (n / 2) % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
    rw [pow_succ']
    omega
  conv_lhs => rw [h3]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma mod_pow_succ_eq_iff (d j k : ℕ) :
    j % 2 ^ (d + 1) = k % 2 ^ (d + 1) ↔ (j % 2 = k % 2 ∧ (j / 2) % 2 ^ d = (k / 2) % 2 ^ d) := by
  rw [mod_two_mul_pow d j, mod_two_mul_pow d k]
  have hj : j % 2 < 2 := Nat.mod_lt j (by omega)
  have hk : k % 2 < 2 := Nat.mod_lt k (by omega)
  omega

private lemma BTree.get_singleton : ∀ (d k v j : ℕ),
    (BTree.singleton d k v).get d j = if j % 2 ^ d = k % 2 ^ d then v else 0
  | 0, k, v, j => by simp [BTree.singleton, BTree.get, Nat.mod_one]
  | d + 1, k, v, j => by
    unfold BTree.singleton
    have hklt : k % 2 < 2 := Nat.mod_lt k (by omega)
    have hjlt : j % 2 < 2 := Nat.mod_lt j (by omega)
    cases hk : k % 2 with
    | zero =>
      cases hj : j % 2 with
      | zero =>
        simp only [BTree.get, hj, mod_pow_succ_eq_iff, hk, true_and, get_singleton d (k / 2) v (j / 2)]
      | succ m =>
        simp only [BTree.get, hj, mod_pow_succ_eq_iff, hk, Nat.succ_ne_zero, false_and, ↓reduceIte]
    | succ m =>
      cases hj : j % 2 with
      | zero =>
        simp only [BTree.get, hj, mod_pow_succ_eq_iff, hk, Nat.zero_ne_add_one, false_and, ↓reduceIte]
      | succ r =>
        have hmr : m = r := by omega
        subst hmr
        simp only [BTree.get, hj, mod_pow_succ_eq_iff, hk, true_and, get_singleton d (k / 2) v (j / 2)]

private def DTree.toBTree {α : Type} (single : α → BTree) : DTree α → BTree
  | .nil => .zero
  | .one x => single x
  | .bin l r => (l.toBTree single).merge (r.toBTree single)

private def singleEdge (e : ℕ × ℕ × ℕ) : BTree :=
  (BTree.singleton 14 (e.2.1 / 2) e.1).merge (BTree.singleton 14 (e.2.2 / 2) e.1)

private def singleTri (e : ℕ × ℕ × ℕ × ℕ) : BTree :=
  ((BTree.singleton 14 (e.2.1 / 2) e.1).merge (BTree.singleton 14 (e.2.2.1 / 2) e.1)).merge
    (BTree.singleton 14 (e.2.2.2 / 2) e.1)

private def edgeOk (e : ℕ × ℕ × ℕ) : Bool :=
  Nat.blt e.2.1 e.2.2 && Nat.beq (e.2.1 % 2) 1 && Nat.beq (e.2.2 % 2) 1 &&
  Nat.blt e.2.2 25013 && Nat.beq ((e.2.2 - 1) % e.2.1) 0

private def triOk (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  Nat.blt e.2.1 e.2.2.1 && Nat.blt e.2.2.1 e.2.2.2 &&
  Nat.beq (e.2.1 % 2) 1 && Nat.beq (e.2.2.1 % 2) 1 && Nat.beq (e.2.2.2 % 2) 1 &&
  Nat.blt e.2.2.2 25013 &&
  Nat.beq ((e.2.2.1 - 1) % e.2.1) 0 && Nat.beq ((e.2.2.2 - 1) % e.2.1) 0 &&
  Nat.beq ((e.2.2.2 - 1) % e.2.2.1) 0

private def isCand (q : ℕ) : Bool :=
  (Nat.beq (q % 3) 0 == false || Nat.beq q 3) &&
  (Nat.beq (q % 5) 0 == false || Nat.beq q 5) &&
  (Nat.beq (q % 7) 0 == false || Nat.beq q 7) &&
  (Nat.beq (q % 11) 0 == false || Nat.beq q 11) &&
  (Nat.beq (q % 13) 0 == false || Nat.beq q 13) &&
  (Nat.beq (q % 17) 0 == false || Nat.beq q 17) &&
  (Nat.beq (q % 19) 0 == false || Nat.beq q 19) &&
  (Nat.beq (q % 23) 0 == false || Nat.beq q 23) &&
  (Nat.beq (q % 29) 0 == false || Nat.beq q 29) &&
  (Nat.beq (q % 31) 0 == false || Nat.beq q 31) &&
  (Nat.beq (q % 37) 0 == false || Nat.beq q 37) &&
  (Nat.beq (q % 41) 0 == false || Nat.beq q 41) &&
  (Nat.beq (q % 43) 0 == false || Nat.beq q 43) &&
  (Nat.beq (q % 47) 0 == false || Nat.beq q 47) &&
  (Nat.beq (q % 53) 0 == false || Nat.beq q 53) &&
  (Nat.beq (q % 59) 0 == false || Nat.beq q 59) &&
  (Nat.beq (q % 61) 0 == false || Nat.beq q 61) &&
  (Nat.beq (q % 67) 0 == false || Nat.beq q 67) &&
  (Nat.beq (q % 71) 0 == false || Nat.beq q 71) &&
  (Nat.beq (q % 73) 0 == false || Nat.beq q 73) &&
  (Nat.beq (q % 79) 0 == false || Nat.beq q 79) &&
  (Nat.beq (q % 83) 0 == false || Nat.beq q 83) &&
  (Nat.beq (q % 89) 0 == false || Nat.beq q 89) &&
  (Nat.beq (q % 97) 0 == false || Nat.beq q 97) &&
  (Nat.beq (q % 101) 0 == false || Nat.beq q 101) &&
  (Nat.beq (q % 103) 0 == false || Nat.beq q 103) &&
  (Nat.beq (q % 107) 0 == false || Nat.beq q 107) &&
  (Nat.beq (q % 109) 0 == false || Nat.beq q 109) &&
  (Nat.beq (q % 113) 0 == false || Nat.beq q 113) &&
  (Nat.beq (q % 127) 0 == false || Nat.beq q 127) &&
  (Nat.beq (q % 131) 0 == false || Nat.beq q 131) &&
  (Nat.beq (q % 137) 0 == false || Nat.beq q 137) &&
  (Nat.beq (q % 139) 0 == false || Nat.beq q 139) &&
  (Nat.beq (q % 149) 0 == false || Nat.beq q 149) &&
  (Nat.beq (q % 151) 0 == false || Nat.beq q 151) &&
  (Nat.beq (q % 157) 0 == false || Nat.beq q 157)

private lemma prime_mod_or_eq {q p : ℕ} (hq : q.Prime) (hp : 1 < p) :
    (Nat.beq (q % p) 0 == false || Nat.beq q p) = true := by
  by_cases hmod : q % p = 0
  · rcases hq.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
    · omega
    · simp [hself]
  · have hb : Nat.beq (q % p) 0 = false := by
      cases h : Nat.beq (q % p) 0
      · rfl
      · exact (hmod (Nat.beq_eq.mp h)).elim
    simp [hb]

private lemma isCand_of_prime {q : ℕ} (hq : q.Prime) : isCand q = true := by
  unfold isCand
  simp only [Bool.and_eq_true]
  refine ⟨?_, prime_mod_or_eq hq (by omega)⟩
  repeat (refine ⟨?_, prime_mod_or_eq hq (by omega)⟩)
  exact prime_mod_or_eq hq (by omega)

private def req (q : ℕ) : ℕ := (20 * (25013 - q) + q - 1) / q

private def uTermWith (v k : ℕ) : ℕ :=
  let q := 2 * k + 1
  match Nat.ble 3 q && Nat.blt q 25013 && isCand q with
  | true => req q - v
  | false => 0

private def sumUTree : ℕ → ℕ → ℕ → BTree → ℕ
  | 0, k, _, .zero => uTermWith 0 k
  | 0, k, _, .leaf v => uTermWith v k
  | 0, k, _, .node _ _ => uTermWith 0 k
  | d + 1, k, step, .zero =>
    sumUTree d k (2 * step) .zero + sumUTree d (k + step) (2 * step) .zero
  | d + 1, k, step, .leaf _ =>
    sumUTree d k (2 * step) .zero + sumUTree d (k + step) (2 * step) .zero
  | d + 1, k, step, .node l r =>
    sumUTree d k (2 * step) l + sumUTree d (k + step) (2 * step) r

private lemma sumUTree_succ (d k step : ℕ) (t : BTree) :
    sumUTree (d + 1) k step t =
      sumUTree d k (2 * step) t.left + sumUTree d (k + step) (2 * step) t.right := by
  cases t <;> rfl

private lemma sum_range_two_mul (n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i =
      (∑ j ∈ Finset.range n, f (2 * j)) + ∑ j ∈ Finset.range n, f (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, Finset.sum_range_succ]
    omega

private lemma sumUTree_eq : ∀ (d k step : ℕ) (t : BTree), t.WF d →
    sumUTree d k step t =
      ∑ i ∈ Finset.range (2 ^ d), uTermWith (t.get d i) (k + i * step)
  | 0, k, step, .zero, _ => by simp [sumUTree, BTree.get]
  | 0, k, step, .leaf v, _ => by simp [sumUTree, BTree.get]
  | 0, _, _, .node _ _, h => h.elim
  | d + 1, k, step, .zero, _ => by
    unfold sumUTree
    rw [sumUTree_eq d k (2 * step) .zero (BTree.wf_zero d),
        sumUTree_eq d (k + step) (2 * step) .zero (BTree.wf_zero d),
        pow_succ', sum_range_two_mul]
    congr 1
    · apply Finset.sum_congr rfl; intro j _
      simp only [BTree.get]; congr 1; ring
    · apply Finset.sum_congr rfl; intro j _
      simp only [BTree.get]; congr 1; ring
  | d + 1, _, _, .leaf _, h => h.elim
  | d + 1, k, step, .node l r, ⟨hl, hr⟩ => by
    unfold sumUTree
    rw [sumUTree_eq d k (2 * step) l hl,
        sumUTree_eq d (k + step) (2 * step) r hr,
        pow_succ', sum_range_two_mul]
    congr 1
    · apply Finset.sum_congr rfl; intro j _
      have he : (2 * j) % 2 = 0 := by omega
      have hd : (2 * j) / 2 = j := by omega
      simp only [BTree.get, he, hd]; congr 1; ring
    · apply Finset.sum_congr rfl; intro j _
      have ho : (2 * j + 1) % 2 = 1 := by omega
      have hd : (2 * j + 1) / 2 = j := by omega
      simp only [BTree.get, ho, hd]; congr 1; ring

private lemma sum_get_singleEdge {S : Finset ℕ}
    (hS_odd : ∀ q ∈ S, q % 2 = 1 ∧ q < 25013)
    (hS_ind : ∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1)
    {e : ℕ × ℕ × ℕ} (he : edgeOk e = true) :
    (singleEdge e).WF 14 ∧ ∑ q ∈ S, (singleEdge e).get 14 (q / 2) ≤ e.1 := by
  rcases e with ⟨w, a, b⟩
  simp only [edgeOk, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at he
  rcases he with ⟨⟨⟨⟨hab, ha_odd⟩, hb_odd⟩, hb_lt⟩, hdvd_mod⟩
  have hwf1 := BTree.wf_singleton 14 (a / 2) w
  have hwf2 := BTree.wf_singleton 14 (b / 2) w
  refine ⟨BTree.wf_merge 14 _ _ hwf1 hwf2, ?_⟩
  have hget : ∀ q ∈ S, (singleEdge (w, a, b)).get 14 (q / 2) =
      (if q = a then w else 0) + (if q = b then w else 0) := by
    intro q hq
    obtain ⟨hq_odd, hq_lt⟩ := hS_odd q hq
    have h1 : (q / 2) % 2 ^ 14 = (a / 2) % 2 ^ 14 ↔ q = a := by omega
    have h2 : (q / 2) % 2 ^ 14 = (b / 2) % 2 ^ 14 ↔ q = b := by omega
    dsimp only [singleEdge]
    rw [BTree.get_merge 14 (q / 2) _ _ hwf1 hwf2, BTree.get_singleton, BTree.get_singleton]
    simp only [h1, h2]
  rw [Finset.sum_congr rfl hget, Finset.sum_add_distrib]
  have hsum_ite : ∀ x : ℕ, ∑ q ∈ S, (if q = x then w else 0) = if x ∈ S then w else 0 := by
    intro x
    by_cases hx : x ∈ S
    · rw [if_pos hx, Finset.sum_eq_single x]
      · simp
      · intro y _ hne; simp [hne]
      · intro hnot; exact (hnot hx).elim
    · rw [if_neg hx]
      exact Finset.sum_eq_zero fun y hy => if_neg (fun heq => hx (by rw [← heq]; exact hy))
  rw [hsum_ite a, hsum_ite b]
  have hnotboth : ¬ (a ∈ S ∧ b ∈ S) := fun ⟨haS, hbS⟩ =>
    hS_ind a haS b hbS (Nat.dvd_of_mod_eq_zero hdvd_mod)
  by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
  · exact (hnotboth ⟨haS, hbS⟩).elim
  · simp [haS, hbS]
  · simp [haS, hbS]
  · simp [haS, hbS]

private lemma sum_get_singleTri {S : Finset ℕ}
    (hS_odd : ∀ q ∈ S, q % 2 = 1 ∧ q < 25013)
    (hS_ind : ∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1)
    {e : ℕ × ℕ × ℕ × ℕ} (he : triOk e = true) :
    (singleTri e).WF 14 ∧ ∑ q ∈ S, (singleTri e).get 14 (q / 2) ≤ e.1 := by
  rcases e with ⟨w, a, b, c⟩
  simp only [triOk, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at he
  rcases he with ⟨⟨⟨⟨⟨⟨⟨⟨hab, hbc⟩, ha_odd⟩, hb_odd⟩, hc_odd⟩, hc_lt⟩, hab_m⟩, hac_m⟩, hbc_m⟩
  have hwf1 := BTree.wf_singleton 14 (a / 2) w
  have hwf2 := BTree.wf_singleton 14 (b / 2) w
  have hwf3 := BTree.wf_singleton 14 (c / 2) w
  have hwf12 := BTree.wf_merge 14 _ _ hwf1 hwf2
  refine ⟨BTree.wf_merge 14 _ _ hwf12 hwf3, ?_⟩
  have hget : ∀ q ∈ S, (singleTri (w, a, b, c)).get 14 (q / 2) =
      (if q = a then w else 0) + (if q = b then w else 0) + (if q = c then w else 0) := by
    intro q hq
    obtain ⟨hq_odd, hq_lt⟩ := hS_odd q hq
    have h1 : (q / 2) % 2 ^ 14 = (a / 2) % 2 ^ 14 ↔ q = a := by omega
    have h2 : (q / 2) % 2 ^ 14 = (b / 2) % 2 ^ 14 ↔ q = b := by omega
    have h3 : (q / 2) % 2 ^ 14 = (c / 2) % 2 ^ 14 ↔ q = c := by omega
    dsimp only [singleTri]
    rw [BTree.get_merge 14 (q / 2) _ _ hwf12 hwf3, BTree.get_merge 14 (q / 2) _ _ hwf1 hwf2,
        BTree.get_singleton, BTree.get_singleton, BTree.get_singleton]
    simp only [h1, h2, h3]
  rw [Finset.sum_congr rfl hget, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum_ite : ∀ x : ℕ, ∑ q ∈ S, (if q = x then w else 0) = if x ∈ S then w else 0 := by
    intro x
    by_cases hx : x ∈ S
    · rw [if_pos hx, Finset.sum_eq_single x]
      · simp
      · intro y _ hne; simp [hne]
      · intro hnot; exact (hnot hx).elim
    · rw [if_neg hx]
      exact Finset.sum_eq_zero fun y hy => if_neg (fun heq => hx (by rw [← heq]; exact hy))
  rw [hsum_ite a, hsum_ite b, hsum_ite c]
  have hnab : ¬ (a ∈ S ∧ b ∈ S) := fun ⟨haS, hbS⟩ => hS_ind a haS b hbS (Nat.dvd_of_mod_eq_zero hab_m)
  have hnac : ¬ (a ∈ S ∧ c ∈ S) := fun ⟨haS, hcS⟩ => hS_ind a haS c hcS (Nat.dvd_of_mod_eq_zero hac_m)
  have hnbc : ¬ (b ∈ S ∧ c ∈ S) := fun ⟨hbS, hcS⟩ => hS_ind b hbS c hcS (Nat.dvd_of_mod_eq_zero hbc_m)
  by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;> by_cases hcS : c ∈ S
  · exact (hnab ⟨haS, hbS⟩).elim
  · exact (hnab ⟨haS, hbS⟩).elim
  · exact (hnac ⟨haS, hcS⟩).elim
  · simp [haS, hbS, hcS]
  · exact (hnbc ⟨hbS, hcS⟩).elim
  · simp [haS, hbS, hcS]
  · simp [haS, hbS, hcS]
  · simp [haS, hbS, hcS]

private lemma sum_get_toBTree {α : Type} {S : Finset ℕ}
    (single : α → BTree) (ok : α → Bool) (wt : α → ℕ)
    (hsingle : ∀ x, ok x = true → (single x).WF 14 ∧ ∑ q ∈ S, (single x).get 14 (q / 2) ≤ wt x) :
    ∀ (d : DTree α), d.all ok = true →
      (d.toBTree single).WF 14 ∧ ∑ q ∈ S, (d.toBTree single).get 14 (q / 2) ≤ d.sumFst wt
  | .nil, _ => ⟨BTree.wf_zero 14, by simp [DTree.toBTree, DTree.sumFst, BTree.get]⟩
  | .one x, hok => hsingle x hok
  | .bin l r, hok => by
    simp only [DTree.all, Bool.and_eq_true] at hok
    obtain ⟨hwf1, hle1⟩ := sum_get_toBTree single ok wt hsingle l hok.1
    obtain ⟨hwf2, hle2⟩ := sum_get_toBTree single ok wt hsingle r hok.2
    refine ⟨BTree.wf_merge 14 _ _ hwf1 hwf2, ?_⟩
    simp only [DTree.toBTree, DTree.sumFst]
    have hsum : ∑ q ∈ S, ((l.toBTree single).merge (r.toBTree single)).get 14 (q / 2) =
        (∑ q ∈ S, (l.toBTree single).get 14 (q / 2)) + ∑ q ∈ S, (r.toBTree single).get 14 (q / 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => BTree.get_merge 14 (q / 2) _ _ hwf1 hwf2
    omega

private lemma sum_get_merge_le {S : Finset ℕ} {t1 t2 : BTree} {b1 b2 : ℕ}
    (h1 : t1.WF 14 ∧ ∑ q ∈ S, t1.get 14 (q / 2) ≤ b1)
    (h2 : t2.WF 14 ∧ ∑ q ∈ S, t2.get 14 (q / 2) ≤ b2) :
    (t1.merge t2).WF 14 ∧ ∑ q ∈ S, (t1.merge t2).get 14 (q / 2) ≤ b1 + b2 := by
  refine ⟨BTree.wf_merge 14 _ _ h1.1 h2.1, ?_⟩
  have hsum : ∑ q ∈ S, (t1.merge t2).get 14 (q / 2) =
      (∑ q ∈ S, t1.get 14 (q / 2)) + ∑ q ∈ S, t2.get 14 (q / 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => BTree.get_merge 14 (q / 2) _ _ h1.1 h2.1
  omega

private def edges0 : DTree (ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.bin (.one (1451,3,199)) (.one (1349,3,283))) (.bin (.one (1283,3,349)) (.one (971,3,397)))) (.bin (.bin (.one (933,3,433)) (.one (652,3,487))) (.bin (.one (765,3,523)) (.one (520,3,577))))) (.bin (.bin (.bin (.one (581,3,619)) (.one (385,3,727))) (.bin (.one (493,3,739)) (.one (589,3,769)))) (.bin (.bin (.one (527,3,787)) (.one (408,3,853))) (.bin (.one (375,3,997)) (.bin (.one (328,3,1129)) (.one (414,3,1153))))))) (.bin (.bin (.bin (.bin (.one (378,3,1213)) (.one (339,3,1279))) (.bin (.one (285,3,1297)) (.one (300,3,1459)))) (.bin (.bin (.one (214,3,1567)) (.one (237,3,1693))) (.bin (.one (264,3,1759)) (.bin (.one (241,3,1867)) (.one (220,3,2083)))))) (.bin (.bin (.bin (.one (219,3,2089)) (.one (217,3,2113))) (.bin (.one (147,3,2293)) (.one (183,3,2467)))) (.bin (.bin (.one (177,3,2539)) (.one (176,3,2557))) (.bin (.one (161,3,2593)) (.bin (.one (168,3,2659)) (.one (132,3,2677)))))))) (.bin (.bin (.bin (.bin (.bin (.one (165,3,2707)) (.one (138,3,2713))) (.bin (.one (125,3,2767)) (.one (134,3,2803)))) (.bin (.bin (.one (151,3,2917)) (.one (128,3,2953))) (.bin (.one (128,3,3373)) (.one (104,3,3457))))) (.bin (.bin (.bin (.one (107,3,3499)) (.one (122,3,3517))) (.bin (.one (103,3,3637)) (.one (114,3,3733)))) (.bin (.bin (.one (110,3,3847)) (.one (109,3,3889))) (.bin (.one (100,3,4177)) (.bin (.one (92,3,4483)) (.one (91,3,4513))))))) (.bin (.bin (.bin (.bin (.one (83,3,4519)) (.one (88,3,4639))) (.bin (.one (85,3,4783)) (.one (84,3,4813)))) (.bin (.bin (.one (82,3,4909)) (.one (81,3,4933))) (.bin (.one (79,3,5059)) (.bin (.one (79,3,5077)) (.one (78,3,5113)))))) (.bin (.bin (.bin (.one (69,3,5443)) (.one (68,3,5527))) (.bin (.one (67,3,5569)) (.one (69,3,5623)))) (.bin (.bin (.one (67,3,5737)) (.one (66,3,5827))) (.bin (.one (62,3,6079)) (.bin (.one (60,3,6247)) (.one (59,3,6367))))))))) (.bin (.bin (.bin (.bin (.bin (.bin (.one (56,3,6547)) (.one (56,3,6577))) (.bin (.one (37,3,6607)) (.one (52,3,6907)))) (.bin (.bin (.one (51,3,7027)) (.one (49,3,7219))) (.bin (.one (48,3,7369)) (.one (47,3,7459))))) (.bin (.bin (.bin (.one (44,3,7873)) (.one (43,3,7927))) (.bin (.one (43,3,7963)) (.one (42,3,8017)))) (.bin (.bin (.one (41,3,8167)) (.one (41,3,8179))) (.bin (.one (40,3,8329)) (.bin (.one (40,3,8353)) (.one (37,3,8707))))))) (.bin (.bin (.bin (.bin (.one (37,3,8839)) (.one (35,3,9067))) (.bin (.one (34,3,9187)) (.one (34,3,9277)))) (.bin (.bin (.one (33,3,9397)) (.one (33,3,9433))) (.bin (.one (32,3,9697)) (.bin (.one (31,3,9817)) (.one (30,3,10093)))))) (.bin (.bin (.bin (.one (29,3,10177)) (.one (28,3,10369))) (.bin (.one (27,3,10597)) (.one (27,3,10663)))) (.bin (.bin (.one (26,3,10867)) (.one (26,3,10909))) (.bin (.one (26,3,10957)) (.bin (.one (26,3,10987)) (.one (26,3,10993)))))))) (.bin (.bin (.bin (.bin (.bin (.one (25,3,11197)) (.one (25,3,11239))) (.bin (.one (24,3,11437)) (.one (23,3,11503)))) (.bin (.bin (.one (23,3,11587)) (.one (22,3,11839))) (.bin (.one (22,3,11953)) (.bin (.one (22,3,12043)) (.one (22,3,12049)))))) (.bin (.bin (.bin (.one (21,3,12157)) (.one (21,3,12289))) (.bin (.one (20,3,12373)) (.one (20,3,12613)))) (.bin (.bin (.one (20,3,12619)) (.one (19,3,12907))) (.bin (.one (18,3,13327)) (.bin (.one (17,3,13477)) (.one (17,3,13597))))))) (.bin (.bin (.bin (.bin (.one (17,3,13627)) (.one (15,3,14149))) (.bin (.one (15,3,14347)) (.one (15,3,14437)))) (.bin (.bin (.one (14,3,14713)) (.one (14,3,14779))) (.bin (.one (14,3,14797)) (.bin (.one (14,3,14887)) (.one (14,3,14929)))))) (.bin (.bin (.bin (.one (549,5,431)) (.one (397,5,941))) (.bin (.one (364,5,1031)) (.one (292,5,1381)))) (.bin (.bin (.one (247,5,1451)) (.one (197,5,1481))) (.bin (.one (279,5,1571)) (.bin (.one (137,5,1601)) (.one (289,5,1621)))))))))

private def edges1 : DTree (ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.bin (.one (271,5,1721)) (.one (267,5,1741))) (.bin (.one (255,5,1801)) (.one (177,5,1901)))) (.bin (.bin (.one (91,5,2351)) (.one (191,5,2371))) (.bin (.one (167,5,2671)) (.one (88,5,2741))))) (.bin (.bin (.bin (.one (156,5,2801)) (.one (147,5,3001))) (.bin (.one (131,5,3181)) (.one (128,5,3371)))) (.bin (.bin (.one (123,5,3391)) (.one (118,5,3541))) (.bin (.one (120,5,3581)) (.bin (.one (114,5,3671)) (.one (64,5,3761))))))) (.bin (.bin (.bin (.bin (.one (104,5,4001)) (.one (103,5,4051))) (.bin (.one (102,5,4091)) (.one (102,5,4111)))) (.bin (.bin (.one (98,5,4231)) (.one (98,5,4241))) (.bin (.one (57,5,4391)) (.bin (.one (92,5,4451)) (.one (86,5,4721)))))) (.bin (.bin (.bin (.one (84,5,4801)) (.one (83,5,4861))) (.bin (.one (80,5,5011)) (.one (54,5,5081)))) (.bin (.bin (.one (73,5,5351)) (.one (73,5,5381))) (.bin (.one (71,5,5471)) (.bin (.one (69,5,5641)) (.one (69,5,5651)))))))) (.bin (.bin (.bin (.bin (.bin (.one (66,5,5801)) (.one (65,5,5861))) (.bin (.one (41,5,6131)) (.one (61,5,6211)))) (.bin (.bin (.one (59,5,6361)) (.one (58,5,6421))) (.bin (.one (58,5,6451)) (.one (57,5,6481))))) (.bin (.bin (.bin (.one (55,5,6691)) (.one (55,5,6701))) (.bin (.one (54,5,6781)) (.one (53,5,6871)))) (.bin (.bin (.one (52,5,6961)) (.one (51,5,7001))) (.bin (.one (48,5,7331)) (.bin (.one (47,5,7451)) (.one (46,5,7621))))))) (.bin (.bin (.bin (.bin (.one (45,5,7681)) (.one (45,5,7741))) (.bin (.one (32,5,7901)) (.one (43,5,7951)))) (.bin (.bin (.one (42,5,8011)) (.one (42,5,8101))) (.bin (.one (41,5,8221)) (.bin (.one (40,5,8291)) (.one (39,5,8461)))))) (.bin (.bin (.bin (.one (38,5,8641)) (.one (37,5,8831))) (.bin (.one (36,5,8861)) (.one (36,5,8941)))) (.bin (.bin (.one (28,5,8951)) (.one (36,5,9001))) (.bin (.one (35,5,9041)) (.bin (.one (35,5,9161)) (.one (34,5,9281))))))))) (.bin (.bin (.bin (.bin (.bin (.bin (.one (34,5,9311)) (.one (34,5,9341))) (.bin (.one (27,5,9371)) (.one (33,5,9391)))) (.bin (.bin (.one (33,5,9491)) (.one (32,5,9601))) (.bin (.one (32,5,9631)) (.one (31,5,9721))))) (.bin (.bin (.bin (.one (31,5,9851)) (.one (25,5,10091))) (.bin (.one (29,5,10111)) (.one (29,5,10301)))) (.bin (.bin (.one (28,5,10321)) (.one (24,5,10331))) (.bin (.one (28,5,10391)) (.bin (.one (27,5,10601)) (.one (27,5,10631))))))) (.bin (.bin (.bin (.bin (.one (23,5,10691)) (.one (26,5,10771))) (.bin (.one (22,5,11171)) (.one (24,5,11251)))) (.bin (.bin (.one (24,5,11411)) (.one (23,5,11621))) (.bin (.one (23,5,11681)) (.bin (.one (21,5,11801)) (.one (22,5,11821)))))) (.bin (.bin (.bin (.one (21,5,11831)) (.one (22,5,11981))) (.bin (.one (21,5,12161)) (.one (21,5,12251)))) (.bin (.bin (.one (21,5,12281)) (.one (20,5,12421))) (.bin (.one (20,5,12491)) (.bin (.one (20,5,12611)) (.one (20,5,12641)))))))) (.bin (.bin (.bin (.bin (.bin (.one (19,5,12721)) (.one (19,5,12841))) (.bin (.one (19,5,12941)) (.one (18,5,13001)))) (.bin (.bin (.one (18,5,13171)) (.one (18,5,13291))) (.bin (.one (17,5,13381)) (.bin (.one (17,5,13411)) (.one (17,5,13451)))))) (.bin (.bin (.bin (.one (17,5,13691)) (.one (16,5,13711))) (.bin (.one (16,5,13721)) (.one (16,5,13901)))) (.bin (.bin (.one (16,5,13921)) (.one (16,5,14011))) (.bin (.one (15,5,14221)) (.bin (.one (15,5,14321)) (.one (15,5,14341))))))) (.bin (.bin (.bin (.bin (.one (15,5,14401)) (.one (14,5,14561))) (.bin (.one (14,5,14831)) (.one (14,5,14891)))) (.bin (.bin (.one (2553,7,71)) (.one (2218,7,197))) (.bin (.one (709,7,617)) (.bin (.one (395,7,743)) (.one (410,7,1163)))))) (.bin (.bin (.bin (.one (334,7,1373)) (.one (160,7,1499))) (.bin (.one (268,7,1709)) (.one (233,7,1877)))) (.bin (.bin (.one (126,7,2003)) (.one (220,7,2087))) (.bin (.one (108,7,2129)) (.bin (.one (206,7,2213)) (.one (198,7,2297)))))))))

private def edges2 : DTree (ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.bin (.one (100,7,2339)) (.one (94,7,2549))) (.bin (.one (173,7,2591)) (.one (170,7,2633)))) (.bin (.bin (.one (150,7,2927)) (.one (83,7,2969))) (.bin (.one (139,7,3137)) (.one (135,7,3221))))) (.bin (.bin (.bin (.one (129,7,3347)) (.one (74,7,3389))) (.bin (.one (113,7,3767)) (.one (62,7,4019)))) (.bin (.bin (.one (98,7,4229)) (.one (94,7,4397))) (.bin (.one (56,7,4481)) (.bin (.one (88,7,4649)) (.one (87,7,4691))))))) (.bin (.bin (.bin (.bin (.one (53,7,4733)) (.one (77,7,5153))) (.bin (.one (70,7,5531)) (.one (68,7,5657)))) (.bin (.bin (.one (67,7,5783)) (.one (65,7,5867))) (.bin (.one (61,7,6203)) (.bin (.one (38,7,6581)) (.one (54,7,6791)))))) (.bin (.bin (.bin (.one (53,7,6833)) (.one (52,7,6917))) (.bin (.one (35,7,7211)) (.one (49,7,7253)))) (.bin (.bin (.one (46,7,7547)) (.one (46,7,7589))) (.bin (.one (45,7,7673)) (.bin (.one (44,7,7757)) (.one (32,7,7841)))))))) (.bin (.bin (.bin (.bin (.bin (.one (42,7,8009)) (.one (40,7,8387))) (.bin (.one (29,7,8513)) (.one (38,7,8597)))) (.bin (.bin (.one (37,7,8849)) (.one (28,7,9059))) (.bin (.one (26,7,9479)) (.one (31,7,9857))))) (.bin (.bin (.bin (.one (30,7,10067)) (.one (29,7,10193))) (.bin (.one (28,7,10487)) (.one (24,7,10529)))) (.bin (.bin (.one (27,7,10739)) (.one (25,7,11159))) (.bin (.one (24,7,11243)) (.bin (.one (20,7,12503)) (.one (18,7,13217))))))) (.bin (.bin (.bin (.bin (.one (17,7,13469)) (.one (17,7,13553))) (.bin (.one (17,7,13679)) (.one (16,7,14057)))) (.bin (.bin (.one (14,7,14771)) (.one (14,7,14813))) (.bin (.one (14,7,14897)) (.bin (.one (1347,11,353)) (.one (290,11,683)))))) (.bin (.bin (.bin (.one (367,11,947)) (.one (372,11,1277))) (.bin (.one (192,11,1409)) (.one (221,11,1453)))) (.bin (.bin (.one (259,11,1607)) (.one (257,11,1783))) (.bin (.one (111,11,2069)) (.bin (.one (210,11,2179)) (.one (201,11,2267))))))))) (.bin (.bin (.bin (.bin (.bin (.bin (.one (179,11,2333)) (.one (190,11,2377))) (.bin (.one (104,11,2399)) (.one (168,11,2663)))) (.bin (.bin (.one (163,11,2729)) (.one (138,11,3169))) (.bin (.one (131,11,3323)) (.one (95,11,4357))))) (.bin (.bin (.bin (.one (88,11,4643)) (.one (81,11,4973))) (.bin (.one (50,11,5039)) (.one (47,11,5303)))) (.bin (.bin (.one (74,11,5347)) (.one (72,11,5413))) (.bin (.one (71,11,5479)) (.bin (.one (65,11,5743)) (.one (63,11,6029))))))) (.bin (.bin (.bin (.bin (.one (59,11,6337)) (.one (51,11,6997))) (.bin (.one (51,11,7019)) (.one (50,11,7129)))) (.bin (.bin (.one (34,11,7349)) (.one (30,11,8273))) (.bin (.one (39,11,8537)) (.bin (.one (38,11,8647)) (.one (37,11,8713)))))) (.bin (.bin (.bin (.one (36,11,8999)) (.one (35,11,9043))) (.bin (.one (30,11,9923)) (.one (25,11,11177)))) (.bin (.bin (.one (23,11,11617)) (.one (22,11,11903))) (.bin (.one (20,11,12409)) (.bin (.one (20,11,12497)) (.one (19,11,12893)))))))) (.bin (.bin (.bin (.bin (.bin (.one (17,11,13487)) (.one (16,11,13883))) (.bin (.one (924,13,521)) (.one (763,13,599)))) (.bin (.bin (.one (635,13,677)) (.one (224,13,1223))) (.bin (.one (365,13,1301)) (.bin (.one (258,13,1613)) (.one (226,13,1847)))))) (.bin (.bin (.bin (.one (190,13,2081)) (.one (204,13,2237))) (.bin (.one (105,13,2393)) (.one (85,13,2939)))) (.bin (.bin (.one (128,13,3251)) (.one (75,13,3329))) (.bin (.one (115,13,3719)) (.bin (.one (110,13,3797)) (.one (82,13,4889))))))) (.bin (.bin (.bin (.bin (.one (81,13,4967)) (.one (69,13,5591))) (.bin (.one (64,13,5981)) (.one (39,13,6449)))) (.bin (.bin (.one (37,13,6761)) (.one (49,13,7229))) (.bin (.one (48,13,7307)) (.bin (.one (33,13,7541)) (.one (44,13,7853)))))) (.bin (.bin (.bin (.one (42,13,8087)) (.one (36,13,8867))) (.bin (.one (34,13,9257)) (.one (33,13,9413)))) (.bin (.bin (.one (31,13,9803)) (.one (28,13,10427))) (.bin (.one (26,13,10973)) (.bin (.one (23,13,11597)) (.one (21,13,11909)))))))))

private def edges3 : DTree (ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.bin (.one (22,13,11987)) (.one (21,13,12143))) (.bin (.one (19,13,12689)) (.one (18,13,13313)))) (.bin (.bin (.one (16,13,13859)) (.one (15,13,14249))) (.bin (.one (15,13,14327)) (.one (1596,17,307))))) (.bin (.bin (.bin (.one (1072,17,443)) (.one (796,17,613))) (.bin (.one (753,17,647)) (.one (524,17,919)))) (.bin (.bin (.one (505,17,953)) (.one (413,17,1021))) (.bin (.one (334,17,1123)) (.bin (.one (377,17,1259)) (.one (283,17,1327))))))) (.bin (.bin (.bin (.bin (.one (322,17,1361)) (.one (263,17,1429))) (.bin (.one (307,17,1531)) (.one (261,17,1667)))) (.bin (.bin (.one (234,17,1871)) (.one (127,17,1973))) (.bin (.one (175,17,2143)) (.bin (.one (178,17,2347)) (.one (190,17,2381)))))) (.bin (.bin (.bin (.one (176,17,2551)) (.one (166,17,2687))) (.bin (.one (159,17,2789)) (.one (155,17,2857)))) (.bin (.bin (.one (143,17,3061)) (.one (119,17,3163))) (.bin (.one (76,17,3299)) (.bin (.one (108,17,3469)) (.one (120,17,3571)))))))) (.bin (.bin (.bin (.bin (.bin (.one (116,17,3673)) (.one (109,17,3877))) (.bin (.one (76,17,3911)) (.one (105,17,4013)))) (.bin (.bin (.one (99,17,4217)) (.one (93,17,4421))) (.bin (.one (91,17,4523)) (.one (89,17,4591))))) (.bin (.bin (.bin (.one (81,17,4931)) (.one (75,17,4999))) (.bin (.one (78,17,5101)) (.one (76,17,5237)))) (.bin (.bin (.one (73,17,5407)) (.one (49,17,5441))) (.bin (.one (44,17,5849)) (.bin (.one (41,17,6053)) (.one (62,17,6121))))))) (.bin (.bin (.bin (.bin (.one (60,17,6257)) (.one (59,17,6359))) (.bin (.one (58,17,6427)) (.one (57,17,6529)))) (.bin (.bin (.one (38,17,6563)) (.one (54,17,6733))) (.bin (.one (53,17,6869)) (.bin (.one (52,17,6971)) (.one (51,17,7039)))))) (.bin (.bin (.bin (.one (49,17,7243)) (.one (47,17,7481))) (.bin (.one (46,17,7549)) (.one (46,17,7583)))) (.bin (.bin (.one (45,17,7753)) (.one (42,17,8059))) (.bin (.one (31,17,8093)) (.bin (.one (41,17,8161)) (.one (41,17,8263))))))))) (.bin (.bin (.bin (.bin (.bin (.bin (.one (40,17,8297)) (.one (39,17,8467))) (.bin (.one (39,17,8501)) (.one (37,17,8807)))) (.bin (.bin (.one (36,17,9011)) (.one (34,17,9181))) (.bin (.one (34,17,9283)) (.one (27,17,9419))))) (.bin (.bin (.bin (.one (33,17,9521)) (.one (32,17,9623))) (.bin (.one (30,17,9929)) (.one (30,17,10099)))) (.bin (.bin (.one (29,17,10133)) (.one (29,17,10303))) (.bin (.one (28,17,10337)) (.bin (.one (27,17,10711)) (.one (26,17,10847))))))) (.bin (.bin (.bin (.bin (.one (26,17,10949)) (.one (25,17,11119))) (.bin (.one (23,17,11527)) (.one (23,17,11731)))) (.bin (.bin (.one (22,17,11833)) (.one (22,17,11867))) (.bin (.one (22,17,11969)) (.bin (.one (22,17,12037)) (.one (21,17,12071)))))) (.bin (.bin (.bin (.one (21,17,12241)) (.one (21,17,12343))) (.bin (.one (20,17,12377)) (.one (20,17,12479)))) (.bin (.bin (.one (20,17,12547)) (.one (19,17,12853))) (.bin (.one (18,17,13159)) (.bin (.one (17,17,13397)) (.one (17,17,13499)))))))) (.bin (.bin (.bin (.bin (.bin (.one (17,17,13567)) (.one (16,17,13873))) (.bin (.one (15,17,14281)) (.one (14,17,14519)))) (.bin (.bin (.one (14,17,14621)) (.one (14,17,14723))) (.bin (.one (150,19,761)) (.bin (.one (180,19,1103)) (.one (391,19,1217)))))) (.bin (.bin (.bin (.one (140,19,1559)) (.one (233,19,1787))) (.bin (.one (203,19,2243)) (.one (177,19,2357)))) (.bin (.bin (.one (116,19,2699)) (.one (144,19,3041))) (.bin (.one (57,19,4409)) (.bin (.one (88,19,4637)) (.one (85,19,4751))))))) (.bin (.bin (.bin (.bin (.one (55,19,6689)) (.one (54,19,6803))) (.bin (.one (47,19,7487)) (.one (44,19,7829)))) (.bin (.bin (.one (41,19,8171)) (.one (29,19,8741))) (.bin (.one (26,19,9539)) (.bin (.one (29,19,10223)) (.one (22,19,11933)))))) (.bin (.bin (.bin (.one (19,19,12959)) (.one (18,19,13187))) (.bin (.one (16,19,13757)) (.one (14,19,14783)))) (.bin (.bin (.one (540,23,829)) (.one (292,23,1427))) (.bin (.one (282,23,1657)) (.bin (.one (233,23,1979)) (.one (131,23,3313)))))))))

private def edges4 : DTree (ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.bin (.one (114,23,3727)) (.one (104,23,4003))) (.bin (.one (83,23,4877)) (.one (81,23,4969)))) (.bin (.bin (.one (71,23,5521)) (.one (66,23,5659))) (.bin (.one (66,23,5843)) (.one (52,23,6947))))) (.bin (.bin (.bin (.one (47,23,7499)) (.one (27,23,9293))) (.bin (.one (29,23,10259)) (.one (26,23,10903)))) (.bin (.bin (.one (25,23,11087)) (.one (24,23,11317))) (.bin (.one (22,23,11777)) (.bin (.one (22,23,12007)) (.one (19,23,12697))))))) (.bin (.bin (.bin (.bin (.one (18,23,13249)) (.one (16,23,13709))) (.bin (.one (14,23,14537)) (.one (14,23,14629)))) (.bin (.bin (.one (14,23,14767)) (.one (362,29,233))) (.bin (.one (442,29,929)) (.bin (.one (89,29,4583)) (.one (41,29,8237)))))) (.bin (.bin (.bin (.one (26,29,9629)) (.one (28,29,10499))) (.bin (.one (21,29,12239)) (.one (18,29,13109)))) (.bin (.bin (.one (17,29,13457)) (.one (86,31,2543))) (.bin (.one (47,31,5333)) (.bin (.one (71,31,5519)) (.one (40,31,6263)))))))) (.bin (.bin (.bin (.bin (.bin (.one (35,31,7193)) (.one (43,31,7937))) (.bin (.one (34,31,9239)) (.one (29,31,10169)))) (.bin (.bin (.one (23,31,11657)) (.one (14,31,14633))) (.bin (.one (335,37,593)) (.one (128,37,3257))))) (.bin (.bin (.bin (.one (115,37,3701)) (.one (106,37,3923))) (.bin (.one (71,37,5477)) (.one (61,37,6143)))) (.bin (.bin (.one (40,37,8363)) (.one (28,37,9029))) (.bin (.one (26,37,9473)) (.bin (.one (29,37,10139)) (.one (16,37,13913))))))) (.bin (.bin (.bin (.bin (.one (118,41,3527)) (.one (50,41,5003))) (.bin (.one (64,41,5987)) (.one (39,41,8447)))) (.bin (.bin (.one (29,41,8693)) (.one (24,41,11399))) (.bin (.one (14,41,14843)) (.bin (.one (37,47,8837)) (.one (29,47,10247)))))) (.bin (.bin (.bin (.one (21,47,11939)) (.one (17,47,13537))) (.bin (.one (14,47,14759)) (.one (3722,53,107)))) (.bin (.bin (.one (258,53,1697)) (.one (17,53,13463))) (.bin (.one (512,59,709)) (.bin (.one (275,59,1063)) (.one (388,59,1181))))))))) (.bin (.bin (.bin (.bin (.bin (.bin (.one (177,59,1889)) (.one (157,59,2833))) (.bin (.one (137,59,3187)) (.one (117,59,3659)))) (.bin (.bin (.one (58,59,6373)) (.one (44,59,7789))) (.bin (.one (28,59,8969)) (.one (34,59,9323))))) (.bin (.bin (.bin (.one (32,59,9677)) (.one (25,59,11093))) (.bin (.one (24,59,11329)) (.one (442,61,977)))) (.bin (.bin (.one (86,61,3539)) (.one (29,61,8663))) (.bin (.one (15,61,14153)) (.bin (.one (1492,67,269)) (.one (142,67,3083))))))) (.bin (.bin (.bin (.bin (.one (97,67,4289)) (.one (59,67,6299))) (.bin (.one (35,67,7103)) (.one (43,67,7907)))) (.bin (.bin (.one (20,67,12329)) (.one (777,71,569))) (.bin (.one (110,71,2273)) (.bin (.one (45,71,7669)) (.one (17,71,13633)))))) (.bin (.bin (.bin (.one (14,71,14627)) (.one (894,73,293))) (.bin (.one (74,73,3359)) (.one (87,73,4673)))) (.bin (.bin (.one (53,73,6863)) (.one (14,73,14747))) (.bin (.one (1481,79,317)) (.bin (.one (2972,83,167)) (.one (726,83,499)))))))) (.bin (.bin (.bin (.bin (.bin (.one (208,83,1993)) (.one (168,83,2657))) (.bin (.one (77,83,5147)) (.one (21,83,12119)))) (.bin (.bin (.one (20,83,12451)) (.one (1449,89,179))) (.bin (.one (429,89,1069)) (.bin (.one (195,89,2137)) (.one (88,89,4273)))))) (.bin (.bin (.bin (.one (35,89,7121)) (.one (32,89,9613))) (.bin (.one (26,89,10859)) (.one (22,89,11393)))) (.bin (.bin (.one (22,89,11927)) (.one (15,89,14419))) (.bin (.one (1232,97,389)) (.bin (.one (262,97,1553)) (.one (109,97,3881))))))) (.bin (.bin (.bin (.bin (.one (92,97,4463)) (.one (24,97,11447))) (.bin (.one (251,101,809)) (.one (23,101,11717)))) (.bin (.bin (.one (21,101,12323)) (.one (498,107,857))) (.bin (.one (117,107,2141)) (.bin (.one (97,107,3853)) (.one (65,107,5779)))))) (.bin (.bin (.bin (.one (43,107,7919)) (.one (34,107,9203))) (.bin (.one (29,107,10273)) (.one (20,107,12413)))) (.bin (.bin (.one (17,107,13697)) (.one (68,109,5669))) (.bin (.one (40,109,6323)) (.bin (.one (52,109,6977)) (.one (1966,113,227)))))))))

private def edges5 : DTree (ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.bin (.one (118,113,3617)) (.one (31,113,9719))) (.bin (.one (1539,131,263)) (.one (215,131,1049)))) (.bin (.bin (.one (42,131,8123)) (.one (20,131,12577))) (.bin (.one (656,139,557)) (.one (340,149,1193))))) (.bin (.bin (.bin (.one (252,149,1789)) (.one (143,149,2683))) (.bin (.one (27,149,10729)) (.one (172,151,2417)))) (.bin (.bin (.one (298,163,653)) (.one (168,163,2609))) (.bin (.one (38,163,6521)) (.bin (.one (28,163,10433)) (.one (17,163,13367))))))) (.bin (.bin (.bin (.bin (.one (1262,173,347)) (.one (361,173,1039))) (.bin (.one (186,173,2423)) (.one (125,173,3461)))) (.bin (.bin (.one (100,173,4153)) (.one (60,173,6229))) (.bin (.one (34,173,9343)) (.bin (.one (26,173,9689)) (.one (20,173,12457)))))) (.bin (.bin (.bin (.one (16,173,13841)) (.one (875,179,359))) (.bin (.one (291,179,1433)) (.one (87,179,4297)))) (.bin (.bin (.one (44,179,7877)) (.one (19,179,12889))) (.bin (.one (144,181,2897)) (.bin (.one (1156,191,383)) (.one (41,191,6113)))))))) (.bin (.bin (.bin (.bin (.bin (.one (627,193,773)) (.one (174,193,1931))) (.bin (.one (142,193,3089)) (.one (30,193,10037)))) (.bin (.bin (.one (14,193,14669)) (.one (118,197,3547))) (.bin (.one (79,197,4729)) (.one (38,197,8669))))) (.bin (.bin (.bin (.one (27,197,10639)) (.one (18,197,13003))) (.bin (.one (608,199,797)) (.one (70,199,5573)))) (.bin (.bin (.one (16,199,13931)) (.one (72,227,5449))) (.bin (.one (42,227,5903)) (.bin (.one (38,227,8627)) (.one (24,227,11351))))))) (.bin (.bin (.bin (.bin (.one (19,227,12713)) (.one (14,229,14657))) (.bin (.one (1051,233,467)) (.one (338,233,1399)))) (.bin (.bin (.one (159,233,2797)) (.one (52,233,6991))) (.bin (.one (47,233,7457)) (.bin (.one (40,233,8389)) (.one (24,233,10253)))))) (.bin (.bin (.bin (.one (20,233,12583)) (.one (18,233,13049))) (.bin (.one (15,233,14447)) (.one (242,239,1913)))) (.bin (.bin (.one (33,239,7649)) (.one (657,251,503))) (.bin (.one (264,257,1543)) (.bin (.one (31,257,9767)) (.one (16,257,13879))))))))) (.bin (.bin (.bin (.bin (.bin (.bin (.one (238,263,1579)) (.one (75,263,5261))) (.bin (.one (18,263,13151)) (.one (194,269,2153)))) (.bin (.bin (.one (116,269,3229)) (.one (38,269,8609))) (.bin (.one (95,271,4337)) (.one (396,277,1109))))) (.bin (.bin (.bin (.one (777,281,563)) (.one (22,283,11321))) (.bin (.one (14,283,14717)) (.one (749,293,587)))) (.bin (.bin (.one (33,293,9377)) (.one (80,313,5009))) (.bin (.one (30,317,8243)) (.bin (.one (33,317,9511)) (.one (74,331,5297))))))) (.bin (.bin (.bin (.bin (.one (73,337,5393)) (.one (160,347,2777))) (.bin (.one (84,349,3491)) (.one (51,353,4943)))) (.bin (.bin (.one (455,359,719)) (.one (24,359,11489))) (.bin (.one (311,373,1493)) (.bin (.one (89,383,4597)) (.one (24,383,11491)))))) (.bin (.bin (.bin (.one (16,383,13789)) (.one (34,389,9337))) (.bin (.one (59,397,6353)) (.one (25,397,11117)))) (.bin (.bin (.one (136,401,3209)) (.one (286,409,1637))) (.bin (.one (547,419,839)) (.bin (.one (54,421,6737)) (.one (459,431,863)))))))) (.bin (.bin (.bin (.bin (.bin (.one (89,431,3449)) (.one (44,431,7759))) (.bin (.one (116,433,1733)) (.one (15,443,14177)))) (.bin (.bin (.one (70,449,3593)) (.one (15,449,14369))) (.bin (.one (14,461,14753)) (.bin (.one (111,479,3833)) (.one (67,479,5749)))))) (.bin (.bin (.bin (.one (38,479,8623)) (.one (24,479,11497))) (.bin (.one (237,487,1949)) (.one (51,487,4871)))) (.bin (.bin (.one (44,487,7793)) (.one (466,491,983))) (.bin (.one (107,491,3929)) (.bin (.one (231,499,1997)) (.one (26,499,10979))))))) (.bin (.bin (.bin (.bin (.one (146,503,3019)) (.one (63,503,6037))) (.bin (.one (36,503,7043)) (.one (25,503,10061)))) (.bin (.bin (.one (21,503,12073)) (.one (471,509,1019))) (.bin (.one (61,509,4073)) (.bin (.one (50,509,7127)) (.one (29,509,10181)))))) (.bin (.bin (.bin (.one (48,523,5231)) (.one (40,523,8369))) (.bin (.one (37,547,8753)) (.one (130,557,3343)))) (.bin (.bin (.one (92,557,4457)) (.one (32,563,7883))) (.bin (.one (24,563,11261)) (.bin (.one (17,563,13513)) (.one (14,563,14639)))))))))

private def edges6 : DTree (ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.bin (.one (53,569,6829)) (.one (29,569,10243))) (.bin (.one (35,571,9137)) (.one (197,577,2309)))) (.bin (.bin (.one (41,587,8219)) (.one (27,587,10567))) (.bin (.one (368,593,1187)) (.one (121,593,3559))))) (.bin (.bin (.bin (.one (52,599,4793)) (.one (81,617,4937))) (.bin (.one (182,619,2477)) (.one (17,619,13619)))) (.bin (.bin (.one (325,641,1283)) (.one (29,643,10289))) (.bin (.one (335,653,1307)) (.bin (.one (108,653,3919)) (.one (358,659,1319))))))) (.bin (.bin (.bin (.bin (.one (75,659,5273)) (.one (22,659,11863))) (.bin (.one (93,673,2693)) (.one (72,677,5417)))) (.bin (.bin (.one (320,683,1367)) (.one (102,683,4099))) (.bin (.one (25,691,11057)) (.bin (.one (154,709,2837)) (.one (174,719,1439)))))) (.bin (.bin (.bin (.one (38,719,8629)) (.one (152,727,2909))) (.bin (.one (23,727,11633)) (.one (149,739,2957)))) (.bin (.bin (.one (258,743,1487)) (.one (21,757,12113))) (.bin (.one (308,761,1523)) (.bin (.one (82,761,4567)) (.one (62,761,6089)))))))) (.bin (.bin (.bin (.bin (.bin (.one (35,761,9133)) (.one (33,769,7691))) (.bin (.one (270,809,1619)) (.one (57,809,6473)))) (.bin (.bin (.one (14,809,14563)) (.one (56,821,6569))) (.bin (.one (41,823,8231)) (.one (30,839,10069))))) (.bin (.bin (.bin (.one (69,853,3413)) (.one (17,853,13649))) (.bin (.one (53,857,6857)) (.one (72,863,5179)))) (.bin (.bin (.one (28,863,10357)) (.one (16,877,14033))) (.bin (.one (122,883,3533)) (.bin (.one (74,887,5323)) (.one (229,911,1823))))))) (.bin (.bin (.bin (.bin (.one (34,929,7433)) (.one (25,929,11149))) (.bin (.one (18,929,13007)) (.one (69,941,5647)))) (.bin (.bin (.one (46,941,7529)) (.one (68,947,5683))) (.bin (.one (46,947,7577)) (.bin (.one (18,947,13259)) (.one (44,977,7817)))))) (.bin (.bin (.bin (.one (16,983,13763)) (.one (105,997,3989))) (.bin (.one (101,1031,2063)) (.one (101,1033,4133)))) (.bin (.bin (.one (100,1039,4157)) (.one (218,1049,2099))) (.bin (.one (20,1049,12589)) (.bin (.one (98,1063,4253)) (.one (58,1087,4349))))))))) (.bin (.bin (.bin (.bin (.bin (.bin (.one (18,1091,13093)) (.one (57,1093,4373))) (.bin (.one (198,1103,2207)) (.one (56,1103,6619)))) (.bin (.bin (.one (18,1109,13309)) (.one (91,1123,4493))) (.bin (.one (91,1129,4517)) (.one (34,1151,9209))))) (.bin (.bin (.bin (.one (15,1181,14173)) (.one (33,1187,9497))) (.bin (.one (50,1193,7159)) (.one (165,1223,2447)))) (.bin (.bin (.one (133,1229,2459)) (.one (31,1229,9833))) (.bin (.one (19,1279,12791)) (.bin (.one (45,1283,7699)) (.one (174,1289,2579))))))) (.bin (.bin (.bin (.bin (.one (24,1289,10313)) (.one (76,1297,5189))) (.bin (.one (28,1307,10457)) (.one (74,1327,5309)))) (.bin (.bin (.one (26,1361,10889)) (.one (26,1367,10937))) (.bin (.one (113,1409,2819)) (.bin (.one (24,1409,11273)) (.one (68,1423,5693)))))) (.bin (.bin (.bin (.one (38,1427,8563)) (.one (68,1429,5717))) (.bin (.one (38,1433,8599)) (.one (154,1439,2879)))) (.bin (.bin (.one (77,1451,2903)) (.one (66,1453,5813))) (.bin (.one (14,1459,14591)) (.bin (.one (84,1481,2963)) (.one (36,1481,8887)))))))) (.bin (.bin (.bin (.bin (.bin (.one (36,1487,8923)) (.one (22,1487,11897))) (.bin (.one (146,1499,2999)) (.one (83,1511,3023)))) (.bin (.bin (.one (41,1543,6173)) (.one (61,1549,6197))) (.bin (.one (34,1553,9319)) (.bin (.one (140,1559,3119)) (.one (20,1559,12473)))))) (.bin (.bin (.bin (.one (40,1567,6269)) (.one (20,1571,12569))) (.bin (.one (59,1579,6317)) (.one (138,1583,3167)))) (.bin (.bin (.one (58,1597,6389)) (.one (130,1601,3203))) (.bin (.one (19,1601,12809)) (.bin (.one (32,1607,9643)) (.one (32,1613,9679))))))) (.bin (.bin (.bin (.bin (.one (19,1619,12953)) (.one (55,1663,6653))) (.bin (.one (18,1667,13337)) (.one (17,1697,13577)))) (.bin (.bin (.one (124,1733,3467)) (.one (28,1733,10399))) (.bin (.one (51,1753,7013)) (.bin (.one (50,1777,7109)) (.one (27,1787,10723)))))) (.bin (.bin (.bin (.one (15,1811,14489)) (.one (26,1823,10939))) (.bin (.one (25,1847,11083)) (.one (47,1879,7517)))) (.bin (.bin (.one (66,1889,3779)) (.one (66,1901,3803))) (.bin (.one (24,1907,11443)) (.bin (.one (65,1931,3863)) (.one (107,1973,3947)))))))))

private def edges7 : DTree (ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.bin (.one (43,1987,7949)) (.one (104,2003,4007))) (.bin (.one (31,2017,8069)) (.one (21,2027,12163)))) (.bin (.bin (.one (42,2029,8117)) (.one (103,2039,4079))) (.bin (.one (101,2063,4127)) (.one (20,2063,12379))))) (.bin (.bin (.bin (.one (101,2069,4139)) (.one (20,2081,12487))) (.bin (.one (97,2129,4259)) (.one (97,2141,4283)))) (.bin (.bin (.one (38,2143,8573)) (.one (19,2153,12919))) (.bin (.one (90,2273,4547)) (.one (35,2293,9173)))))) (.bin (.bin (.bin (.bin (.one (16,2333,13999)) (.one (87,2339,4679))) (.bin (.one (86,2351,4703)) (.one (15,2351,14107)))) (.bin (.bin (.one (15,2357,14143)) (.one (32,2383,9533))) (.bin (.one (85,2393,4787)) (.one (84,2399,4799))))) (.bin (.bin (.bin (.one (14,2417,14503)) (.one (31,2437,9749))) (.bin (.one (14,2447,14683)) (.one (51,2459,4919)))) (.bin (.bin (.one (78,2543,5087)) (.one (78,2549,5099))) (.bin (.one (24,2647,10589)) (.bin (.one (23,2677,10709)) (.one (23,2683,10733)))))))) (.bin (.bin (.bin (.bin (.bin (.one (73,2693,5387)) (.one (49,2699,5399))) (.bin (.one (26,2713,10853)) (.one (71,2741,5483)))) (.bin (.bin (.one (71,2753,5507)) (.one (25,2767,11069))) (.bin (.one (25,2803,11213)) (.one (44,2819,5639))))) (.bin (.bin (.bin (.one (22,2887,11549)) (.one (66,2903,5807))) (.bin (.one (65,2939,5879)) (.one (21,2953,11813)))) (.bin (.bin (.one (64,2963,5927)) (.one (64,2969,5939))) (.bin (.one (63,3023,6047)) (.bin (.one (21,3037,12149)) (.one (21,3049,12197))))))) (.bin (.bin (.bin (.bin (.one (21,3067,12269)) (.one (20,3109,12437))) (.bin (.one (20,3163,12653)) (.one (19,3229,12917)))) (.bin (.bin (.one (18,3259,13037)) (.one (56,3299,6599))) (.bin (.one (18,3307,13229)) (.one (55,3329,6659))))) (.bin (.bin (.bin (.one (54,3359,6719)) (.one (54,3389,6779))) (.bin (.one (53,3413,6827)) (.one (36,3449,6899)))) (.bin (.bin (.one (16,3457,13829)) (.one (16,3469,13877))) (.bin (.one (36,3491,6983)) (.bin (.one (16,3499,13997)) (.one (35,3539,7079))))))))) (.bin (.bin (.bin (.bin (.bin (.bin (.one (50,3593,7187)) (.one (49,3623,7247))) (.bin (.one (14,3637,14549)) (.one (46,3761,7523)))) (.bin (.bin (.one (46,3779,7559)) (.one (46,3803,7607))) (.bin (.one (33,3821,7643)) (.one (45,3851,7703))))) (.bin (.bin (.bin (.one (45,3863,7727)) (.one (32,3911,7823))) (.bin (.one (42,4019,8039)) (.one (41,4073,8147)))) (.bin (.bin (.one (39,4211,8423)) (.one (39,4271,8543))) (.bin (.one (38,4349,8699)) (.bin (.one (37,4373,8747)) (.one (37,4391,8783))))))) (.bin (.bin (.bin (.bin (.one (37,4409,8819)) (.one (36,4481,8963))) (.bin (.one (33,4733,9467)) (.one (32,4793,9587)))) (.bin (.bin (.one (31,4871,9743)) (.one (31,4919,9839))) (.bin (.one (31,4943,9887)) (.one (30,5003,10007))))) (.bin (.bin (.bin (.one (30,5039,10079)) (.one (30,5051,10103))) (.bin (.one (25,5081,10163)) (.one (28,5171,10343)))) (.bin (.bin (.one (28,5231,10463)) (.one (27,5279,10559))) (.bin (.one (27,5303,10607)) (.bin (.one (27,5333,10667)) (.one (23,5399,10799)))))))) (.bin (.bin (.bin (.bin (.bin (.one (23,5441,10883)) (.one (25,5501,11003))) (.bin (.one (24,5639,11279)) (.one (24,5711,11423)))) (.bin (.bin (.one (24,5741,11483)) (.one (21,5849,11699))) (.bin (.one (22,5903,11807)) (.one (21,6053,12107))))) (.bin (.bin (.bin (.one (20,6101,12203)) (.one (21,6113,12227))) (.bin (.one (20,6131,12263)) (.one (21,6173,12347)))) (.bin (.bin (.one (20,6263,12527)) (.one (20,6269,12539))) (.bin (.one (20,6323,12647)) (.bin (.one (20,6329,12659)) (.one (19,6449,12899))))))) (.bin (.bin (.bin (.bin (.one (19,6491,12983)) (.one (18,6521,13043))) (.bin (.one (18,6551,13103)) (.one (18,6563,13127)))) (.bin (.bin (.one (18,6581,13163)) (.one (17,6761,13523))) (.bin (.one (16,6899,13799)) (.one (16,6983,13967))))) (.bin (.bin (.bin (.one (16,7043,14087)) (.one (15,7079,14159))) (.bin (.one (15,7103,14207)) (.one (15,7121,14243)))) (.bin (.bin (.one (15,7151,14303)) (.one (15,7193,14387))) (.bin (.one (15,7211,14423)) (.bin (.one (14,7349,14699)) (.one (14,7433,14867)))))))))

private def tris0 : DTree (ℕ × ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.one (9897,3,7,43)) (.one (3482,3,7,127))) (.bin (.one (2126,3,7,211)) (.bin (.one (1244,3,7,337)) (.one (1131,3,7,379))))) (.bin (.bin (.one (1032,3,7,421)) (.bin (.one (968,3,7,463)) (.one (657,3,7,631)))) (.bin (.one (630,3,7,673)) (.bin (.one (612,3,7,757)) (.one (421,3,7,883)))))) (.bin (.bin (.bin (.one (485,3,7,967)) (.one (454,3,7,1009))) (.bin (.one (456,3,7,1051)) (.bin (.one (360,3,7,1303)) (.one (319,3,7,1471))))) (.bin (.bin (.one (235,3,7,1597)) (.bin (.one (270,3,7,1723)) (.one (237,3,7,1933)))) (.bin (.one (197,3,7,2017)) (.bin (.one (200,3,7,2269)) (.one (178,3,7,2521))))))) (.bin (.bin (.bin (.bin (.one (145,3,7,2647)) (.one (166,3,7,2689))) (.bin (.one (163,3,7,2731)) (.bin (.one (122,3,7,3067)) (.one (131,3,7,3319))))) (.bin (.bin (.one (129,3,7,3361)) (.bin (.one (122,3,7,3529)) (.one (118,3,7,3613)))) (.bin (.one (115,3,7,3697)) (.bin (.one (100,3,7,3739)) (.one (111,3,7,3823)))))) (.bin (.bin (.bin (.one (100,3,7,4159)) (.one (99,3,7,4201))) (.bin (.one (98,3,7,4243)) (.bin (.one (96,3,7,4327)) (.one (88,3,7,4621))))) (.bin (.bin (.one (84,3,7,4831)) (.bin (.one (14730,3,7,4957)) (.one (77,3,7,5167)))) (.bin (.one (72,3,7,5419)) (.bin (.one (68,3,7,5503)) (.one (64,3,7,5839)))))))) (.bin (.bin (.bin (.bin (.bin (.one (65,3,7,5881)) (.one (64,3,7,5923))) (.bin (.one (61,3,7,6133)) (.bin (.one (59,3,7,6301)) (.one (59,3,7,6343))))) (.bin (.bin (.one (57,3,7,6469)) (.bin (.one (56,3,7,6553)) (.one (55,3,7,6637)))) (.bin (.one (55,3,7,6679)) (.bin (.one (54,3,7,6763)) (.one (51,3,7,7057)))))) (.bin (.bin (.bin (.one (48,3,7,7309)) (.one (48,3,7,7351))) (.bin (.one (48,3,7,7393)) (.bin (.one (47,3,7,7477)) (.one (46,3,7,7561))))) (.bin (.bin (.one (45,3,7,7687)) (.bin (.one (41,3,7,8233)) (.one (40,3,7,8317)))) (.bin (.one (39,3,7,8443)) (.bin (.one (37,3,7,8737)) (.one (37,3,7,8821))))))) (.bin (.bin (.bin (.bin (.one (36,3,7,8863)) (.one (32,3,7,9619))) (.bin (.one (32,3,7,9661)) (.bin (.one (31,3,7,9787)) (.one (31,3,7,9871))))) (.bin (.bin (.one (30,3,7,10039)) (.bin (.one (28,3,7,10333)) (.one (28,3,7,10459)))) (.bin (.one (28,3,7,10501)) (.bin (.one (27,3,7,10627)) (.one (27,3,7,10753)))))) (.bin (.bin (.bin (.one (26,3,7,10837)) (.one (25,3,7,11047))) (.bin (.one (25,3,7,11131)) (.bin (.one (25,3,7,11173)) (.one (24,3,7,11257))))) (.bin (.bin (.one (24,3,7,11299)) (.bin (.one (24,3,7,11467)) (.one (23,3,7,11551)))) (.bin (.one (23,3,7,11593)) (.bin (.one (23,3,7,11677)) (.one (23,3,7,11719))))))))

private def tris1 : DTree (ℕ × ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.one (21,3,7,12097)) (.one (20,3,7,12391))) (.bin (.one (20,3,7,12517)) (.bin (.one (20,3,7,12601)) (.one (19,3,7,12979))))) (.bin (.bin (.one (18,3,7,13063)) (.bin (.one (18,3,7,13147)) (.one (17,3,7,13399)))) (.bin (.one (17,3,7,13441)) (.bin (.one (17,3,7,13693)) (.one (16,3,7,13903)))))) (.bin (.bin (.bin (.one (16,3,7,14029)) (.one (16,3,7,14071))) (.bin (.one (15,3,7,14197)) (.bin (.one (15,3,7,14323)) (.one (15,3,7,14407))))) (.bin (.bin (.one (15,3,7,14449)) (.bin (.one (14,3,7,14533)) (.one (14,3,7,14827)))) (.bin (.one (14,3,7,14869)) (.bin (.one (13,3,7,15121)) (.one (13,3,7,15331))))))) (.bin (.bin (.bin (.bin (.one (13,3,7,15373)) (.one (12,3,7,15583))) (.bin (.one (12,3,7,15667)) (.bin (.one (12,3,7,15877)) (.one (11,3,7,15919))))) (.bin (.bin (.one (11,3,7,16087)) (.bin (.one (11,3,7,16339)) (.one (10,3,7,16633)))) (.bin (.one (10,3,7,16843)) (.bin (.one (9,3,7,17011)) (.one (9,3,7,17053)))))) (.bin (.bin (.bin (.one (9,3,7,17389)) (.one (9,3,7,17431))) (.bin (.one (8,3,7,17599)) (.bin (.one (8,3,7,17683)) (.one (8,3,7,17977))))) (.bin (.bin (.one (8,3,7,18061)) (.bin (.one (7,3,7,18229)) (.one (7,3,7,18397)))) (.bin (.one (7,3,7,18439)) (.bin (.one (7,3,7,18481)) (.one (7,3,7,18523)))))))) (.bin (.bin (.bin (.bin (.bin (.one (7,3,7,18691)) (.one (4350,3,13,79))) (.bin (.one (2903,3,13,157)) (.bin (.one (1498,3,13,313)) (.one (857,3,13,547))))) (.bin (.bin (.one (556,3,13,859)) (.bin (.one (514,3,13,937)) (.one (372,3,13,1093)))) (.bin (.one (407,3,13,1171)) (.bin (.one (378,3,13,1249)) (.one (317,3,13,1483)))))) (.bin (.bin (.bin (.one (247,3,13,1873)) (.one (236,3,13,1951))) (.bin (.one (185,3,13,2029)) (.bin (.one (194,3,13,2341)) (.one (132,3,13,2887))))) (.bin (.bin (.one (140,3,13,3121)) (.bin (.one (126,3,13,3433)) (.one (122,3,13,3511)))) (.bin (.one (92,3,13,4057)) (.bin (.one (84,3,13,4447)) (.one (82,3,13,4603))))))) (.bin (.bin (.bin (.bin (.one (79,3,13,4759)) (.one (75,3,13,4993))) (.bin (.one (76,3,13,5227)) (.bin (.one (65,3,13,5851)) (.one (62,3,13,6007))))) (.bin (.bin (.one (61,3,13,6163)) (.bin (.one (58,3,13,6397)) (.one (55,3,13,6709)))) (.bin (.one (50,3,13,7177)) (.bin (.one (48,3,13,7333)) (.one (47,3,13,7489)))))) (.bin (.bin (.bin (.one (45,3,13,7723)) (.one (11809,3,13,7879))) (.bin (.one (41,3,13,8191)) (.bin (.one (38,3,13,8581)) (.one (36,3,13,8971))))) (.bin (.bin (.one (35,3,13,9049)) (.bin (.one (35,3,13,9127)) (.one (33,3,13,9439)))) (.bin (.one (31,3,13,9829)) (.bin (.one (30,3,13,9907)) (.one (29,3,13,10141))))))))

private def tris2 : DTree (ℕ × ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.one (28,3,13,10453)) (.one (28,3,13,10531))) (.bin (.one (27,3,13,10687)) (.bin (.one (24,3,13,11311)) (.one (23,3,13,11701))))) (.bin (.bin (.one (22,3,13,11779)) (.bin (.one (20,3,13,12637)) (.one (18,3,13,13183)))) (.bin (.one (18,3,13,13339)) (.bin (.one (17,3,13,13417)) (.one (16,3,13,13729)))))) (.bin (.bin (.bin (.one (16,3,13,13807)) (.one (16,3,13,13963))) (.bin (.one (15,3,13,14431)) (.bin (.one (14,3,13,14821)) (.one (13,3,13,15289))))) (.bin (.bin (.one (12,3,13,15601)) (.bin (.one (11,3,13,16069)) (.one (11,3,13,16381)))) (.bin (.one (10,3,13,16693)) (.bin (.one (10,3,13,16927)) (.one (9,3,13,17551))))))) (.bin (.bin (.bin (.bin (.one (8,3,13,17707)) (.one (8,3,13,17863))) (.bin (.one (8,3,13,18097)) (.bin (.one (7,3,13,18253)) (.one (19438,3,19,229))))) (.bin (.bin (.one (1061,3,19,457)) (.bin (.one (778,3,19,571)) (.one (224,3,19,2053)))) (.bin (.one (181,3,19,2281)) (.bin (.one (155,3,19,2851)) (.one (142,3,19,3079)))))) (.bin (.bin (.bin (.one (113,3,19,3307)) (.one (90,3,19,4561))) (.bin (.one (78,3,19,4789)) (.bin (.one (82,3,19,4903)) (.one (68,3,19,5701))))) (.bin (.bin (.one (63,3,19,6043)) (.bin (.one (53,3,19,6841)) (.one (51,3,19,7069)))) (.bin (.one (49,3,19,7297)) (.bin (.one (48,3,19,7411)) (.one (44,3,19,7867)))))))) (.bin (.bin (.bin (.bin (.bin (.one (41,3,19,8209)) (.one (37,3,19,8779))) (.bin (.one (36,3,19,8893)) (.bin (.one (36,3,19,9007)) (.one (34,3,19,9349))))) (.bin (.bin (.one (33,3,19,9463)) (.bin (.one (26,3,19,10831)) (.one (25,3,19,11059)))) (.bin (.one (24,3,19,11287)) (.bin (.one (23,3,19,11743)) (.one (22,3,19,11971)))))) (.bin (.bin (.bin (.one (17,3,19,13681)) (.one (15,3,19,14251))) (.bin (.one (15,3,19,14479)) (.bin (.one (14,3,19,14593)) (.one (13,3,19,15391))))) (.bin (.bin (.one (12,3,19,15619)) (.bin (.one (12,3,19,15733)) (.one (11,3,19,16189)))) (.bin (.one (10,3,19,16417)) (.bin (.one (10,3,19,16759)) (.one (9,3,19,16987))))))) (.bin (.bin (.bin (.bin (.one (8,3,19,18013)) (.one (8,3,19,18127))) (.bin (.one (806,3,31,373)) (.bin (.one (368,3,31,1117)) (.one (316,3,31,1489))))) (.bin (.bin (.one (96,3,31,3907)) (.bin (.one (102,3,31,4093)) (.one (80,3,31,5023)))) (.bin (.one (76,3,31,5209)) (.bin (.one (70,3,31,5581)) (.one (63,3,31,5953)))))) (.bin (.bin (.bin (.one (53,3,31,6883)) (.one (36,3,31,8929))) (.bin (.one (31,3,31,9859)) (.bin (.one (26,3,31,10789)) (.one (21,3,31,12277))))) (.bin (.bin (.one (12,3,31,15439)) (.bin (.one (11,3,31,16183)) (.one (11,3,31,16369)))) (.bin (.one (10,3,31,16741)) (.bin (.one (9,3,31,17299)) (.one (7,3,31,18787))))))))

private def tris3 : DTree (ℕ × ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.one (8231,3,37,223)) (.one (211,3,37,1777))) (.bin (.one (230,3,37,1999)) (.bin (.one (205,3,37,2221)) (.one (121,3,37,3109))))) (.bin (.bin (.one (130,3,37,3331)) (.bin (.one (99,3,37,4219)) (.one (93,3,37,4441)))) (.bin (.one (87,3,37,4663)) (.bin (.one (78,3,37,5107)) (.one (60,3,37,6217)))))) (.bin (.bin (.bin (.one (55,3,37,6661)) (.one (43,3,37,7993))) (.bin (.one (35,3,37,9103)) (.bin (.one (32,3,37,9547)) (.one (31,3,37,9769))))) (.bin (.bin (.one (27,3,37,10657)) (.bin (.one (21,3,37,12211)) (.one (20,3,37,12433)))) (.bin (.one (18,3,37,13099)) (.bin (.one (14,3,37,14653)) (.one (13,3,37,15319))))))) (.bin (.bin (.bin (.bin (.one (12,3,37,15541)) (.one (10,3,37,16651))) (.bin (.one (9,3,37,17317)) (.bin (.one (9,3,37,17539)) (.one (8,3,37,17761))))) (.bin (.bin (.one (7,3,37,18427)) (.bin (.one (290,3,43,1033)) (.one (242,3,43,1549)))) (.bin (.one (101,3,43,4129)) (.bin (.one (52,3,43,6967)) (.one (24,3,43,11353)))))) (.bin (.bin (.bin (.one (16,3,43,13933)) (.one (9,3,43,17029))) (.bin (.one (1319,3,61,367)) (.bin (.one (660,3,61,733)) (.one (104,3,61,4027))))) (.bin (.bin (.one (65,3,61,5857)) (.bin (.one (42,3,61,8053)) (.one (39,3,61,8419)))) (.bin (.one (31,3,61,9883)) (.bin (.one (18,3,61,13177)) (.one (12,3,61,15739)))))))) (.bin (.bin (.bin (.bin (.bin (.one (9,3,61,17203)) (.one (8,3,61,17569))) (.bin (.one (291,3,67,1609)) (.bin (.one (229,3,67,2011)) (.one (136,3,67,3217))))) (.bin (.bin (.one (104,3,67,4021)) (.bin (.one (49,3,67,7237)) (.one (45,3,67,7639)))) (.bin (.one (32,3,67,9649)) (.bin (.one (4416,3,67,13669)) (.one (13,3,67,15277)))))) (.bin (.bin (.bin (.one (12,3,67,15679)) (.one (7,3,67,18493))) (.bin (.one (1120,3,73,439)) (.bin (.one (4063,3,73,877)) (.one (214,3,73,1753))))) (.bin (.bin (.one (95,3,73,3943)) (.bin (.one (56,3,73,6571)) (.one (37,3,73,8761)))) (.bin (.one (34,3,73,9199)) (.bin (.one (28,3,73,10513)) (.one (22,3,73,11827))))))) (.bin (.bin (.bin (.bin (.one (19,3,73,12703)) (.one (8,3,73,17959))) (.bin (.one (214,3,79,1423)) (.bin (.one (99,3,79,3793)) (.one (68,3,79,5689))))) (.bin (.bin (.one (28,3,79,10429)) (.bin (.one (19,3,79,12799)) (.one (12,3,79,15643)))) (.bin (.one (3150,3,97,1747)) (.bin (.one (87,3,97,4657)) (.one (66,3,97,5821)))))) (.bin (.bin (.bin (.one (37,3,97,8731)) (.one (28,3,97,10477))) (.bin (.one (14,3,97,14551)) (.bin (.one (10,3,97,16879)) (.one (8,3,97,18043))))) (.bin (.bin (.one (379,3,103,1237)) (.bin (.one (182,3,103,2473)) (.one (115,3,103,3709)))) (.bin (.one (70,3,103,5563)) (.bin (.one (47,3,103,7417)) (.one (8,3,103,17923))))))))

private def tris4 : DTree (ℕ × ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.one (4088,3,109,2617)) (.one (133,3,109,3271))) (.bin (.one (76,3,109,5233)) (.bin (.one (35,3,109,9157)) (.one (31,3,109,9811))))) (.bin (.bin (.one (15,3,109,14389)) (.bin (.one (8,3,109,17659)) (.one (7,3,109,18313)))) (.bin (.one (180,3,127,2287)) (.bin (.one (123,3,127,3049)) (.one (7,3,127,18289)))))) (.bin (.bin (.bin (.one (275,3,139,1669)) (.one (180,3,139,2503))) (.bin (.one (55,3,139,6673)) (.bin (.one (47,3,139,7507)) (.one (30,3,139,10009))))) (.bin (.bin (.one (20,3,139,12511)) (.bin (.one (13,3,139,15013)) (.one (532,3,151,907)))) (.bin (.one (164,3,151,2719)) (.bin (.one (72,3,151,5437)) (.one (30,3,151,9967))))))) (.bin (.bin (.bin (.bin (.one (100,3,157,3769)) (.one (66,3,157,5653))) (.bin (.one (46,3,157,7537)) (.bin (.one (33,3,157,9421)) (.one (13,3,157,15073))))) (.bin (.bin (.one (2404,3,163,5869)) (.bin (.one (37,3,163,8803)) (.one (31,3,163,9781)))) (.bin (.one (12,3,163,15649)) (.bin (.one (7,3,163,18583)) (.one (374,3,181,1087)))))) (.bin (.bin (.bin (.one (115,3,181,3259)) (.one (72,3,181,5431))) (.bin (.one (46,3,181,7603)) (.bin (.one (38,3,181,8689)) (.one (18,3,181,13033))))) (.bin (.bin (.one (9,3,181,17377)) (.bin (.one (1489,3,193,5791)) (.one (52,3,193,6949)))) (.bin (.one (19,3,193,12739)) (.bin (.one (189,3,199,2389)) (.one (116,3,199,3583)))))))) (.bin (.bin (.bin (.bin (.bin (.one (22,3,199,11941)) (.one (8,3,199,17911))) (.bin (.one (13,3,211,15193)) (.bin (.one (11,3,223,16057)) (.one (162,3,229,2749))))) (.bin (.bin (.one (326,3,241,1447)) (.bin (.one (95,3,241,4339)) (.one (38,3,241,8677)))) (.bin (.one (11,3,241,15907)) (.bin (.one (287,3,271,1627)) (.one (134,3,271,3253)))))) (.bin (.bin (.bin (.one (24,3,271,11383)) (.one (18,3,271,13009))) (.bin (.one (226,3,277,1663)) (.bin (.one (75,3,277,4987)) (.one (40,3,277,8311))))) (.bin (.bin (.one (30,3,277,9973)) (.bin (.one (18,3,277,13297)) (.one (270,3,283,1699)))) (.bin (.one (54,3,283,6793)) (.bin (.one (22,3,283,11887)) (.one (9,3,283,16981))))))) (.bin (.bin (.bin (.bin (.one (7,3,283,18679)) (.one (14,3,307,14737))) (.bin (.one (167,3,331,1987)) (.bin (.one (11,3,331,15889)) (.one (62,3,337,6067))))) (.bin (.bin (.one (42,3,337,8089)) (.bin (.one (7,3,337,18199)) (.one (40,3,349,8377)))) (.bin (.one (19,3,367,6607)) (.bin (.one (203,3,373,2239)) (.one (90,3,379,4549)))))) (.bin (.bin (.bin (.one (53,3,379,6823)) (.one (157,3,397,2383))) (.bin (.one (15,3,397,14293)) (.bin (.one (72,3,433,5197)) (.one (10,3,457,16453))))) (.bin (.bin (.one (68,3,463,5557)) (.bin (.one (25,3,463,11113)) (.one (23,3,487,11689)))) (.bin (.one (60,3,523,6277)) (.bin (.one (20,3,523,12553)) (.one (31,3,541,9739))))))))

private def tris5 : DTree (ℕ × ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.one (124,3,577,3463)) (.one (119,3,601,3607))) (.bin (.one (49,3,601,7213)) (.bin (.one (796,3,607,3643)) (.one (7,3,607,18211))))) (.bin (.bin (.one (46,3,631,7573)) (.bin (.one (729,3,643,7717)) (.one (106,3,661,3967)))) (.bin (.one (43,3,661,7933)) (.bin (.one (40,3,691,8293)) (.one (19,3,709,12763)))))) (.bin (.bin (.bin (.one (95,3,727,4363)) (.one (9,3,727,17449))) (.bin (.one (8,3,739,17737)) (.bin (.one (91,3,751,4507)) (.one (36,3,751,9013))))) (.bin (.bin (.one (8,3,757,18169)) (.bin (.one (7,3,769,18457)) (.one (86,3,787,4723)))) (.bin (.one (31,3,811,9733)) (.bin (.one (542,3,823,24691)) (.one (30,3,829,9949))))))) (.bin (.bin (.bin (.bin (.one (14,3,829,14923)) (.one (73,3,853,5119))) (.bin (.one (8,3,991,17839)) (.bin (.one (21,3,1009,12109)) (.one (21,3,1021,12253))))) (.bin (.bin (.one (7,3,1021,18379)) (.bin (.one (61,3,1033,6199)) (.one (58,3,1063,6379)))) (.bin (.one (19,3,1063,12757)) (.bin (.one (19,3,1069,12829)) (.one (55,3,1117,6703)))))) (.bin (.bin (.bin (.one (49,3,1201,7207)) (.one (14,3,1213,14557))) (.bin (.one (13,3,1279,15349)) (.bin (.one (12,3,1291,15493)) (.one (40,3,1381,8287))))) (.bin (.bin (.one (10,3,1381,16573)) (.bin (.one (39,3,1423,8539)) (.one (9,3,1423,17077)))) (.bin (.one (37,3,1453,8719)) (.bin (.one (9,3,1459,17509)) (.one (33,3,1567,9403)))))))) (.bin (.bin (.bin (.bin (.bin (.one (29,3,1693,10159)) (.one (200,3,1879,22549))) (.bin (.one (22,3,1987,11923)) (.bin (.one (22,3,1993,11959)) (.one (19,3,2137,12823))))) (.bin (.bin (.one (19,3,2161,12967)) (.bin (.one (204,3,2203,13219)) (.one (17,3,2281,13687)))) (.bin (.one (16,3,2287,13723)) (.bin (.one (16,3,2293,13759)) (.one (16,3,2347,14083)))))) (.bin (.bin (.bin (.one (12,3,2593,15559)) (.one (11,3,2677,16063))) (.bin (.one (10,3,2767,16603)) (.bin (.one (10,3,2791,16747)) (.one (8,3,2971,17827))))) (.bin (.bin (.one (1136,5,11,331)) (.bin (.one (573,5,11,661)) (.one (548,5,11,881)))) (.bin (.one (474,5,11,991)) (.bin (.one (359,5,11,1321)) (.one (196,5,11,2311))))))) (.bin (.bin (.bin (.bin (.one (173,5,11,2531)) (.one (155,5,11,2861))) (.bin (.one (140,5,11,2971)) (.bin (.one (137,5,11,3191)) (.one (132,5,11,3301))))) (.bin (.bin (.one (115,5,11,3631)) (.bin (.one (65,5,11,3851)) (.one (81,5,11,4951)))) (.bin (.one (48,5,11,5171)) (.bin (.one (75,5,11,5281)) (.one (45,5,11,5501)))))) (.bin (.bin (.bin (.one (60,5,11,6271)) (.one (39,5,11,6491))) (.bin (.one (35,5,11,7151)) (.bin (.one (34,5,11,9241)) (.one (25166,5,11,9461))))) (.bin (.bin (.one (31,5,11,9901)) (.bin (.one (23,5,11,10781)) (.one (26,5,11,10891)))) (.bin (.one (21,5,11,12101)) (.bin (.one (20,5,11,12541)) (.one (16,5,11,13751))))))))

private def tris6 : DTree (ℕ × ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.one (16,5,11,14081)) (.one (14,5,11,14851))) (.bin (.one (12,5,11,15401)) (.bin (.one (12,5,11,15511)) (.one (12,5,11,15731))))) (.bin (.bin (.one (11,5,11,16061)) (.bin (.one (9,5,11,17491)) (.one (8,5,11,18041)))) (.bin (.one (7,5,11,18371)) (.bin (.one (1509,5,31,311)) (.one (11542,5,31,1861)))))) (.bin (.bin (.bin (.one (149,5,31,2791)) (.one (88,5,31,4651))) (.bin (.one (38,5,31,8681)) (.bin (.one (25,5,31,11161)) (.one (22,5,31,11471))))) (.bin (.bin (.one (20,5,31,12401)) (.bin (.one (18,5,31,13331)) (.one (8,5,31,17981)))) (.bin (.one (9290,5,41,821)) (.bin (.one (381,5,41,1231)) (.one (113,5,41,3691))))))) (.bin (.bin (.bin (.bin (.one (44,5,41,5741)) (.one (61,5,41,6151))) (.bin (.one (33,5,41,9431)) (.bin (.one (25,5,41,11071)) (.one (21,5,41,12301))))) (.bin (.bin (.one (18,5,41,13121)) (.bin (.one (12,5,41,15581)) (.one (11,5,41,15991)))) (.bin (.one (10,5,41,16811)) (.bin (.one (7,5,41,18451)) (.one (4896,5,61,1831)))))) (.bin (.bin (.bin (.one (185,5,61,2441)) (.one (59,5,61,4271))) (.bin (.one (41,5,61,6101)) (.bin (.one (48,5,61,7321)) (.one (35,5,61,9151))))) (.bin (.bin (.one (17,5,61,13421)) (.bin (.one (7,5,61,18301)) (.one (3182,5,71,2131)))) (.bin (.one (97,5,71,4261)) (.bin (.one (39,5,71,8521)) (.one (27,5,71,10651)))))))) (.bin (.bin (.bin (.bin (.bin (.one (19,5,71,12781)) (.one (9,5,71,17041))) (.bin (.one (7,5,71,18461)) (.bin (.one (4524,5,101,5051)) (.one (42,5,101,8081))))) (.bin (.bin (.one (35,5,101,9091)) (.bin (.one (8,5,101,18181)) (.one (171,5,131,2621)))) (.bin (.one (107,5,131,3931)) (.bin (.one (38,5,131,6551)) (.one (15,5,131,14411)))))) (.bin (.bin (.bin (.one (7,5,131,18341)) (.one (1519,5,131,23581))) (.bin (.one (228,5,151,1511)) (.bin (.one (2060,5,151,13591)) (.one (13,5,151,15101))))) (.bin (.bin (.one (8,5,151,18121)) (.bin (.one (1879,5,181,1811)) (.one (26,5,181,10861)))) (.bin (.one (19,5,181,12671)) (.bin (.one (1344,5,191,3821)) (.one (32,5,191,9551))))))) (.bin (.bin (.bin (.bin (.one (9,5,191,17191)) (.one (207,5,211,2111))) (.bin (.one (1561,5,241,2411)) (.bin (.one (15,5,241,14461)) (.one (10,5,241,16871))))) (.bin (.bin (.one (1299,5,251,5021)) (.bin (.one (13,5,251,15061)) (.one (1263,5,271,2711)))) (.bin (.one (39,5,281,8431)) (.bin (.one (926,5,281,14051)) (.one (60,5,311,6221)))))) (.bin (.bin (.bin (.one (12,5,311,15551)) (.one (7,5,311,18661))) (.bin (.one (30,5,331,9931)) (.bin (.one (18,5,331,13241)) (.one (1091,5,401,20051))))) (.bin (.bin (.one (59,5,421,4211)) (.bin (.one (1035,5,461,9221)) (.one (16,5,461,13831)))) (.bin (.one (425,5,491,14731)) (.bin (.one (868,5,541,16231)) (.one (44,5,571,5711))))))))

private def tris7 : DTree (ℕ × ℕ × ℕ × ℕ) := .bin (.bin (.bin (.bin (.bin (.bin (.one (644,5,601,6011)) (.one (59,5,631,6311))) (.bin (.one (429,5,641,12821)) (.bin (.one (52,5,691,6911)) (.one (586,5,691,20731))))) (.bin (.bin (.one (691,5,701,21031)) (.one (520,5,751,22531))) (.bin (.one (565,5,811,8111)) (.bin (.one (495,5,971,19421)) (.one (29,5,1021,10211)))))) (.bin (.bin (.bin (.one (451,5,1061,21221)) (.one (420,5,1091,21821))) (.bin (.one (380,5,1151,23021)) (.bin (.one (347,5,1201,12011)) (.one (355,5,1291,12911))))) (.bin (.bin (.one (193,5,2161,21611)) (.one (202,5,2251,22511))) (.bin (.one (9324,7,29,2437)) (.bin (.one (156,7,29,2843)) (.one (47,7,29,5279))))))) (.bin (.bin (.bin (.bin (.one (62,7,29,6091)) (.one (39,7,29,8527))) (.bin (.one (36,7,29,8933)) (.bin (.one (29,7,29,10151)) (.one (22,7,29,11369))))) (.bin (.bin (.one (146,7,43,3011)) (.one (84,7,43,4817))) (.bin (.one (39,7,43,8429)) (.bin (.one (21,7,43,12041)) (.one (52,7,71,6959)))))) (.bin (.bin (.bin (.one (30,7,71,9941)) (.one (19,7,71,12923))) (.bin (.one (2232,7,113,1583)) (.bin (.one (40,7,113,6329)) (.one (121,7,127,3557))))) (.bin (.bin (.one (12,7,281,15737)) (.bin (.one (33,7,337,9437)) (.one (24,7,379,10613)))) (.bin (.one (22,7,421,11789)) (.bin (.one (1003,7,449,6287)) (.one (7,7,449,18859)))))))) (.bin (.bin (.bin (.bin (.bin (.one (8,7,631,17669)) (.one (280,7,659,9227))) (.bin (.one (585,7,827,11579)) (.bin (.one (170,7,1289,18047)) (.one (5054,11,23,1013))))) (.bin (.bin (.one (124,11,23,3037)) (.one (104,11,23,4049))) (.bin (.one (62,11,23,6073)) (.bin (.one (46,11,23,7591)) (.one (35,11,23,9109)))))) (.bin (.bin (.bin (.one (11,11,23,16193)) (.one (10,11,23,16699))) (.bin (.one (7,11,23,18217)) (.bin (.one (93,11,67,4423)) (.one (65,11,67,5897))))) (.bin (.bin (.one (18,11,67,13267)) (.one (14,11,67,14741))) (.bin (.one (3242,11,89,3917)) (.bin (.one (26,11,89,9791)) (.one (8,11,89,17623))))))) (.bin (.bin (.bin (.bin (.one (49,11,331,7283)) (.one (14,11,661,14543))) (.bin (.one (5381,13,53,8269)) (.bin (.one (16,13,53,13781)) (.one (24,13,79,10271))))) (.bin (.bin (.one (10,13,79,16433)) (.one (127,13,131,3407))) (.bin (.one (22,13,443,11519)) (.bin (.one (300,13,911,23687)) (.one (4030,17,103,14009)))))) (.bin (.bin (.bin (.one (3632,17,137,23291)) (.one (1799,17,239,16253))) (.bin (.one (918,17,409,13907)) (.bin (.one (627,19,419,15923)) (.one (10493,23,47,12973))))) (.bin (.bin (.one (2303,23,139,19183)) (.bin (.one (982,23,277,12743)) (.one (6426,29,59,10267)))) (.bin (.one (2570,37,149,11027)) (.bin (.one (1776,41,83,13613)) (.one (678,43,173,14879))))))))

private lemma edges0_ok : edges0.all edgeOk = true := rfl

private lemma edges0_sum : edges0.sumFst Prod.fst = 24000 := rfl

private def treeE0 : BTree := edges0.toBTree singleEdge

private lemma edges1_ok : edges1.all edgeOk = true := rfl

private lemma edges1_sum : edges1.sumFst Prod.fst = 15113 := rfl

private def treeE1 : BTree := edges1.toBTree singleEdge

private lemma edges2_ok : edges2.all edgeOk = true := rfl

private lemma edges2_sum : edges2.sumFst Prod.fst = 14890 := rfl

private def treeE2 : BTree := edges2.toBTree singleEdge

private lemma edges3_ok : edges3.all edgeOk = true := rfl

private lemma edges3_sum : edges3.sumFst Prod.fst = 17160 := rfl

private def treeE3 : BTree := edges3.toBTree singleEdge

private lemma edges4_ok : edges4.all edgeOk = true := rfl

private lemma edges4_sum : edges4.sumFst Prod.fst = 27427 := rfl

private def treeE4 : BTree := edges4.toBTree singleEdge

private lemma edges5_ok : edges5.all edgeOk = true := rfl

private lemma edges5_sum : edges5.sumFst Prod.fst = 23098 := rfl

private def treeE5 : BTree := edges5.toBTree singleEdge

private lemma edges6_ok : edges6.all edgeOk = true := rfl

private lemma edges6_sum : edges6.sumFst Prod.fst = 11092 := rfl

private def treeE6 : BTree := edges6.toBTree singleEdge

private lemma edges7_ok : edges7.all edgeOk = true := rfl

private lemma edges7_sum : edges7.sumFst Prod.fst = 4876 := rfl

private def treeE7 : BTree := edges7.toBTree singleEdge

private lemma tris0_ok : tris0.all triOk = true := rfl

private lemma tris0_sum : tris0.sumFst Prod.fst = 44296 := rfl

private def treeT0 : BTree := tris0.toBTree singleTri

private lemma tris1_ok : tris1.all triOk = true := rfl

private lemma tris1_sum : tris1.sumFst Prod.fst = 27205 := rfl

private def treeT1 : BTree := tris1.toBTree singleTri

private lemma tris2_ok : tris2.all triOk = true := rfl

private lemma tris2_sum : tris2.sumFst Prod.fst = 25822 := rfl

private def treeT2 : BTree := tris2.toBTree singleTri

private lemma tris3_ok : tris3.all triOk = true := rfl

private lemma tris3_sum : tris3.sumFst Prod.fst = 28621 := rfl

private def treeT3 : BTree := tris3.toBTree singleTri

private lemma tris4_ok : tris4.all triOk = true := rfl

private lemma tris4_sum : tris4.sumFst Prod.fst = 14496 := rfl

private def treeT4 : BTree := tris4.toBTree singleTri

private lemma tris5_ok : tris5.all triOk = true := rfl

private lemma tris5_sum : tris5.sumFst Prod.fst = 34196 := rfl

private def treeT5 : BTree := tris5.toBTree singleTri

private lemma tris6_ok : tris6.all triOk = true := rfl

private lemma tris6_sum : tris6.sumFst Prod.fst = 53296 := rfl

private def treeT6 : BTree := tris6.toBTree singleTri

private lemma tris7_ok : tris7.all triOk = true := rfl

private lemma tris7_sum : tris7.sumFst Prod.fst = 72157 := rfl

private def treeT7 : BTree := tris7.toBTree singleTri

private def treeE01 : BTree := treeE0.merge treeE1
private def treeE23 : BTree := treeE2.merge treeE3
private def treeE45 : BTree := treeE4.merge treeE5
private def treeE67 : BTree := treeE6.merge treeE7
private def treeE03 : BTree := treeE01.merge treeE23
private def treeE47 : BTree := treeE45.merge treeE67
private def treeEAll : BTree := treeE03.merge treeE47

private def treeT01 : BTree := treeT0.merge treeT1
private def treeT23 : BTree := treeT2.merge treeT3
private def treeT45 : BTree := treeT4.merge treeT5
private def treeT67 : BTree := treeT6.merge treeT7
private def treeT03 : BTree := treeT01.merge treeT23
private def treeT47 : BTree := treeT45.merge treeT67
private def treeTAll : BTree := treeT03.merge treeT47

private def covTree : BTree := treeEAll.merge treeTAll

private lemma sumUTree_split4 (t : BTree) :
    sumUTree 14 0 1 t =
      (sumUTree 12 0 4 t.left.left + sumUTree 12 2 4 t.left.right) +
      (sumUTree 12 1 4 t.right.left + sumUTree 12 3 4 t.right.right) := by
  rw [sumUTree_succ 13 0 1 t]
  rw [show 2 * 1 = 2 from rfl, show 0 + 1 = 1 from rfl]
  rw [sumUTree_succ 12 0 2 t.left, sumUTree_succ 12 1 2 t.right]

private lemma sumU_0 : sumUTree 12 0 4 covTree.left.left = 9978 := rfl
private lemma sumU_2 : sumUTree 12 2 4 covTree.left.right = 3485 := rfl
private lemma sumU_1 : sumUTree 12 1 4 covTree.right.left = 3379 := rfl
private lemma sumU_3 : sumUTree 12 3 4 covTree.right.right = 3870 := rfl

private lemma sumU_check : sumUTree 14 0 1 covTree = 20712 := by
  rw [sumUTree_split4 covTree, sumU_0, sumU_2, sumU_1, sumU_3]


private lemma sum_covTree_le {S : Finset ℕ}
    (hS_odd : ∀ q ∈ S, q % 2 = 1 ∧ q < 25013)
    (hS_ind : ∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1) :
    covTree.WF 14 ∧ ∑ q ∈ S, covTree.get 14 (q / 2) ≤ 437745 := by
  have hE : ∀ (d : DTree (ℕ × ℕ × ℕ)) (b : ℕ), d.all edgeOk = true → d.sumFst Prod.fst = b →
      (d.toBTree singleEdge).WF 14 ∧ ∑ q ∈ S, (d.toBTree singleEdge).get 14 (q / 2) ≤ b := by
    intro d b hok hsum
    have h := sum_get_toBTree singleEdge edgeOk Prod.fst (fun _ hx => sum_get_singleEdge hS_odd hS_ind hx) d hok
    rwa [hsum] at h
  have hT : ∀ (d : DTree (ℕ × ℕ × ℕ × ℕ)) (b : ℕ), d.all triOk = true → d.sumFst Prod.fst = b →
      (d.toBTree singleTri).WF 14 ∧ ∑ q ∈ S, (d.toBTree singleTri).get 14 (q / 2) ≤ b := by
    intro d b hok hsum
    have h := sum_get_toBTree singleTri triOk Prod.fst (fun _ hx => sum_get_singleTri hS_odd hS_ind hx) d hok
    rwa [hsum] at h
  have he0 := hE edges0 24000 edges0_ok edges0_sum
  have he1 := hE edges1 15113 edges1_ok edges1_sum
  have he2 := hE edges2 14890 edges2_ok edges2_sum
  have he3 := hE edges3 17160 edges3_ok edges3_sum
  have he4 := hE edges4 27427 edges4_ok edges4_sum
  have he5 := hE edges5 23098 edges5_ok edges5_sum
  have he6 := hE edges6 11092 edges6_ok edges6_sum
  have he7 := hE edges7 4876 edges7_ok edges7_sum
  have ht0 := hT tris0 44296 tris0_ok tris0_sum
  have ht1 := hT tris1 27205 tris1_ok tris1_sum
  have ht2 := hT tris2 25822 tris2_ok tris2_sum
  have ht3 := hT tris3 28621 tris3_ok tris3_sum
  have ht4 := hT tris4 14496 tris4_ok tris4_sum
  have ht5 := hT tris5 34196 tris5_ok tris5_sum
  have ht6 := hT tris6 53296 tris6_ok tris6_sum
  have ht7 := hT tris7 72157 tris7_ok tris7_sum
  have hEAll := sum_get_merge_le (sum_get_merge_le (sum_get_merge_le he0 he1) (sum_get_merge_le he2 he3))
    (sum_get_merge_le (sum_get_merge_le he4 he5) (sum_get_merge_le he6 he7))
  have hTAll := sum_get_merge_le (sum_get_merge_le (sum_get_merge_le ht0 ht1) (sum_get_merge_le ht2 ht3))
    (sum_get_merge_le (sum_get_merge_le ht4 ht5) (sum_get_merge_le ht6 ht7))
  exact sum_get_merge_le hEAll hTAll

private lemma weight_le_req {q : ℕ} (hq3 : 3 ≤ q) (hqlt : q < 25013) :
    (20 : ℚ) * ((25013 : ℚ) / q - 1) ≤ (req q : ℚ) := by
  have hqpos : 0 < q := by omega
  have hqQ : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hqpos
  have hnat : 20 * (25013 - q) ≤ q * req q := by
    dsimp only [req]
    have hdm := Nat.div_add_mod (20 * (25013 - q) + q - 1) q
    have hlt := Nat.mod_lt (20 * (25013 - q) + q - 1) hqpos
    omega
  have hrat : (20 : ℚ) * ((25013 : ℚ) - (q : ℚ)) ≤ (q : ℚ) * (req q : ℚ) := by
    have hcast : ((20 * (25013 - q) : ℕ) : ℚ) ≤ ((q * req q : ℕ) : ℚ) := Nat.cast_le.mpr hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : q ≤ 25013)] at hcast
    simpa using hcast
  have hdiv : (20 : ℚ) * ((25013 : ℚ) - (q : ℚ)) / (q : ℚ) ≤ (req q : ℚ) :=
    (div_le_iff₀ hqQ).mpr (by linarith)
  have heq : (20 : ℚ) * ((25013 : ℚ) / (q : ℚ) - 1) = (20 : ℚ) * ((25013 : ℚ) - (q : ℚ)) / (q : ℚ) := by
    field_simp [hqQ.ne']
  rw [heq]; exact hdiv

private theorem giuga_h1_proof : OMA.R_opg_giugas_conjecture_on_primality_R2_H2_R1.H1 := by
  intro S hS_prime hS_ind
  have hS_odd : ∀ q ∈ S, q % 2 = 1 ∧ q < 25013 := by
    intro q hq
    obtain ⟨hp, h3, hlt⟩ := hS_prime q hq
    refine ⟨?_, hlt⟩
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  obtain ⟨hwf, hcov⟩ := sum_covTree_le hS_odd hS_ind
  have hu_le : ∑ q ∈ S, (req q - covTree.get 14 (q / 2)) ≤ 20712 := by
    let g : ℕ → ℕ := fun i => 2 * i + 1
    have hg_inj : Function.Injective g := fun a b h => by dsimp [g] at h; omega
    have hsub : S ⊆ (Finset.range (2 ^ 14)).image g := by
      intro q hq
      obtain ⟨hodd, hlt⟩ := hS_odd q hq
      refine Finset.mem_image.mpr ⟨q / 2, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp [g]; omega
    have hS_term : ∀ q ∈ S, req q - covTree.get 14 (q / 2) =
        uTermWith (covTree.get 14 (q / 2)) (q / 2) := by
      intro q hq
      obtain ⟨hp, h3, hlt⟩ := hS_prime q hq
      obtain ⟨hodd, _⟩ := hS_odd q hq
      have hqeq : 2 * (q / 2) + 1 = q := by omega
      have hble : Nat.ble 3 q = true := Nat.ble_eq.mpr h3
      have hblt : Nat.blt q 25013 = true := Nat.blt_eq.mpr hlt
      dsimp only [uTermWith]
      rw [hqeq, hble, hblt, isCand_of_prime hp]
      rfl
    have hsum_all : ∑ i ∈ Finset.range (2 ^ 14), uTermWith (covTree.get 14 i) i = 20712 := by
      have h := sumUTree_eq 14 0 1 covTree hwf
      simpa using h.symm.trans sumU_check
    calc ∑ q ∈ S, (req q - covTree.get 14 (q / 2))
        = ∑ q ∈ S, uTermWith (covTree.get 14 (q / 2)) (q / 2) := Finset.sum_congr rfl hS_term
      _ ≤ ∑ q ∈ (Finset.range (2 ^ 14)).image g, uTermWith (covTree.get 14 (q / 2)) (q / 2) :=
          Finset.sum_le_sum_of_subset hsub
      _ = ∑ i ∈ Finset.range (2 ^ 14), uTermWith (covTree.get 14 (g i / 2)) (g i / 2) :=
          Finset.sum_image (fun a _ b _ h => hg_inj h)
      _ = ∑ i ∈ Finset.range (2 ^ 14), uTermWith (covTree.get 14 i) i :=
          Finset.sum_congr rfl fun i _ => by
            have hi : g i / 2 = i := by dsimp [g]; omega
            rw [hi]
      _ = 20712 := hsum_all
  have hreq_le : ∑ q ∈ S, req q ≤ 458457 := by
    calc ∑ q ∈ S, req q
        ≤ ∑ q ∈ S, (covTree.get 14 (q / 2) + (req q - covTree.get 14 (q / 2))) :=
          Finset.sum_le_sum fun q _ => by omega
      _ = (∑ q ∈ S, covTree.get 14 (q / 2)) + ∑ q ∈ S, (req q - covTree.get 14 (q / 2)) :=
          Finset.sum_add_distrib
      _ ≤ 437745 + 20712 := Nat.add_le_add hcov hu_le
      _ = 458457 := rfl
  have h20 : (20 : ℚ) * ∑ q ∈ S, ((25013 : ℚ) / q - 1) ≤ (20 : ℚ) * 22931 := by
    calc (20 : ℚ) * ∑ q ∈ S, ((25013 : ℚ) / q - 1)
        = ∑ q ∈ S, (20 : ℚ) * ((25013 : ℚ) / q - 1) := Finset.mul_sum ..
      _ ≤ ∑ q ∈ S, (req q : ℚ) :=
          Finset.sum_le_sum fun q hq => weight_le_req (hS_prime q hq).2.1 (hS_prime q hq).2.2
      _ = ((∑ q ∈ S, req q : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ (458457 : ℚ) := by exact_mod_cast hreq_le
      _ ≤ (20 : ℚ) * 22931 := by norm_num
  linarith

end GiugaH1Cert

theorem OMA.solution : OMA.R_opg_giugas_conjecture_on_primality_R2_H2_R1.H1 :=
  GiugaH1Cert.giuga_h1_proof
