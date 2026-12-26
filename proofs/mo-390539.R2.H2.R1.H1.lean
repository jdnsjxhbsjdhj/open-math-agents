import OMAReductions.R_mo_390539_R2_H2_R1
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Push
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# The bounded-growth step for simultaneous modular Baranyai colorings

Author: qtyan0721, with OpenAI Codex assistance. Apache-2.0.
Source: https://mathoverflow.net/questions/390539 (Ronald Watro)
Credit: @lightsmite for the statement, @bigdegenenergy for R2,
@snowmanonice for R2.H2.R1 and the five arithmetic lemmas credited below.

This proves the bounded step directly. The uniform escape theorem below
also allows any integer center and needs the coloring only from the tested
level onwards. No conclusion of nonexistence for unbounded growth is claimed.

First a counting obstruction: most edges in a new link must miss a list
at some old endpoint. We then establish both ingredients of this count.
For each bounded old star we use shift operators over a group ring, a
Vandermonde elimination, finite defects, and mixed differences. The interval
hull of dense starts is injective at the old modulus. Finally a nearby
congruent modulus turns its endpoints into lists of missing colors.
-/

namespace MO390539.Local
open OMA.S_mo_390539 Finset

/-- One old star, tested at all later moduli, becomes a single interval
in each residue class up to an arbitrarily small relative error. -/
def H1 : Prop :=
  ∀ k C : ℕ, 2 < k → ∃ D : ℕ, 0 < D ∧ ∀ r : ℕ, 0 < r →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 0 < m →
    ∀ S : Finset ℤ, S.card = M k (k*m) →
    (∀ y ∈ S, y.natAbs ≤ C * M k (k*m)) →
    (∀ t : ℕ, m ≤ t → Set.InjOn (fun y : ℤ => y % (M k (k*t) : ℤ)) (↑S)) →
    ∃ (lo hi : ℤ → ℤ) (E : Finset ℤ), r * E.card ≤ M k (k*m) ∧
      ∀ y : ℤ, y ∉ E → (y ∈ S ↔ lo (y % (D : ℤ)) ≤ y ∧ y < hi (y % (D : ℤ)))

/-- Transfer for one almost interval-shaped transversal. The partition of
the new palette is common to every such set. Only the lists and exceptions
depend on S. No constraint at intermediate or more distant moduli is used. -/
def H2 : Prop :=
  ∀ k C D : ℕ, 2 < k → 0 < D → ∃ r m₀ : ℕ, 0 < r ∧ ∀ m ≥ m₀,
    ∃ (n K H e : ℕ) (I : Finset ℕ) (bin : ℤ → ℕ) (bucket : ℕ → Finset ℤ),
    0 < m ∧ m < n ∧ 0 < K ∧
    (4*K)^2 * H ≤ (k*m).choose (k-1) ∧
    4 * (k*m*e) < (k*n-k*m) * (3 * (k*m).choose (k-1)) ∧
    (∀ i ∈ I, (bucket i).card ≤ H) ∧
    (∀ x : ℤ, 0 ≤ x → x < (M k (k*n) : ℤ) → bin x ∈ I ∧ x ∈ bucket (bin x)) ∧
    ∀ S : Finset ℤ, S.card = M k (k*m) →
    (∀ y ∈ S, y.natAbs ≤ C * M k (k*m)) →
    Set.InjOn (fun y : ℤ => y % (M k (k*m) : ℤ)) (↑S) →
    (∃ (lo hi : ℤ → ℤ) (E : Finset ℤ), r * E.card ≤ M k (k*m) ∧
      ∀ y : ℤ, y ∉ E → (y ∈ S ↔ lo (y % (D : ℤ)) ≤ y ∧ y < hi (y % (D : ℤ)))) →
    ∃ (L : Finset ℕ) (F : Finset ℤ), L.card ≤ K ∧ F.card ≤ e ∧
      ∀ x : ℤ, 0 ≤ x → x < (M k (k*n) : ℤ) →
        (∀ y ∈ S, y % (M k (k*n) : ℤ) ≠ x) → bin x ∉ L → x ∈ F

/-- Probability that all q elements sampled without replacement belong
to a prescribed s-set is at most the square of the relative size. -/
theorem square_sample {q n s : ℕ} (hq : 2 ≤ q) (hs : s ≤ n) :
    n^2 * s.choose q ≤ s^2 * n.choose q := by
  by_cases lt : s < q
  · rw [Nat.choose_eq_zero_of_lt lt, mul_zero]
    exact Nat.zero_le _
  have h (x : ℕ) (hx : q ≤ x) :
      x*(x-1)*(x-2).choose (q-2) = x.choose q * q * (q-1) := by
    have e := Nat.add_one_mul_choose_eq (x-2) (q-2)
    rw [show x-2+1=x-1 by omega,show q-2+1=q-1 by omega] at e
    have f := Nat.add_one_mul_choose_eq (x-1) (q-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ x),Nat.sub_add_cancel (by omega : 1 ≤ q)] at f
    rw [Nat.mul_assoc,e,←Nat.mul_assoc,f]
  have sn : n*(s-1) ≤ s*(n-1) := by
    have e : s-1+1=s := by omega
    have f : n-1+1=n := by omega
    linarith only [hs,congrArg (n * ·) e,congrArg (s * ·) f]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q*(q-1) by
    exact Nat.mul_pos (by omega) (by omega))
  calc
    n^2 * s.choose q * (q*(q-1)) =
        (n*s) * (n*(s-1)) * (s-2).choose (q-2) := by
          rw [mul_assoc (n^2),← mul_assoc (s.choose q),← h s (by omega)]
          ring
    _ ≤ (n*s) * (s*(n-1)) * (n-2).choose (q-2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ sn)
        (Nat.choose_le_choose _ (Nat.sub_le_sub_right hs _))
    _ = s^2 * n.choose q * (q*(q-1)) := by
      rw [mul_assoc (s^2),← mul_assoc (n.choose q),← h n (by omega)]
      ring

/-- A bucket can be rare in the vertex lists, or scarce in the palette. -/
theorem one_bin {q n s c K H : ℕ} (hq : 2 ≤ q) (hs : s ≤ n)
    (hn : 0 < n) (cap : c ≤ H) (sub : c ≤ s.choose q)
    (small : (4*K)^2 * H ≤ n.choose q) :
    4*K*n*c ≤ s * n.choose q := by
  by_cases h : 4*K*s ≤ n
  · apply Nat.le_of_mul_le_mul_left _ hn
    calc
      n*(4*K*n*c) = 4*K*(n^2*c) := by ring
      _ ≤ 4*K*(s^2*n.choose q) :=
        Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ sub).trans (square_sample hq hs))
      _ = (4*K*s)*(s*n.choose q) := by ring
      _ ≤ n*(s*n.choose q) := Nat.mul_le_mul_right _ h
  · calc
      4*K*n*c ≤ 4*K*(4*K*s)*H :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) cap
      _ = s*((4*K)^2*H) := by ring
      _ ≤ s*n.choose q := Nat.mul_le_mul_left _ small

/-- Each q-set is given one bin. Count the q-sets whose bin occurs
on the list of every one of their elements. -/
theorem list_bound {q K H : ℕ} (hq : 2 ≤ q) (pk : 0 < K)
    (S I : Finset ℕ) (L : ℕ → Finset ℕ) (col : Finset ℕ → ℕ)
    (G : Finset (Finset ℕ)) (pn : 0 < S.card)
    (sizes : ∀ v ∈ S, (L v).card ≤ K)
    (sets : ∀ e ∈ G, e ⊆ S ∧ e.card = q)
    (maps : ∀ e ∈ G, col e ∈ I)
    (good : ∀ e ∈ G, ∀ v ∈ e, col e ∈ L v)
    (cap : ∀ i ∈ I, (G.filter fun e => col e = i).card ≤ H)
    (small : (4*K)^2 * H ≤ S.card.choose q) :
    4*G.card ≤ S.card.choose q := by
  classical
  let U (i : ℕ) := S.filter (fun v => i ∈ L v)
  have tot : ∑ i ∈ I, (U i).card ≤ S.card*K := by
    simp only [U,card_filter]
    rw [sum_comm]
    apply le_trans (b := ∑ _v ∈ S, K)
    · apply sum_le_sum
      intro v hv
      rw [← card_filter]
      exact (card_le_card (show I.filter (fun i => i ∈ L v) ⊆ L v from
        fun _ hi => (mem_filter.mp hi).2)).trans (sizes v hv)
    · simp
  have per (i : ℕ) (hi : i ∈ I) :
      4*K*S.card*(G.filter fun e => col e = i).card ≤ (U i).card*S.card.choose q := by
    apply one_bin hq (card_filter_le _ _) pn (cap i hi) _ small
    rw [← card_powersetCard]
    apply card_le_card
    intro e he
    obtain ⟨hg,ec⟩ := mem_filter.mp he
    obtain ⟨sub,num⟩ := sets e hg
    exact mem_powersetCard.mpr ⟨fun v hv => mem_filter.mpr
      ⟨sub hv,ec ▸ good e hg v hv⟩,num⟩
  have cc : G.card = ∑ i ∈ I, (G.filter fun e => col e = i).card :=
    card_eq_sum_card_fiberwise (f:=col) (fun e he => maps e he)
  have sum := sum_le_sum per
  rw [← mul_sum,← sum_mul,← cc] at sum
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pn pk)
  rw [show S.card*K*(4*G.card)=4*K*S.card*G.card by ring]
  exact sum.trans (Nat.mul_le_mul_right _ tot)

theorem count_misses (T : Finset (Finset ℕ)) (tag : Finset ℕ → ℕ)
    (L : ℕ → Finset ℕ)
    (good : 4 * (T.filter fun e => ∀ v ∈ e, tag e ∈ L v).card ≤ T.card) :
    3*T.card ≤ 4*∑ e ∈ T, (e.filter fun v => tag e ∉ L v).card := by
  classical
  let U := T.filter fun e => ∀ v ∈ e, tag e ∈ L v
  have bd : T.card ≤ U.card + ∑ e ∈ T, (e.filter fun v => tag e ∉ L v).card := by
    unfold U
    rw [card_filter, ← sum_add_distrib]
    calc
      T.card = ∑ _e ∈ T, (1:ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro e _
        by_cases h : ∀ v ∈ e, tag e ∈ L v
        · rw [if_pos h]; omega
        · rw [if_neg h,zero_add]
          push Not at h
          obtain ⟨v,hv,hn⟩ := h
          exact card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,hn⟩⟩
  change 4 * U.card ≤ T.card at good
  omega

/-- Convert a set of vertices to a tuple and use the LTS predicate. -/
private lemma same_edge {k N : ℕ} {f : (Fin k → ℕ) → ℤ}
    (hc : IsColoring k N f) (g : Finset ℕ → Fin k → ℕ)
    (hg : ∀ a : Finset ℕ, a.card = k → StrictMono (g a) ∧ Set.range (g a) = ↑a)
    {a b : Finset ℕ} {v : ℕ} (ca : a.card = k) (cb : b.card = k)
    (ba : ∀ i ∈ a, i < N) (bb : ∀ i ∈ b, i < N) (va : v ∈ a) (vb : v ∈ b)
    (eq : f (g a) % (M k N : ℤ) = f (g b) % (M k N : ℤ)) : a = b := by
  obtain ⟨sa,ra⟩ := hg a ca
  obtain ⟨sb,rb⟩ := hg b cb
  have bound (c : Finset ℕ) (rc : Set.range (g c) = ↑c)
      (bc : ∀ i ∈ c, i < N) (j : Fin k) : g c j < N := by
    apply bc
    change g c j ∈ (↑c : Set ℕ)
    rw [← rc]
    exact ⟨j,rfl⟩
  rcases hc _ _ sa sb (bound a ra ba) (bound b rb bb) eq with h|h
  · apply Finset.coe_injective
    rw [← ra,← rb,h]
  · rw [ra,rb] at h
    exact (Set.disjoint_left.mp h va vb).elim

private lemma palette_eq {k m : ℕ} (hk : 2 < k) (hm : 0 < m) :
    M k (k*m) = (k*m-1).choose (k-1) := by
  have hn : 0 < k*m := by positivity
  have e := Nat.add_one_mul_choose_eq (k*m-1) (k-1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel (show 1 ≤ k by omega)] at e
  unfold M
  apply Nat.div_eq_of_eq_mul_right hn
  exact (mul_comm _ _).trans e.symm

/- This double count does not involve the arithmetic of the moduli. -/
private lemma across_links (S W I : Finset ℕ) {q K H e : ℕ}
    (hq : 2 ≤ q) (pn : 0 < S.card) (pk : 0 < K)
    (L : ℕ → Finset ℕ) (sizes : ∀ v ∈ S, (L v).card ≤ K)
    (bin : ℤ → ℕ) (bucket : ℕ → Finset ℤ) (hs : ∀ i ∈ I, (bucket i).card ≤ H)
    (c : ℕ → Finset ℕ → ℤ)
    (codes : ∀ w ∈ W, ∀ a ∈ S.powersetCard q, bin (c w a) ∈ I ∧ c w a ∈ bucket (bin (c w a)))
    (ix : ∀ w ∈ W, Set.InjOn (c w) (↑(S.powersetCard q)))
    (miss : ∀ v ∈ S, (((W ×ˢ S.powersetCard q).filter fun p =>
       v ∈ p.2 ∧ bin (c p.1 p.2) ∉ L v)).card ≤ e)
    (small : (4*K)^2 * H ≤ S.card.choose q) :
    W.card * (3 * S.card.choose q) ≤ 4 * (S.card*e) := by
  classical
  let T := S.powersetCard q
  let cost (w : ℕ) (a : Finset ℕ) := (a.filter fun v => bin (c w a) ∉ L v).card
  have lo (w : ℕ) (hw : w ∈ W) :
      3 * S.card.choose q ≤ 4 * ∑ a ∈ T, cost w a := by
    let G := T.filter (fun a => ∀ v ∈ a, bin (c w a) ∈ L v)
    have cap (i : ℕ) (hi : i ∈ I) :
        (G.filter (fun a => bin (c w a) = i)).card ≤ H := by
      let U := G.filter (fun a => bin (c w a) = i)
      have sub : U ⊆ T := fun _ ha => (mem_filter.mp (mem_filter.mp ha).1).1
      have im : U.image (c w) ⊆ bucket i := by
        intro z hz
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
        rw [← (mem_filter.mp ha).2]
        exact (codes w hw a (sub ha)).2
      have sz : (U.image (c w)).card = U.card :=
        card_image_of_injOn (fun _ ha _ hb h => ix w hw (sub ha) (sub hb) h)
      exact sz ▸ (card_le_card im).trans (hs i hi)
    have good : 4*G.card ≤ S.card.choose q :=
      list_bound hq pk S I L (fun a => bin (c w a)) G pn sizes
        (fun _ ha => mem_powersetCard.mp (mem_filter.mp ha).1)
        (fun a ha => (codes w hw a (mem_filter.mp ha).1).1)
        (fun _ ha => (mem_filter.mp ha).2) cap small
    have tc : T.card = S.card.choose q := card_powersetCard _ _
    rw [← tc] at good ⊢
    exact count_misses T (fun a => bin (c w a)) L good
  have up : (∑ w ∈ W, ∑ a ∈ T, cost w a) ≤ S.card*e := by
    rw [← sum_product']
    have h : ∀ p ∈ W ×ˢ T, cost p.1 p.2 =
        (S.filter fun v => v ∈ p.2 ∧ bin (c p.1 p.2) ∉ L v).card := by
      intro p hp
      have sub := (mem_powersetCard.mp (mem_product.mp hp).2).1
      unfold cost
      congr 1
      ext v
      simp only [mem_filter]
      exact ⟨fun h => ⟨sub h.1,h⟩,fun h => h.2⟩
    rw [sum_congr rfl h]
    simp only [card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _v ∈ S, e := by
        apply sum_le_sum
        intro v hv
        rw [← card_filter]
        exact miss v hv
      _ = _ := by simp
  have h := sum_le_sum lo
  rw [sum_const,smul_eq_mul,← mul_sum] at h
  exact h.trans (Nat.mul_le_mul_left _ up)

set_option maxHeartbeats 1200000 in
theorem combine : H1 → H2 → ∀ k C : ℕ, 2 < k →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ f : (Fin k → ℕ) → ℤ,
    (∀ t ≥ m, IsColoring k (k*t) f) →
    ¬ (∀ a : Fin k → ℕ, StrictMono a → (∀ i, a i < k*m) →
      (f a).natAbs ≤ C*M k (k*m)) := by
  classical
  intro rigid transfer k C hk
  obtain ⟨D,pD,reg⟩ := rigid k C hk
  obtain ⟨r,m₁,pr,pick⟩ := transfer k C D hk pD
  obtain ⟨m₀,approx⟩ := reg r pr
  refine ⟨m₀+m₁+1,?_⟩
  intro m mm f all bounded
  obtain ⟨n,K,H,e,I,bin,bucket,pm,lt,pk,small,gap,hs,grid,lists⟩ := pick m (by omega)
  have pn : 0 < n := pm.trans lt
  have kp : 0 < k*m := by positivity
  have lt' := Nat.mul_lt_mul_of_pos_left lt (show 0 < k by omega)
  have cn := all n lt.le
  have pos : 0 < (M k (k*n) : ℤ) := by
    rw [palette_eq hk pn]
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right (Nat.le_mul_of_pos_right k pn) 1)
  let g (a : Finset ℕ) : Fin k → ℕ :=
    if h : a.card = k then a.orderEmbOfFin h else fun _ => 0
  have hg (a : Finset ℕ) (h : a.card = k) : StrictMono (g a) ∧ Set.range (g a) = ↑a := by
    simp only [g,dif_pos h]
    exact ⟨(orderEmbOfFin a h).strictMono,range_orderEmbOfFin _ _⟩
  let S := range (k*m)
  let W := Ico (k*m) (k*n)
  let T := S.powersetCard (k-1)
  let c (w : ℕ) (a : Finset ℕ) := f (g (insert w a)) % (M k (k*n) : ℤ)
  have hS : S.card = k*m := card_range _
  have hW : W.card = k*n-k*m := Nat.card_Ico _ _
  have sep (w) (hw : w ∈ W) : w ∉ S := by
    exact fun h => Nat.not_lt_of_ge (mem_Ico.mp hw).1 (mem_range.mp h)
  have nw (w) (hw : w ∈ W) (a) (ha : a ∈ T) : w ∉ a :=
    fun h => sep w hw ((mem_powersetCard.mp ha).1 h)
  have sz (w) (hw : w ∈ W) (a) (ha : a ∈ T) : (insert w a).card = k := by
    rw [card_insert_of_notMem (nw w hw a ha),(mem_powersetCard.mp ha).2]; omega
  have bd (w) (hw : w ∈ W) (a) (ha : a ∈ T) : ∀ i ∈ insert w a, i < k*n := by
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact (mem_Ico.mp hw).2
    · exact (mem_range.mp ((mem_powersetCard.mp ha).1 h)).trans lt'
  have ix (w) (hw : w ∈ W) : Set.InjOn (c w) (↑T) := by
    intro a ha b hb eq
    have h := same_edge cn g hg (sz w hw a ha) (sz w hw b hb)
      (bd w hw a ha) (bd w hw b hb) (mem_insert_self _ _) (mem_insert_self _ _) eq
    simpa only [erase_insert (nw w hw a ha),erase_insert (nw w hw b hb)] using
      congrArg (fun x : Finset ℕ => x.erase w) h
  have per (v : ℕ) (hv : v ∈ S) :
      ∃ L : Finset ℕ, L.card ≤ K ∧
      ((W ×ˢ T).filter (fun p => v ∈ p.2 ∧ bin (c p.1 p.2) ∉ L)).card ≤ e := by
    let U := (S.erase v).powersetCard (k-1)
    let y (a : Finset ℕ) := f (g (insert v a))
    let Z := U.image y
    have nv (a) (ha : a ∈ U) : v ∉ a :=
      fun h => (mem_erase.mp ((mem_powersetCard.mp ha).1 h)).1 rfl
    have sc (a) (ha : a ∈ U) : (insert v a).card = k := by
      rw [card_insert_of_notMem (nv a ha),(mem_powersetCard.mp ha).2]; omega
    have sub (a) (ha : a ∈ U) : insert v a ⊆ S :=
      insert_subset hv (Subset.trans (mem_powersetCard.mp ha).1 (erase_subset _ _))
    have bc (t) (ht : m ≤ t) (a) (ha : a ∈ U) : ∀ i ∈ insert v a, i < k*t :=
      fun _ hi => (mem_range.mp (sub a ha hi)).trans_le (Nat.mul_le_mul_left _ ht)
    have inj (t) (ht : m ≤ t) (a) (ha : a ∈ U) (b) (hb : b ∈ U)
        (he : y a % (M k (k*t) : ℤ) = y b % (M k (k*t) : ℤ)) : a = b := by
      have ct := all t ht
      have h := same_edge ct g hg (sc a ha) (sc b hb) (bc t ht a ha) (bc t ht b hb)
        (mem_insert_self _ _) (mem_insert_self _ _) he
      simpa only [erase_insert (nv a ha),erase_insert (nv b hb)] using
        congrArg (fun x : Finset ℕ => x.erase v) h
    have iz (t) (ht : m ≤ t) :
        Set.InjOn (fun x : ℤ => x % (M k (k*t) : ℤ)) (↑Z) := by
      intro x hx x' hx' eq
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx'
      exact congrArg y (inj t ht a ha b hb eq)
    have card : Z.card = M k (k*m) := by
      have hi : Set.InjOn y (↑U) := fun a ha b hb h =>
        inj m le_rfl a ha b hb (congrArg (fun x => x % (M k (k*m) : ℤ)) h)
      unfold Z U
      rw [card_image_of_injOn hi, card_powersetCard, card_erase_of_mem hv, hS, palette_eq hk pm]
    have ht : ∀ x ∈ Z, x.natAbs ≤ C * M k (k*m) := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨sm,ra⟩ := hg _ (sc a ha)
      apply bounded _ sm
      intro i
      apply bc m le_rfl a ha
      change g (insert v a) i ∈ (↑(insert v a) : Set ℕ)
      rw [← ra]
      exact ⟨i,rfl⟩
    obtain ⟨L,F,ls,fs,cover⟩ := lists Z card ht (iz m le_rfl) (approx m (by omega) pm Z card ht iz)
    let U' := (W ×ˢ T).filter (fun p => v ∈ p.2 ∧ bin (c p.1 p.2) ∉ L)
    let color (p : ℕ × Finset ℕ) := c p.1 p.2
    have map : U'.image color ⊆ F := by
      intro z hz
      obtain ⟨⟨w,a⟩,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨h,va,no⟩ := mem_filter.mp hp
      obtain ⟨hw,ha⟩ := mem_product.mp h
      refine cover (c w a) (Int.emod_nonneg _ pos.ne') (Int.emod_lt_of_pos _ pos) ?_ no
      intro x hx eq
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      have h := same_edge cn g hg (sc b hb) (sz w hw a ha) (bc n lt.le b hb)
        (bd w hw a ha) (mem_insert_self v b) (mem_insert_of_mem va) eq
      exact sep w hw (sub b hb (h.symm ▸ mem_insert_self w a))
    have ci : Set.InjOn color (↑U') := by
      rintro ⟨w,a⟩ hp ⟨w',a'⟩ hp' eq
      obtain ⟨h,va,_⟩ := mem_filter.mp hp
      obtain ⟨h',va',_⟩ := mem_filter.mp hp'
      obtain ⟨hw,ha⟩ := mem_product.mp h
      obtain ⟨hw',ha'⟩ := mem_product.mp h'
      have h := same_edge cn g hg (sz w hw a ha) (sz w' hw' a' ha')
        (bd w hw a ha) (bd w' hw' a' ha')
        (mem_insert_of_mem va) (mem_insert_of_mem va') eq
      have ww : w = w' := by
        have h' : w ∈ insert w' a' := h ▸ mem_insert_self w a
        exact (mem_insert.mp h').resolve_right (nw w hw a' ha')
      subst w'
      exact Prod.ext rfl (ix w hw ha ha' eq)
    refine ⟨L,ls,?_⟩
    change U'.card ≤ e
    rw [← card_image_of_injOn ci]
    exact (card_le_card map).trans fs
  have per' (v : ℕ) :
      ∃ L : Finset ℕ, v ∈ S → L.card ≤ K ∧
      ((W ×ˢ T).filter (fun p => v ∈ p.2 ∧ bin (c p.1 p.2) ∉ L)).card ≤ e := by
    by_cases hv : v ∈ S
    · obtain ⟨L,h⟩ := per v hv
      exact ⟨L,fun _ => h⟩
    · exact ⟨∅,fun h => (hv h).elim⟩
  choose L hL using per'
  have final := across_links S W I (q:=k-1) (H:=H) (e:=e) (by omega) (hS.symm ▸ kp)
    pk L (fun v hv => (hL v hv).1) bin bucket hs c
    (fun w _ a _ => grid _ (Int.emod_nonneg _ pos.ne') (Int.emod_lt_of_pos _ pos))
    ix (fun v hv => (hL v hv).2) (by rw [hS]; exact small)
  rw [hS,hW] at final
  exact gap.not_ge final

end MO390539.Local

/-!
MO390539. Finite shift rigidity over a commutative ring, allowing
zero divisors and arbitrary module coefficients. qtyan0721, AI-assisted.

Given a finite family of compatible tilings, a distinguished difference
operator d vanishes on every tile if every nonzero element of dV sees
at least as many different translates as there are tiles.
-/

namespace MO390539.ShiftRigidity
open Finset
variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [Fintype I] {C : ℕ}

/-- The adjugate argument for a homogeneous system over a module.
No cancellation by a potentially singular determinant is used. -/
theorem adjugate_zero (M : Matrix (Fin C) (Fin C) R) (v : Fin C → V)
    (rows : ∀ i, ∑ j, M i j • v j = 0) (k : Fin C) : M.det • v k = 0 := by
  have h : ∑ j, (M.adjugate * M) k j • v j = 0 := by
    simp only [Matrix.mul_apply,sum_smul,mul_smul]
    rw [sum_comm]
    simp_rw [← Finset.smul_sum,rows,smul_zero,sum_const_zero]
  rw [Matrix.adjugate_mul] at h
  simpa [Matrix.smul_apply, Matrix.one_apply,ite_smul] using h

omit [Fintype I] in
/-- Product persistence. At a maximal annihilator, multiplying by
any non-vanishing translated difference preserves all other non-vanishing
translated differences. -/
theorem persistent_product (coeff : I → R) {x : V} (nonzero : x ≠ 0)
    (maxker : ∀ (a : R), a • x ≠ 0 → ∀ e : I,
      (coeff e : R) • (a • x) = 0 → (coeff e : R) • x = 0)
    (S : Finset I) (active : ∀ i ∈ S, (coeff i : R) • x ≠ 0) :
    (∏ i ∈ S, (coeff i : R)) • x ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [prod_insert hi,mul_smul]
    intro h
    exact active i (mem_insert_self _ _)
      (maxker _ (ih fun j hj => active j (mem_insert_of_mem hj)) i h)

theorem maximal_annihilator (a : I → R) {x : V} (hx : x ≠ 0) :
    ∃ b : R, b • x ≠ 0 ∧ ∀ d : R, d • (b • x) ≠ 0 →
      ∀ i, a i • (d • (b • x)) = 0 → a i • (b • x) = 0 := by
  classical
  let ker (y : V) := univ.filter fun i => a i • y = 0
  let family := (univ : Finset I).powerset.filter
    fun s => ∃ b : R, b • x ≠ 0 ∧ ker (b • x) = s
  have ne : family.Nonempty := by
    refine ⟨ker x,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),1,?_,?_⟩⟩
    · simpa
    · rw [one_smul]
  obtain ⟨s,hs,top⟩ := exists_max_image family Finset.card ne
  obtain ⟨b,hb,rfl⟩ := (mem_filter.mp hs).2
  refine ⟨b,hb,?_⟩
  intro d hd i hi
  have sub : ker (b • x) ⊆ ker (d • (b • x)) := by
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [smul_comm, (mem_filter.mp hj).2,smul_zero]
  have cap := top (ker (d • (b • x))) (mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _),d*b,by rwa [mul_smul],by rw [mul_smul]⟩)
  have he := eq_of_subset_of_card_le sub cap
  have mem : i ∈ ker (b • x) := he.symm ▸ (show i ∈ ker (d • (b • x)) from
    mem_filter.mpr ⟨mem_univ i,hi⟩)
  exact (mem_filter.mp mem).2

/-- A homogeneous Vandermonde system has no component in the image
of a distinguished difference d if dV can be separated by C translates. -/
theorem rigidity (a : I → R) (d : R) (v : Fin C → V)
    (sep : ∀ w : V, d • w ≠ 0 → ∃ s : Fin C → I,
      Function.Injective (fun i => a (s i) • (d • w)))
    (eq : ∀ i, ∑ j : Fin C, a i ^ j.val • v j = 0) :
    ∀ j, d • v j = 0 := by
  classical
  intro j
  by_contra h
  let e (q : I × I) := a q.2 - a q.1
  obtain ⟨b,hb,maxker⟩ := maximal_annihilator e h
  let x := b • (d • v j)
  have hx : x ≠ 0 := hb
  have he : d • (b • v j) = x := smul_comm d b (v j)
  obtain ⟨s,hs⟩ := sep _ (he.symm ▸ hx)
  rw [he] at hs
  let u (i : Fin C) := a (s i)
  have detzero : (Matrix.vandermonde u).det • v j = 0 :=
    adjugate_zero _ v (fun i => by simp only [Matrix.vandermonde_apply]; exact eq (s i)) j
  have killed : (Matrix.vandermonde u).det • x = 0 := by
    unfold x
    rw [smul_comm _ b,smul_comm _ d,detzero,smul_zero,smul_zero]
  let D := univ.sigma (fun i : Fin C => Ioi i)
  let c (q : Σ _ : Fin C, Fin C) := u q.2 - u q.1
  have alive : (∏ q ∈ D, c q) • x ≠ 0 := by
    apply persistent_product c hx
    · intro r hr q eqr
      exact maxker r hr (s q.1,s q.2) eqr
    · intro q hq
      have hl : q.1 < q.2 := mem_Ioi.mp (mem_sigma.mp hq).2
      unfold c
      rw [sub_smul,sub_ne_zero]
      exact fun eq' => (ne_of_lt hl) (hs eq'.symm)
  unfold D at alive
  rw [prod_sigma] at alive
  rw [Matrix.det_vandermonde] at killed
  exact alive killed

/-- At least C distinct values, or a fiber containing q+1 points. -/
theorem distinct_or_repeated {W : Type*} (f : I → W) {q : ℕ}
    (size : (C - 1) * q < Fintype.card I) :
    (∃ s : Fin C → I, Function.Injective (fun i => f (s i))) ∨
    (∃ s : Fin (q+1) → I, Function.Injective s ∧ ∀ i, f (s i) = f (s 0)) := by
  classical
  let t := univ.image f
  by_cases many : C ≤ t.card
  · left
    have le : Fintype.card (Fin C) ≤ Fintype.card t := by simpa using many
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
    have h : ∀ i, ∃ u, f u = (e i).val := by
      intro i
      obtain ⟨u,_,hu⟩ := Finset.mem_image.mp (e i).property
      exact ⟨u,hu⟩
    choose s hs using h
    refine ⟨s,fun i j hij => e.injective (Subtype.ext ?_)⟩
    rw [← hs i,← hs j]
    exact hij
  right
  let b (y : W) := univ.filter fun i => f i = y
  have big : ∃ y ∈ t, q < (b y).card := by
    by_contra! h
    have hmap : Set.MapsTo f ↑(univ : Finset I) ↑t :=
      fun i hi => mem_image_of_mem _ hi
    have count := card_eq_sum_card_fiberwise hmap
    apply (not_le_of_gt size)
    rw [← card_univ,count]
    calc
      _ ≤ t.card • q := sum_le_card_nsmul t (fun y => (b y).card) q h
      _ ≤ _ := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right q (by omega)
  obtain ⟨y,_,hy⟩ := big
  have le : Fintype.card (Fin (q+1)) ≤ Fintype.card (b y) := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact hy
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  refine ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij),?_⟩
  intro i
  exact (mem_filter.mp (e i).property).2.trans (mem_filter.mp (e 0).property).2.symm

/-- Reduction to finite interpolation and the absence of nontrivial
second order fixed points. -/
theorem rigidity_of_repetitions (a : I → R) (d : R) (v : Fin C → V)
    {q : ℕ} (size : (C - 1) * q < Fintype.card I)
    (repetitions : ∀ (x : V) (s : Fin (q+1) → I), Function.Injective s →
      (∀ i, a (s i) • x = a (s 0) • x) → d • x = 0)
    (second : ∀ w : V, d • (d • w) = 0 → d • w = 0)
    (eq : ∀ i, ∑ j : Fin C, a i ^ j.val • v j = 0) :
    ∀ j, d • v j = 0 := by
  apply rigidity a d v _ eq
  intro w hw
  obtain good | ⟨s,hs,rep⟩ := distinct_or_repeated (fun i => a i • (d • w)) size
  · exact good
  exact (hw (second w (repetitions _ s hs rep))).elim

end MO390539.ShiftRigidity

/-!
Finite polynomial shift rigidity. The interpolation coefficients can live
in any additive abelian group, including a product of copies of the integers.
The uniform denominator below is for ease of proof, not for optimal size.
-/

namespace MO390539.ShiftRigidity
open Finset
variable {M R V : Type*} [AddCommGroup M] [CommRing R] [AddCommGroup V] [Module R V]
  {L q C : ℕ}

def sampleDet (s : Fin (q+1) ↪ Fin L) : ℤ :=
  (Matrix.vandermonde (fun i => ((s i).val : ℤ))).det

noncomputable def denominator (q L : ℕ) : ℤ :=
  ∏ s : Fin (q+1) ↪ Fin L, sampleDet s

theorem denominator_ne_zero (q L : ℕ) : denominator q L ≠ 0 := by
  unfold denominator
  apply prod_ne_zero_iff.mpr
  intro s _
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j hij
  exact s.injective (Fin.val_injective (Int.ofNat_injective hij))

/-- A positive-degree polynomial constant on q+1 sampled indices has
denominator-torsion coefficients, even over an arbitrary additive group. -/
theorem constant_interpolation (s : Fin (q+1) ↪ Fin L) (c : Fin q → M) (y : M)
    (eq : ∀ i, ∑ j : Fin q, ((s i).val : ℤ) ^ (j.val + 1) • c j = y) :
    denominator q L • (∑ j, c j) = 0 := by
  let v : Fin (q+1) → M := Fin.cons (-y) c
  let m := Matrix.vandermonde (fun i => ((s i).val : ℤ))
  have rows : ∀ i, ∑ j, m i j • v j = 0 := by
    intro i
    rw [Fin.sum_univ_succ]
    simp only [v,m,Matrix.vandermonde_apply,Fin.cons_zero,Fin.val_zero,
      pow_zero,one_smul,Fin.cons_succ,Fin.val_succ,eq i,neg_add_cancel]
  have div : m.det ∣ denominator q L :=
    dvd_prod_of_mem sampleDet (mem_univ s)
  obtain ⟨z,hz⟩ := div
  rw [hz,mul_comm,mul_smul,Finset.smul_sum]
  have killed : ∀ j, m.det • c j = 0 := by
    intro j
    simpa [v] using adjugate_zero m v rows j.succ
  simp [killed]

def periods (T : M → R) (zero : T 0 = 1)
    (add : ∀ a b, T (a + b) = T a * T b) (x : V) : AddSubgroup M where
  carrier := {a | T a • x = x}
  zero_mem' := by simp [zero]
  add_mem' := by
    intro a b ha hb
    change T a • x = x at ha
    change T b • x = x at hb
    change T (a + b) • x = x
    rw [add,mul_smul,hb,ha]
  neg_mem' := by
    intro a ha
    change T a • x = x at ha
    change T (-a) • x = x
    calc
      _ = T (-a) • (T a • x) := congrArg (T (-a) • ·) ha.symm
      _ = x := by rw [← mul_smul,← add,neg_add_cancel,zero,one_smul]

/-- If rP(i) = c₁ i + ... + c_q i^q and q+1 shifts T(P(i)) agree
on x, then T(D r P(1)) fixes x, for a nonzero D depending only on q,L. -/
theorem period_interpolation (T : M → R) (zero : T 0 = 1)
    (add : ∀ a b, T (a + b) = T a * T b)
    (P : Fin L → M) (r : ℤ) (c : Fin q → M)
    (poly : ∀ i, r • P i = ∑ j, (i.val : ℤ) ^ (j.val+1) • c j)
    (x : V) (s : Fin (q+1) ↪ Fin L)
    (eq : ∀ i, T (P (s i)) • x = T (P (s 0)) • x) :
    (T (denominator q L • (∑ j, c j)) - 1) • x = 0 := by
  let H := periods T zero add x
  let f := QuotientAddGroup.mk' H
  have equal : ∀ i, f (P (s i)) = f (P (s 0)) := by
    intro i
    apply QuotientAddGroup.eq.mpr
    change T (-P (s i) + P (s 0)) • x = x
    rw [add,mul_smul,← eq i,← mul_smul,← add,neg_add_cancel,zero,one_smul]
  have aux : ∀ i, ∑ j : Fin q, ((s i).val : ℤ) ^ (j.val + 1) • f (c j)
      = f (r • P (s 0)) := by
    intro i
    have h := congrArg f (poly (s i))
    simp only [map_sum,map_zsmul,equal i] at h
    rw [map_zsmul]
    exact h.symm
  have hp : f (denominator q L • ∑ j, c j) = 0 := by
    rw [map_zsmul,map_sum]
    exact constant_interpolation s (fun j => f (c j)) _ aux
  have per : (denominator q L • ∑ j, c j) ∈ H := QuotientAddGroup.eq_zero_iff _ |>.mp hp
  rw [sub_smul,one_smul,sub_eq_zero]
  exact per

/-- Polynomial shifts in a commutative ring.
All interpolation, separation and determinant steps are internal. -/
theorem polynomial_rigidity (T : M → R) (zero : T 0 = 1)
    (add : ∀ a b, T (a + b) = T a * T b)
    (P : Fin L → M) (r : ℤ) (c : Fin q → M)
    (poly : ∀ i, r • P i = ∑ j, (i.val : ℤ) ^ (j.val+1) • c j)
    (v : Fin C → V) (size : (C - 1) * q < L)
    (second : ∀ (t : M) (w : V), (T t - 1) • ((T t - 1) • w) = 0 →
      (T t - 1) • w = 0)
    (eq : ∀ i, ∑ j : Fin C, T (P i) ^ j.val • v j = 0) :
    ∀ j, (T (denominator q L • ∑ k, c k) - 1) • v j = 0 := by
  apply rigidity_of_repetitions (q := q) (fun i => T (P i)) _ v
    (by simpa using size) _ (second _) eq
  intro x s hs rep
  exact period_interpolation T zero add P r c poly x ⟨s,hs⟩ rep

end MO390539.ShiftRigidity

/-!
MO390539. Exact polynomial rigidity on bounded arrays of integers.
Author: qtyan0721, with OpenAI Codex assistance. Apache-2.0.
-/
namespace MO390539.ShiftRigidity
open Finset
variable {M : Type*} [AddCommGroup M] {L q C : ℕ}

/-- A bounded sequence on a translation orbit cannot have a constant
nonzero first difference. -/
theorem bounded_second (f : M → ℤ) {B : ℕ} (bd : ∀ x, (f x).natAbs ≤ B)
    (t : M) (eq : ∀ x, f (x+t+t) - f (x+t) = f (x+t) - f x) :
    ∀ x, f (x+t) = f x := by
  intro x
  have delta (n : ℕ) : f (x+n • t+t) - f (x+n • t) = f (x+t) - f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul,← add_assoc,eq,ih]
  have line (n : ℕ) : f (x+n • t)-f x = (n : ℤ) * (f (x+t)-f x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul,← ih,← delta n]
      omega
  by_contra ne
  have pos : 0 < (f (x+t)-f x).natAbs := by omega
  have h := congrArg Int.natAbs (line (2*B+1))
  rw [Int.natAbs_mul,Int.natAbs_natCast] at h
  have hi := (Int.natAbs_sub_le (f (x+(2*B+1) • t)) (f x)).trans
    (Nat.add_le_add (bd _) (bd _))
  exact (not_le_of_gt (show B+B < 2*B+1 by omega))
    ((Nat.le_mul_of_pos_right (2*B+1) pos).trans (h ▸ hi))

def bdArray (M : Type*) [AddCommGroup M] : AddSubgroup (M → ℤ) where
  carrier := {f | ∃ B : ℕ, ∀ x, (f x).natAbs ≤ B}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro a b ⟨A,ha⟩ ⟨B,hb⟩
    exact ⟨A+B, fun x => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ha x) (hb x))⟩
  neg_mem' := by
    rintro a ⟨A,ha⟩
    exact ⟨A,fun x => by simp [ha x]⟩

def shift (t : M) : Module.End ℤ (bdArray M) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun f => ⟨fun x => f.val (x+t),by
      obtain ⟨B,h⟩ := f.property
      exact ⟨B,fun x => h (x+t)⟩⟩
    map_zero' := rfl
    map_add' := by intros; rfl
  }

def shiftHom (M : Type*) [AddCommGroup M] :
    Multiplicative M →* Module.End ℤ (bdArray M) where
  toFun := fun a => shift a.toAdd
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change f.val (x+0) = f.val x
    rw [add_zero]
  map_mul' := by
    intro s t
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change f.val (x+(s.toAdd+t.toAdd)) = f.val (x+s.toAdd+t.toAdd)
    rw [add_assoc]

abbrev ShiftRing (M : Type*) [AddCommGroup M] := MonoidAlgebra ℤ (Multiplicative M)

noncomputable def shiftAlg (M : Type*) [AddCommGroup M] :
    ShiftRing M →ₐ[ℤ] Module.End ℤ (bdArray M) :=
  MonoidAlgebra.lift _ _ _ (shiftHom M)

noncomputable instance bdModule (M : Type*) [AddCommGroup M] :
    Module (ShiftRing M) (bdArray M) := Module.compHom _ (shiftAlg M).toRingHom

noncomputable def T (a : M) : ShiftRing M :=
  MonoidAlgebra.of ℤ (Multiplicative M) (Multiplicative.ofAdd a)

theorem T_zero : T (0 : M) = 1 :=
  map_one (MonoidAlgebra.of ℤ (Multiplicative M))

theorem T_add (a b : M) : T (a+b) = T a * T b :=
  map_mul (MonoidAlgebra.of ℤ (Multiplicative M)) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)

theorem T_nsmul (n : ℕ) (a : M) : T (n • a) = (T a)^n := by
  induction n with
  | zero => rw [zero_smul,T_zero,pow_zero]
  | succ n ih => rw [succ_nsmul,T_add,ih,pow_succ]

theorem T_apply (a : M) (f : bdArray M) (x : M) :
    (T a • f : bdArray M).val x = f.val (x+a) := by
  change ((shiftAlg M (T a)) f).val x = _
  rw [shiftAlg,T,MonoidAlgebra.lift_of]
  rfl

theorem T_second (a : M) (f : bdArray M)
    (h : (T a - 1) • ((T a - 1) • f) = 0) : (T a - 1) • f = 0 := by
  obtain ⟨B,bd⟩ := f.property
  simp only [sub_smul,one_smul,sub_eq_zero] at h ⊢
  apply Subtype.ext
  funext x
  rw [T_apply]
  apply bounded_second _ bd a _ x
  intro y
  have hh := congrArg (fun u : bdArray M => u.val y) h
  change (T a • (T a • f - f) : bdArray M).val y = (T a • f : bdArray M).val y - f.val y at hh
  rw [T_apply] at hh
  change (T a • f : bdArray M).val (y+a) - f.val (y+a) = _ at hh
  rwa [T_apply,T_apply] at hh

/-- A family of bounded homogeneous tilings on an additive abelian
group is periodic at the interpolated shift. -/
theorem bounded_rigidity (P : Fin L → M) (r : ℤ) (c : Fin q → M)
    (poly : ∀ i, r • P i = ∑ j, (i.val : ℤ) ^ (j.val+1) • c j)
    (size : (C-1)*q < L) (v : Fin C → M → ℤ) {B : ℕ}
    (bd : ∀ j x, (v j x).natAbs ≤ B)
    (eq : ∀ i x, ∑ j : Fin C, v j (x+j.val • P i) = 0) :
    ∀ j x, v j (x+denominator q L • ∑ k, c k) = v j x := by
  let w : Fin C → bdArray M := fun j => ⟨v j,B,bd j⟩
  have h : ∀ i, ∑ j : Fin C, T (P i)^j.val • w j = 0 := by
    intro i
    apply Subtype.ext
    funext x
    let ev : bdArray M →+ ℤ := (Pi.evalAddMonoidHom (fun _ : M => ℤ) x).comp
      (bdArray M).subtype
    change ev (∑ j : Fin C, T (P i)^j.val • w j) = 0
    rw [map_sum,← eq i x]
    apply sum_congr rfl
    intro j _
    rw [← T_nsmul]
    exact T_apply _ (w j) x
  have hs := polynomial_rigidity T T_zero T_add P r c poly w size T_second h
  intro j x
  have hh := hs j
  rw [sub_smul,one_smul,sub_eq_zero] at hh
  exact (T_apply _ (w j) x).symm.trans (congrArg (fun u : bdArray M => u.val x) hh)

end MO390539.ShiftRigidity

/-!
MO390539. A finite defect estimate for polynomial families of tilings.
Author: qtyan0721, with OpenAI Codex assistance. Apache-2.0.
-/
namespace MO390539.ShiftRigidity
open Finset Filter
variable {M : Type*} [AddCommGroup M] {L q C : ℕ}

/-- For a fixed shift family, the equations need only be checked on
a finite test set to force a period identity at the origin. -/
theorem finite_test (P : Fin L → M) (r : ℤ) (c : Fin q → M)
    (poly : ∀ i, r • P i = ∑ j, (i.val : ℤ) ^ (j.val+1) • c j)
    (size : (C-1)*q < L) (B : ℕ) :
    ∃ U : Finset M, ∀ v : Fin C → M → ℤ, (∀ j x, (v j x).natAbs ≤ B) →
      (∀ x ∈ U, ∀ i, ∑ j : Fin C, v j (x+j.val • P i) = 0) →
      ∀ j, v j (denominator q L • ∑ k, c k) = v j 0 := by
  classical
  let d := denominator q L • ∑ k, c k
  by_contra bad
  have fail : ∀ U : Finset M, ∃ v : Fin C → M → ℤ, (∀ j x, (v j x).natAbs ≤ B) ∧
      (∀ x ∈ U, ∀ i, ∑ j : Fin C, v j (x+j.val • P i) = 0) ∧
      ¬ (∀ j, v j d = v j 0) := by
    intro U
    by_contra h
    apply bad
    refine ⟨U,fun v bv eq => ?_⟩
    by_contra nv
    exact h ⟨v,bv,eq,nv⟩
  choose V bV eV nV using fail
  let ℱ := Ultrafilter.of (atTop : Filter (Finset M))
  let menu := Icc (-(B:ℤ)) (B:ℤ)
  have sel (j : Fin C) (x : M) : ∃ a ∈ menu, ∀ᶠ U in ℱ, V U j x = a := by
    apply (Ultrafilter.eventually_exists_mem_iff (f := ℱ)
      (P := fun a U => V U j x = a) menu.finite_toSet).mp
    refine Eventually.of_forall (fun U => ⟨V U j x,mem_Icc.mpr ?_,rfl⟩)
    have := bV U j x
    omega
  choose v bv ev using sel
  have bd (j) (x) : (v j x).natAbs ≤ B := by
    have := mem_Icc.mp (bv j x)
    omega
  have eq (i : Fin L) (x : M) : ∑ j : Fin C, v j (x+j.val • P i) = 0 := by
    have good : ∀ᶠ U in ℱ, ∀ j : Fin C, V U j (x+j.val • P i) = v j (x+j.val • P i) :=
      eventually_all.mpr fun j => ev _ _
    have inc : ∀ᶠ U in ℱ, ({x} : Finset M) ≤ U :=
      (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
    obtain ⟨U,eu,hu⟩ := (good.and inc).exists
    rw [← eV U x (singleton_subset_iff.mp hu) i]
    exact sum_congr rfl (fun j _ => (eu j).symm)
  have all := bounded_rigidity P r c poly size v bd eq
  have good (x : M) : ∀ᶠ U in ℱ, ∀ j, V U j x = v j x :=
    eventually_all.mpr (fun j => ev j x)
  obtain ⟨U,ed,e0⟩ := ((good d).and (good 0)).exists
  apply nV U
  intro j
  rw [ed,e0]
  simpa only [zero_add] using all j 0

/-- A uniform estimate independent of integer coefficients, row shifts
and defect positions. The conclusion holds simultaneously for all tiles.
The bound depends only on q, L, C, the height B and the scale factor r. -/
theorem finite_defects (L q C B : ℕ) (r : ℤ) (size : (C-1)*q < L) :
    ∃ N : ℕ, ∀ (P : Fin L → ℤ) (c : Fin q → ℤ),
    (∀ i, r * P i = ∑ j, (i.val : ℤ) ^ (j.val+1) * c j) →
    ∀ (v : Fin C → ℤ → ℤ), (∀ j x, (v j x).natAbs ≤ B) →
    ∀ E : Finset ℤ, (∀ x ∉ E, ∀ i, ∑ j : Fin C, v j (x+j.val • P i) = 0) →
    ∃ F : Finset ℤ, F.card ≤ N * E.card ∧
      ∀ x ∉ F, ∀ j, v j (x+denominator q L * ∑ k, c k) = v j x := by
  classical
  let I := {z : (Fin L → ℤ) × (Fin q → ℤ) //
    ∀ i, r * z.1 i = ∑ j, (i.val : ℤ) ^ (j.val + 1) * z.2 j}
  let P' (i : Fin L) (z : I) := z.val.1 i
  let c' (j : Fin q) (z : I) := z.val.2 j
  have poly (i : Fin L) : r • P' i = ∑ j, (i.val : ℤ) ^ (j.val+1) • c' j := by
    funext z
    simp only [Pi.smul_apply,Finset.sum_apply,zsmul_eq_mul]
    exact z.property i
  obtain ⟨U,test⟩ := finite_test P' r c' poly size B
  refine ⟨U.card,?_⟩
  intro P c poly0 v bv E rows
  let z : I := ⟨(P,c),poly0⟩
  let F := U.biUnion (fun u => E.image (fun y => y - u z))
  have small : F.card ≤ U.card * E.card := by
    refine card_biUnion_le.trans ?_
    exact (sum_le_card_nsmul _ _ E.card (fun _ _ => card_image_le)).trans
      (by rw [smul_eq_mul])
  refine ⟨F,small,?_⟩
  intro x hx
  let w (j : Fin C) (u : I → ℤ) := v j (x+u z)
  have h (u) (hu : u ∈ U) (i : Fin L) :
      ∑ j : Fin C, w j (u+j.val • P' i) = 0 := by
    have good : x+u z ∉ E := by
      intro he
      exact hx (mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨x+u z,he,add_sub_cancel_right _ _⟩⟩)
    rw [← rows _ good i]
    apply sum_congr rfl
    intro j _
    simp only [w,Pi.add_apply,Pi.smul_apply,← add_assoc]
    rfl
  intro j
  have e := test w (fun _ _ => bv _ _) h j
  simp only [w,Pi.smul_apply,Finset.sum_apply,Pi.zero_apply,add_zero] at e
  rw [zsmul_eq_mul,Int.cast_id] at e
  exact e

end MO390539.ShiftRigidity

/-!
MO390539. Integer binomial shifts tested on a fixed number of levels.
Author: qtyan0721, with OpenAI Codex assistance. Apache-2.0.
-/
namespace MO390539.ShiftRigidity
open Finset Polynomial

def change (q a b i : ℕ) : ℤ :=
  (((a+b*i).choose q : ℕ) : ℤ) - (a.choose q : ℤ)

/-- The integer-valued polynomial change in a binomial coefficient has
integer coefficients after multiplication by the factorial. -/
theorem change_poly (q a b : ℕ) :
    ∃ c : Fin q → ℤ, ∀ i : ℕ,
      (q.factorial : ℤ) * change q a b i = ∑ j, (i : ℤ)^(j.val+1) * c j := by
  let u : ℤ[X] := C (a : ℤ) + C (b : ℤ) * X
  let p : ℤ[X] := (descPochhammer ℤ q).comp u
  have du : u.natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (natDegree_C_mul_le _ _).trans (le_of_eq natDegree_X)
  have dp : p.natDegree < q+1 := by
    have h : p.natDegree ≤ q := by
      refine natDegree_comp_le.trans ?_
      rw [descPochhammer_natDegree]
      exact (Nat.mul_le_mul_left q du).trans (le_of_eq (Nat.mul_one q))
    omega
  have ep (i : ℕ) : p.eval (i : ℤ) = (q.factorial : ℤ) * ((a+b*i).choose q : ℤ) := by
    unfold p u
    rw [eval_comp,eval_add,eval_mul,eval_C,eval_C,eval_X,← Nat.cast_mul,← Nat.cast_add,
      descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
  have e0 : p.coeff 0 = (q.factorial : ℤ) * (a.choose q : ℤ) := by
    rw [coeff_zero_eq_eval_zero]
    simpa using ep 0
  refine ⟨fun j => p.coeff (j.val+1),?_⟩
  intro i
  rw [change,mul_sub,← ep i,← e0,eval_eq_sum_range' dp,sum_range_succ',
    pow_zero,mul_one,add_sub_cancel_right]
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun j _ => mul_comm _ _)

/-- Fixed constants D and N give a period of D times the change at the
first step, except for at most N times the number of bad row positions. -/
theorem choose_defects (L q C B : ℕ) (size : (C-1)*q < L) :
    ∃ D : ℤ, D ≠ 0 ∧ ∃ N : ℕ, ∀ a b : ℕ, ∀ (v : Fin C → ℤ → ℤ),
    (∀ j x, (v j x).natAbs ≤ B) →
    ∀ E : Finset ℤ, (∀ x ∉ E, ∀ i : Fin L,
      ∑ j : Fin C, v j (x+(j.val : ℤ) * change q a b i.val) = 0) →
    ∃ F : Finset ℤ, F.card ≤ N * E.card ∧
      ∀ x ∉ F, ∀ j, v j (x+D * change q a b 1) = v j x := by
  obtain ⟨N,h⟩ := finite_defects L q C B (q.factorial : ℤ) size
  refine ⟨denominator q L * q.factorial,
    mul_ne_zero (denominator_ne_zero _ _) (by exact_mod_cast (Nat.factorial_pos q).ne'), N, ?_⟩
  intro a b v bd E eq
  obtain ⟨c,hc⟩ := change_poly q a b
  have e1 : (q.factorial : ℤ) * change q a b 1 = ∑ j, c j := by simpa using hc 1
  obtain ⟨F,hF,per⟩ := h (fun i => change q a b i.val) c (fun i => hc i.val) v bd E
    (by simpa [nsmul_eq_mul] using eq)
  exact ⟨F,hF,fun x hx j => by rw [mul_assoc,e1]; exact per x hx j⟩

end MO390539.ShiftRigidity

/-!
MO390539. An almost-period of a bounded integer transversal.
Author: qtyan0721, with OpenAI Codex assistance. Apache-2.0.
-/
namespace MO390539.ShiftRigidity
open Finset
variable {A B : ℤ} {C W : ℕ} {S : Finset ℤ}

def piece (S : Finset ℤ) (A : ℤ) (j : Fin C) (x : ℤ) : ℤ :=
  if 0 ≤ x ∧ x < A ∧ x + (j.val : ℤ) * A ∈ S then 1 else 0

def tile (S : Finset ℤ) (A : ℤ) (j : Fin C) (x : ℤ) : ℤ :=
  piece S A j x - (if j.val = 0 then if 0 ≤ x ∧ x < A then 1 else 0 else 0)

theorem split_column (pA : 0 < A)
    (bound : ∀ y ∈ S, 0 ≤ y ∧ y < (C : ℤ)*A) {y} (hy : y ∈ S) :
    ∃ j : Fin C, (j.val : ℤ) = y/A ∧ 0 ≤ y - (j.val : ℤ)*A ∧
      y - (j.val : ℤ)*A < A := by
  obtain ⟨lo,hi⟩ := bound y hy
  have nn := Int.ediv_nonneg lo pA.le
  have lt := Int.ediv_lt_of_lt_mul pA hi
  refine ⟨⟨(y/A).toNat,by omega⟩,?_⟩
  change ((y/A).toNat : ℤ) = y/A ∧ 0 ≤ y - ((y/A).toNat : ℤ)*A ∧ y - ((y/A).toNat : ℤ)*A < A
  rw [Int.toNat_of_nonneg nn]
  have e := Int.emod_add_mul_ediv y A
  rw [mul_comm] at e
  have := Int.emod_nonneg y pA.ne'
  have := Int.emod_lt_of_pos y pA
  omega

theorem row_cover (pA : 0 < A) (pC : 0 < C)
    (size : (S.card : ℤ) = A) (bound : ∀ y ∈ S, 0 ≤ y ∧ y < (C : ℤ)*A)
    (le : A ≤ B) (small : B-A ≤ (W : ℤ))
    (inj : Set.InjOn (fun y : ℤ => y % B) (↑S)) :
    ∃ E : Finset ℤ, E.card ≤ 2*(C*W) ∧
      ∀ x ∉ E, ∑ j : Fin C, tile S A j (x+(j.val : ℤ)*(B-A)) = 0 := by
  let pr (y : ℤ) := y - y/A*B
  let U := S.image pr
  let w : ℤ := (C*W : ℕ)
  have pw : 0 ≤ w := by unfold w; positivity
  have width (j : Fin C) : 0 ≤ (j.val : ℤ)*(B-A) ∧ (j.val : ℤ)*(B-A) ≤ w := by
    refine ⟨mul_nonneg (by positivity) (by omega),?_⟩
    unfold w
    rw [Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast j.isLt.le) small (by omega) (by positivity)
  have inc : U ⊆ Ico (-w) A := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,l,u⟩ := split_column pA bound hy
    obtain ⟨lo,up⟩ := width j
    rw [mul_sub] at lo up
    apply mem_Ico.mpr
    unfold pr
    rw [← hj]
    omega
  have sz : U.card = S.card := by
    apply card_image_of_injOn
    intro a ha b hb eq
    apply inj ha hb
    simpa only [pr,Int.sub_mul_emod_self_right] using congrArg (fun z => z % B) eq
  let E := (Ico (-w) A \ U) ∪ Ico (-w) 0
  have ec : E.card ≤ 2*(C*W) := by
    refine (card_union_le _ _).trans ?_
    rw [card_sdiff_of_subset inc,sz,Int.card_Ico,Int.card_Ico]
    unfold w
    omega
  refine ⟨E,ec,?_⟩
  intro x hx
  have avoid : ¬(-w ≤ x ∧ x < 0) :=
    fun h => hx (mem_union.mpr (.inr (mem_Ico.mpr h)))
  have sum : ∑ j : Fin C, piece S A j (x+(j.val : ℤ)*(B-A)) =
      (if 0 ≤ x ∧ x < A then 1 else 0) := by
    split
    next inside =>
      have hu : x ∈ U := by
        by_contra nh
        exact hx (mem_union.mpr (.inl (mem_sdiff.mpr ⟨mem_Ico.mpr (by omega),nh⟩)))
      obtain ⟨y,hy,ex⟩ := mem_image.mp hu
      obtain ⟨j,hj,l,u⟩ := split_column pA bound hy
      change y-y/A*B=x at ex
      rw [← hj] at ex
      rw [sum_eq_single j]
      · unfold piece
        rw [mul_sub,if_pos]
        refine ⟨by omega,by omega,?_⟩
        convert hy using 1
        omega
      · intro i _ ne
        unfold piece
        rw [if_neg]
        rintro ⟨_,_,hi⟩
        rw [show x+(i.val : ℤ)*(B-A)+(i.val : ℤ)*A=x+(i.val : ℤ)*B by ring] at hi
        have ie : x+(i.val : ℤ)*B = y := by
          apply inj hi hy
          change (x + (i.val : ℤ)*B) % B = y % B
          rw [Int.add_mul_emod_self_right,← ex,Int.sub_mul_emod_self_right]
        have ip : (i.val : ℤ)*B=(j.val : ℤ)*B := by omega
        have eq := mul_right_cancel₀ (by omega : B ≠ 0) ip
        exact ne (Fin.ext (by omega))
      · simp
    next outside =>
      rw [sum_eq_zero]
      intro j _
      have := width j
      exact if_neg (by omega)
  let z : Fin C := ⟨0,pC⟩
  have sub : ∑ j : Fin C, (if j.val = 0 then
      if 0 ≤ x+(j.val : ℤ)*(B-A) ∧ x+(j.val : ℤ)*(B-A) < A then (1:ℤ) else 0
      else 0) = (if 0 ≤ x ∧ x < A then 1 else 0) := by
    rw [sum_eq_single z]
    · simp [z]
    · intro j _ ne
      exact if_neg (fun he => ne (Fin.ext he))
    · simp
  simp only [tile,sum_sub_distrib,sum,sub,sub_self]

/-- Reassemble the columns. The only additional exceptions come from
the two endpoints of the interval cut used in column zero. -/
theorem reassemble (pA : 0 < A) (bound : ∀ y ∈ S, 0 ≤ y ∧ y < (C : ℤ)*A)
    (d : ℤ) (E : Finset ℤ)
    (per : ∀ x ∉ E, ∀ j : Fin C, tile S A j (x+d) = tile S A j x) :
    ∃ F : Finset ℤ, F.card ≤ C * (E.card + 4*d.natAbs) ∧
      ∀ y ∉ F, (y+d ∈ S ↔ y ∈ S) := by
  let u : ℤ := d.natAbs
  let G := E ∪ (Ico (-u) u ∪ Ico (A-u) (A+u))
  let F := univ.biUnion (fun j : Fin C => G.image (fun x => x+(j.val : ℤ)*A))
  have card : G.card ≤ E.card + 4*d.natAbs := by
    refine (card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans ?_) _)
    rw [Int.card_Ico,Int.card_Ico]
    unfold u
    omega
  have count : F.card ≤ C * (E.card + 4*d.natAbs) := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ (E.card + 4*d.natAbs)
      (fun _ _ => card_image_le.trans card)).trans ?_
    simp
  refine ⟨F,count,?_⟩
  intro y hy
  have good (j : Fin C) :
      (0 ≤ y-(j.val : ℤ)*A+d ∧ y-(j.val : ℤ)*A+d < A ∧ y+d ∈ S) ↔
      (0 ≤ y-(j.val : ℤ)*A ∧ y-(j.val : ℤ)*A < A ∧ y ∈ S) := by
    let x := y-(j.val : ℤ)*A
    have ng : x ∉ G := by
      intro hx
      exact hy (mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨x,hx,sub_add_cancel _ _⟩⟩)
    have h := per x (fun he => ng (mem_union.mpr (.inl he))) j
    have ne : ¬ (-u ≤ x ∧ x < u) :=
      fun hn => ng (mem_union.mpr (.inr (mem_union.mpr (.inl (mem_Ico.mpr hn)))))
    have na : ¬ (A-u ≤ x ∧ x < A+u) :=
      fun hn => ng (mem_union.mpr (.inr (mem_union.mpr (.inr (mem_Ico.mpr hn)))))
    have same : (0 ≤ x+d ∧ x+d < A) ↔ (0 ≤ x ∧ x < A) := by
      unfold u at ne na
      omega
    unfold tile at h
    rw [if_congr same rfl rfl,sub_left_inj] at h
    unfold piece at h
    rw [show x+d+(j.val : ℤ)*A = y+d by unfold x; ring,
        show x+(j.val : ℤ)*A = y by unfold x; ring] at h
    change (0 ≤ x+d ∧ x+d < A ∧ y+d ∈ S) ↔ (0 ≤ x ∧ x < A ∧ y ∈ S)
    split at h <;> split at h
    · exact iff_of_true (by assumption) (by assumption)
    · omega
    · omega
    · exact iff_of_false (by assumption) (by assumption)
  constructor
  · intro h
    obtain ⟨j,_,lo,hi⟩ := split_column pA bound h
    exact ((good j).mp ⟨by omega,by omega,h⟩).2.2
  · intro h
    obtain ⟨j,_,lo,hi⟩ := split_column pA bound h
    exact ((good j).mpr ⟨lo,hi,h⟩).2.2

/-- A bounded star with A labels and L tested moduli has a quantitative
almost-period. Constants are independent of a, b and of the star. -/
theorem star_almost_period (L q C : ℕ) (pC : 0 < C) (size : (C-1)*q < L) :
    ∃ D : ℤ, D ≠ 0 ∧ ∃ K : ℕ, ∀ a b : ℕ, 0 < a.choose q →
    ∀ S : Finset ℤ, S.card = a.choose q →
    (∀ y ∈ S, 0 ≤ y ∧ y < (C : ℤ)*a.choose q) →
    (∀ i : Fin L, Set.InjOn (fun y : ℤ => y % ((a+b*i.val).choose q : ℤ)) (↑S)) →
    ∃ F : Finset ℤ, F.card ≤ K * (change q a b L).natAbs ∧
      ∀ y ∉ F, (y + D * change q a b 1 ∈ S ↔ y ∈ S) := by
  obtain ⟨D,ne,N,period⟩ := choose_defects L q C 1 size
  refine ⟨D,ne,C * (N * (L * (2*C)) + 4*D.natAbs),?_⟩
  intro a b pa S sc bound inj
  let A : ℤ := a.choose q
  let W := (change q a b L).natAbs
  have pA : 0 < A := by unfold A; omega
  have br (i : ℕ) (hi : i ≤ L) :
      A ≤ ((a+b*i).choose q : ℤ) ∧ change q a b i ≤ (W : ℤ) := by
    have low := Nat.choose_le_choose q (Nat.le_add_right a (b*i))
    have high := Nat.choose_le_choose q (Nat.add_le_add_left (Nat.mul_le_mul_left b hi) a)
    unfold A W change
    omega
  have ex (i : Fin L) : ∃ E : Finset ℤ, E.card ≤ 2*(C*W) ∧
      ∀ x ∉ E, ∑ j : Fin C, tile S A j (x+(j.val : ℤ)*change q a b i.val) = 0 := by
    obtain ⟨le,small⟩ := br _ i.isLt.le
    exact row_cover pA pC (by unfold A; exact_mod_cast sc) bound le small (inj i)
  choose E he row using ex
  let U := univ.biUnion E
  have cu : U.card ≤ L*(2*(C*W)) := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ (2*(C*W)) (fun i _ => he i)).trans ?_
    simp
  have bd (j : Fin C) (x : ℤ) : (tile S A j x).natAbs ≤ 1 := by
    unfold tile piece
    split_ifs <;> omega
  obtain ⟨G,cg,per⟩ := period a b (tile S A) bd U
    (fun x hx i => row i x (fun h => hx (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)))
  obtain ⟨F,cf,out⟩ := reassemble pA bound _ G per
  have first : (change q a b 1).natAbs ≤ W := by
    obtain ⟨lo,hi⟩ := br 1 (by omega)
    unfold change at hi ⊢
    unfold A at lo
    omega
  refine ⟨F,cf.trans ?_,out⟩
  rw [Int.natAbs_mul]
  calc
    _ ≤ C*(N*(L*(2*(C*W)))+4*(D.natAbs*W)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (cg.trans (Nat.mul_le_mul_left _ cu))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ first)))
    _ = _ := by unfold W; ring

end MO390539.ShiftRigidity

/-!
MO390539. From polynomial periods to a whole interval of short periods.
Author: qtyan0721, with OpenAI Codex assistance. Apache-2.0.
-/
namespace MO390539.ShiftRigidity
open Finset

/-- Outside E the original set and its shift agree. -/
def controlled (S : Finset ℤ) (d : ℤ) (B : ℕ) : Prop :=
  ∃ E : Finset ℤ, E.card ≤ B ∧ ∀ x ∉ E, (x+d ∈ S ↔ x ∈ S)

variable {S : Finset ℤ} {d e : ℤ} {B N : ℕ}

theorem controlled.zero (S : Finset ℤ) (B : ℕ) : controlled S 0 B :=
  ⟨∅,by simp,by simp⟩

theorem controlled.mono (h : controlled S d B) (le : B ≤ N) : controlled S d N := by
  obtain ⟨E,n,t⟩ := h
  exact ⟨E,n.trans le,t⟩

theorem controlled.neg (h : controlled S d B) : controlled S (-d) B := by
  obtain ⟨E,n,t⟩ := h
  refine ⟨E.image (fun x => x+d),card_image_le.trans n,?_⟩
  intro x nx
  have eq := t (x-d) (fun hm => nx (mem_image.mpr ⟨_,hm,sub_add_cancel _ _⟩))
  rw [sub_add_cancel] at eq
  exact eq.symm

theorem controlled.add (h : controlled S d B) (g : controlled S e N) :
    controlled S (d+e) (B+N) := by
  obtain ⟨E,n,t⟩ := h
  obtain ⟨F,m,u⟩ := g
  refine ⟨E ∪ F.image (fun x => x-d),
    (card_union_le _ _).trans (Nat.add_le_add n (card_image_le.trans m)),?_⟩
  intro x nx
  have h1 := t x (fun he => nx (mem_union.mpr (.inl he)))
  have h2 := u (x+d) (fun hf => nx (mem_union.mpr
    (.inr (mem_image.mpr ⟨_,hf,add_sub_cancel_right _ _⟩))))
  rw [← add_assoc]
  exact h2.trans h1

theorem controlled.sub (h : controlled S d B) (g : controlled S e N) :
    controlled S (d-e) (B+N) := h.add g.neg

/-- Repeated forward differences with prescribed step lengths. -/
def mixed (q k : ℕ) : List ℕ → ℕ → ℤ
  | [], a => a.choose q
  | h::hs, a => mixed q k hs (a+k*h) - mixed q k hs a

theorem unit_step (q k : ℕ) (hs : List ℕ) (a : ℕ) :
    mixed (q+1) k hs (a+1) - mixed (q+1) k hs a = mixed q k hs a := by
  induction hs generalizing a with
  | nil =>
    simp only [mixed,Nat.choose_succ_succ,Nat.cast_add,Nat.succ_eq_add_one]
    omega
  | cons h hs ih =>
    simp only [mixed]
    rw [show a+1+k*h=a+k*h+1 by omega]
    have h1 := ih (a+k*h)
    have h2 := ih a
    omega

/-- Pascal's identity evaluates the entire mixed difference. -/
theorem mixed_exact (q k : ℕ) (hs : List ℕ) (len : hs.length = q) (a : ℕ) :
    mixed q k hs a = (k : ℤ)^q * (hs.prod : ℤ) := by
  induction hs generalizing q a with
  | nil => simp at len; subst q; simp [mixed]
  | cons h hs ih =>
    simp only [List.length_cons] at len
    subst q
    have step (x : ℕ) : mixed (hs.length+1) k hs (x+1) - mixed (hs.length+1) k hs x =
        (k : ℤ)^hs.length * (hs.prod : ℤ) := by
      rw [unit_step,ih _ rfl]
    have line (u : ℕ) : mixed (hs.length+1) k hs (a+u) - mixed (hs.length+1) k hs a =
        (u : ℤ) * ((k : ℤ)^hs.length * (hs.prod : ℤ)) := by
      induction u with
      | zero => simp
      | succ u hu =>
        rw [← add_assoc,Nat.cast_succ,add_mul,one_mul,← hu,← step (a+u)]
        omega
    rw [mixed,line,List.prod_cons,Nat.cast_mul,Nat.cast_mul,pow_succ]
    ring

theorem mixed_control (q k a T : ℕ) (D : ℤ)
    (basis : ∀ i ≤ q*T, controlled S (D * change q a (k*i) 1) N)
    (hs : List ℕ) (small : ∀ h ∈ hs, h ≤ T) (t : ℕ)
    (fit : t+hs.length*T ≤ q*T) :
    controlled S (D * (mixed q k hs (a+k*t) -
      (if hs = [] then (a.choose q : ℤ) else 0))) (2^hs.length * N) := by
  induction hs generalizing t with
  | nil =>
    simp only [mixed,if_true,List.length_nil,pow_zero,one_mul]
    simpa only [change,mul_one] using basis t (by simpa using fit)
  | cons h hs ih =>
    have sh : h ≤ T := small _ (by simp)
    have tail : ∀ i ∈ hs, i ≤ T := fun i hi => small i (List.mem_cons_of_mem _ hi)
    rw [List.length_cons,Nat.succ_mul] at fit
    have h1 := ih tail (t+h) (by omega)
    have h2 := ih tail t (by omega)
    have out := h1.sub h2
    rw [List.length_cons,pow_succ,mixed,if_neg (List.cons_ne_nil _ _),sub_zero]
    rw [Nat.mul_add,← Nat.add_assoc] at out
    convert out using 1 <;> ring

/-- Base-T expansion into products of q entries bounded by T. -/
theorem digits_control (q T : ℕ) (pT : 0 < T) (D : ℤ)
    (basis : ∀ hs : List ℕ, hs.length = q → (∀ h ∈ hs, h ≤ T) →
      controlled S (D * (hs.prod : ℤ)) N)
    (t : ℕ) (fit : t < T^q) : controlled S (D * (t : ℤ)) (q*N) := by
  induction q generalizing D t with
  | zero =>
    rw [pow_zero] at fit
    rw [show t=0 by omega,Nat.cast_zero,mul_zero]
    exact controlled.zero _ _
  | succ q ih =>
    have upper : t/T < T^q := by
      rw [Nat.div_lt_iff_lt_mul pT]
      rwa [pow_succ] at fit
    have high : controlled S ((D*T)*(t/T : ℕ)) (q*N) := by
      apply ih _ _ _ upper
      intro hs len small
      have out := basis (T::hs) (by simp [len]) (by simp; exact small)
      rw [List.prod_cons,Nat.cast_mul,← mul_assoc] at out
      exact out
    have low : controlled S (D*(t%T : ℕ)) N := by
      have ht := Nat.mod_lt t pT
      have out := basis (t%T :: List.replicate q 1) (by simp) (by
        intro h hh
        rcases List.mem_cons.mp hh with rfl|hh
        · exact ht.le
        · have := List.eq_of_mem_replicate hh
          omega)
      simpa using out
    have split : (t : ℤ) = (T : ℤ)*(t/T : ℕ)+(t%T : ℕ) := by
      exact_mod_cast (Nat.div_add_mod t T).symm
    rw [split,mul_add,← mul_assoc,Nat.succ_mul]
    exact high.add low

theorem controlled.shift_back (u : ℤ)
    (h : controlled (S.image (fun y => y+u)) d B) : controlled S d B := by
  obtain ⟨E,n,t⟩ := h
  refine ⟨E.image (fun x => x-u), card_image_le.trans n,?_⟩
  intro x nx
  have eq := t (x+u) (fun hx => nx (mem_image.mpr ⟨_,hx,add_sub_cancel_right _ _⟩))
  rw [show x+u+d=x+d+u by ring] at eq
  simpa using eq

/-- Quantitative short-shift theorem for a single bounded transversal.
Its grid step D and error coefficient K are fixed before a, T and S are
given. The total number of tested later moduli need not be infinite. -/
theorem transversal_short_periods (q k C : ℕ) (pq : 0 < q) (pk : 0 < k) :
    ∃ D K L : ℕ, 0 < D ∧ 0 < L ∧ ∀ a T : ℕ, 0 < a.choose q → 0 < T →
    ∀ S : Finset ℤ, S.card = a.choose q →
    (∀ y ∈ S, y.natAbs ≤ C * a.choose q) →
    (∀ i ≤ q*T*L, Set.InjOn (fun y : ℤ => y % ((a+k*i).choose q : ℤ)) (↑S)) →
    ∀ t < T^q, controlled S ((D : ℤ)*t)
      (K * (change q a (k*(q*T)) L).natAbs) := by
  let c := 2*C+1
  let L := (c-1)*q+1
  have pl : 0 < L := Nat.succ_pos _
  obtain ⟨D,ne,K,per⟩ := star_almost_period L q c (Nat.succ_pos _) (Nat.lt_succ_self _)
  let d : ℤ := D * (k : ℤ)^q
  have dn : d ≠ 0 := mul_ne_zero ne (pow_ne_zero _ (by omega))
  refine ⟨d.natAbs,q*(2^q*K),L,by omega,pl,?_⟩
  intro a T pa pt S sc bound inj t ht
  let u : ℤ := (C : ℤ)*a.choose q
  let U := S.image (fun y => y+u)
  have uc : U.card = a.choose q :=
    (card_image_of_injective _ (fun _ _ eq => add_right_cancel eq)).trans sc
  have ub : ∀ z ∈ U, 0 ≤ z ∧ z < (c : ℤ)*a.choose q := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have hy' : (y.natAbs : ℤ) ≤ u := by unfold u; exact_mod_cast bound _ hy
    rw [show (c : ℤ)*a.choose q = 2*u + a.choose q by unfold c u; push_cast; ring]
    omega
  let W := (change q a (k*(q*T)) L).natAbs
  have basis (i : ℕ) (hi : i ≤ q*T) :
      controlled S (D * change q a (k*i) 1) (K*W) := by
    have iu (j : Fin L) :
        Set.InjOn (fun y : ℤ => y % ((a+k*i*j.val).choose q : ℤ)) (↑U) := by
      rw [mul_assoc k]
      intro x hx y hy eq
      obtain ⟨x',hx',rfl⟩ := mem_image.mp hx
      obtain ⟨y',hy',rfl⟩ := mem_image.mp hy
      apply congrArg (fun z => z+u)
      apply inj (i*j.val) (Nat.mul_le_mul hi j.isLt.le) hx' hy'
      let b : ℤ := (a+k*(i*j.val)).choose q
      change (x'+u) % b = (y'+u) % b at eq
      change x' % b = y' % b
      rw [← add_sub_cancel_right x' u,← add_sub_cancel_right y' u,
        Int.sub_emod,Int.sub_emod (y'+u),eq]
    have small : (change q a (k*i) L).natAbs ≤ W := by
      have low := Nat.choose_le_choose q (Nat.le_add_right a (k*i*L))
      have high := Nat.choose_le_choose q (Nat.add_le_add_left
        (Nat.mul_le_mul_right L (Nat.mul_le_mul_left k hi)) a)
      unfold W change
      omega
    apply controlled.shift_back u
    exact controlled.mono (per a (k*i) pa U uc ub iu) (Nat.mul_le_mul_left K small)
  have products (hs : List ℕ) (len : hs.length = q) (small : ∀ i ∈ hs, i ≤ T) :
      controlled S (d*(hs.prod : ℤ)) (2^q*(K*W)) := by
    have hn : hs ≠ [] := by intro eq; subst hs; simp at len; omega
    have out := mixed_control q k a T D basis hs small 0 (by rw [len,zero_add])
    rw [if_neg hn,sub_zero,mixed_exact q k hs len,len,← mul_assoc] at out
    exact out
  have ctrl := digits_control q T pt d products t ht
  rw [show q*(2^q*K)*W = q*(2^q*(K*W)) by ring]
  by_cases sign : 0 ≤ d
  · rw [show (d.natAbs : ℤ) = d by omega]
    exact ctrl
  · rw [show (d.natAbs : ℤ) = -d by omega,neg_mul]
    exact ctrl.neg

end MO390539.ShiftRigidity

/-!
MO390539. Dense progressions from approximate periods.
Author: qtyan0721, with OpenAI Codex assistance. Apache-2.0.
-/
namespace MO390539.ShiftRigidity
open Finset
variable {S : Finset ℤ} {D H N : ℕ}

def hits (S : Finset ℤ) (D H : ℕ) (y : ℤ) : Finset ℕ :=
  (range H).filter fun t => y+(D:ℤ)*t ∈ S

def dense (S : Finset ℤ) (D H : ℕ) : Finset ℤ :=
  S.filter fun y => 3*H < 4*(hits S D H y).card

/-- On average at most N labels per shift are lost. All but 4N labels
start a progression of length H with more than three quarters in S. -/
theorem few_sparse (pH : 0 < H) (periods : ∀ t < H, controlled S ((D : ℤ)*t) N) :
    (S \ dense S D H).card ≤ 4*N := by
  let U := S \ dense S D H
  let loss (y : ℤ) : Finset ℕ := (range H).filter fun t => y+(D:ℤ)*t ∉ S
  have many (y) (hy : y ∈ U) : H ≤ 4*(loss y).card := by
    obtain ⟨hS,hd⟩ := mem_sdiff.mp hy
    have sparse : ¬ 3*H < 4*(hits S D H y).card :=
      fun h => hd (mem_filter.mpr ⟨hS,h⟩)
    have count : (hits S D H y).card + (loss y).card = H :=
      (card_filter_add_card_filter_not (s := range H)
        (fun t => y+(D:ℤ)*t ∈ S)).trans (card_range _)
    omega
  have per (t) (ht : t ∈ range H) : (U.filter fun y => y+(D:ℤ)*t ∉ S).card ≤ N := by
    obtain ⟨E,n,e⟩ := periods t (mem_range.mp ht)
    refine (card_le_card ?_).trans n
    intro y hy
    obtain ⟨hu,miss⟩ := mem_filter.mp hy
    by_contra ne
    exact miss ((e y ne).mpr (mem_sdiff.mp hu).1)
  have upper : ∑ y ∈ U, (loss y).card ≤ H*N := by
    simp only [loss,card_filter]
    rw [sum_comm]
    have h := sum_le_card_nsmul (range H) (fun t => (U.filter fun y => y+(D:ℤ)*t ∉ S).card) N per
    simpa only [card_filter,card_range,smul_eq_mul] using h
  have lower := sum_le_sum many
  rw [sum_const,smul_eq_mul,← mul_sum] at lower
  apply Nat.le_of_mul_le_mul_right _ pH
  exact lower.trans ((Nat.mul_le_mul_left 4 upper).trans (by ring_nf; exact le_rfl))

/-- Two dense starts cannot differ by a positive multiple of a tested
modulus plus a shift by at most half the progression. -/
theorem no_overlap {u v B : ℤ} {j s : ℕ} (hu : u ∈ dense S D H)
    (hv : v ∈ dense S D H) (pB : 0 < B)
    (inj : Set.InjOn (fun y : ℤ => y % B) (↑S))
    (pj : 0 < j) (small : 2*s ≤ H)
    (eq : v-u = (j:ℤ)*B+(D:ℤ)*s) : False := by
  let X := hits S D H u
  let Y := hits S D H v
  let Y' := Y.image (fun t => t+s)
  have sub : X ∪ Y' ⊆ range (H+s) := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact mem_range.mpr ((mem_range.mp (mem_filter.mp h).1).trans_le (by omega))
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (Nat.add_lt_add_right (mem_range.mp (mem_filter.mp hb).1) _)
  have dis : Disjoint X Y' := by
    apply disjoint_left.mpr
    intro a ha ha'
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha'
    have eq' : v+(D:ℤ)*t = u+(D:ℤ)*((t+s:ℕ):ℤ)+(j:ℤ)*B := by
      rw [Nat.cast_add,mul_add]
      omega
    have e : v+(D:ℤ)*t = u+(D:ℤ)*((t+s:ℕ):ℤ) := by
      apply inj (mem_filter.mp ht).2 (mem_filter.mp ha).2
      change (v+(D:ℤ)*t) % B = (u+(D:ℤ)*((t+s:ℕ):ℤ)) % B
      rw [eq',Int.add_mul_emod_self_right]
    have pos : 0 < (j : ℤ)*B := mul_pos (by omega) pB
    omega
  have uy : Y'.card = Y.card := card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
  have cap := card_le_card sub
  rw [card_union_of_disjoint dis,uy,card_range] at cap
  have x : 3*H < 4*X.card := (mem_filter.mp hu).2
  have y : 3*H < 4*Y.card := (mem_filter.mp hv).2
  omega

end MO390539.ShiftRigidity

/-!
MO390539. Classwise interval hull of the dense starts.
Author: qtyan0721, with OpenAI Codex assistance. Apache-2.0.
-/
namespace MO390539.ShiftRigidity
open Finset

/-- Filling in the intervals between the extreme good labels in each
residue class preserves injectivity modulo A. A potential collision
anywhere in the hull would give a forbidden spacing between good labels. -/
theorem class_hull {A D : ℤ} {S G : Finset ℤ} {U : ℤ}
    (pa : 0 < A) (size : (S.card : ℤ) = A)
    (bound : ∀ y ∈ G, -U ≤ y ∧ y ≤ U)
    (sep : ∀ u ∈ G, ∀ v ∈ G, ∀ j : ℕ, 0 < j → (j:ℤ)*A ≤ v-u →
      D ∣ v-u-(j:ℤ)*A → False) :
    ∃ (lo hi : ℤ → ℤ) (E : Finset ℤ), E.card ≤ 2*(S \ G).card ∧
    ∀ y : ℤ, y ∉ E → (y ∈ S ↔ lo (y % D) ≤ y ∧ y < hi (y % D)) := by
  let T (r : ℤ) := G.filter fun y => y % D = r
  let lo (r : ℤ) : ℤ := if h : (T r).Nonempty then (T r).min' h else 0
  let hi (r : ℤ) : ℤ := if h : (T r).Nonempty then (T r).max' h+1 else 0
  let P (y : ℤ) : Prop := lo (y % D) ≤ y ∧ y < hi (y % D)
  have ends (y) (hy : P y) : ∃ u ∈ G, ∃ v ∈ G,
      u ≤ y ∧ y ≤ v ∧ u % D = y % D ∧ v % D = y % D := by
    unfold P lo hi at hy
    by_cases h : (T (y % D)).Nonempty
    · rw [dif_pos h,dif_pos h] at hy
      obtain ⟨gl,rl⟩ := mem_filter.mp (min'_mem _ h)
      obtain ⟨gr,rr⟩ := mem_filter.mp (max'_mem _ h)
      exact ⟨_,gl,_,gr,hy.1,by omega,rl,rr⟩
    · rw [dif_neg h,dif_neg h] at hy
      omega
  classical
  let J := (Icc (-U) U).filter P
  have mem (y) : y ∈ J ↔ P y := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => ?_⟩
    obtain ⟨a,ha,b,hb,lo,hi,_⟩ := ends _ h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(bound _ ha).1.trans lo, hi.trans (bound _ hb).2⟩,h⟩
  have sub : G ⊆ J := by
    intro y gy
    have h : y ∈ T (y % D) := mem_filter.mpr ⟨gy,rfl⟩
    have ne : (T (y % D)).Nonempty := ⟨_,h⟩
    apply (mem y).mpr
    unfold P lo hi
    rw [dif_pos ne,dif_pos ne]
    exact ⟨min'_le _ _ h,Int.lt_add_one_of_le (le_max' _ _ h)⟩
  have no (x y : ℤ) (hx : x ∈ J) (hy : y ∈ J) (lt : x < y)
      (eq : x % A = y % A) : False := by
    obtain ⟨u,hu,_,_,ux,_,ru,_⟩ := ends _ ((mem _).mp hx)
    obtain ⟨_,_,v,hv,_,yv,_,rv⟩ := ends _ ((mem _).mp hy)
    obtain ⟨b,hb⟩ := Int.dvd_of_emod_eq_zero
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq.symm)
    have pb : 0 < b := by
      by_contra! hn
      have := mul_nonpos_of_nonneg_of_nonpos pa.le hn
      omega
    have e : (b.toNat : ℤ)*A = y-x := by
      rw [Int.toNat_of_nonneg pb.le,mul_comm,hb]
    apply sep u hu v hv b.toNat (by omega) (by omega)
    rw [e,show v-u-(y-x) = (v-y)+(x-u) by ring]
    exact dvd_add
      (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp rv))
      (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp ru.symm))
  have inj : Set.InjOn (fun y : ℤ => y % A) (↑J) := by
    intro x hx y hy eq
    rcases lt_trichotomy x y with h|h|h
    · exact (no x y hx hy h eq).elim
    · exact h
    · exact (no y x hy hx h eq.symm).elim
  have cap : J.card ≤ S.card := by
    have inc : J.image (fun y => y % A) ⊆ Ico 0 A := by
      intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact mem_Ico.mpr ⟨Int.emod_nonneg _ pa.ne',Int.emod_lt_of_pos _ pa⟩
    have cc := card_le_card inc
    rw [card_image_of_injOn inj,Int.card_Ico] at cc
    omega
  refine ⟨lo,hi,(S \ J) ∪ (J \ S),?_,?_⟩
  · have a := card_sdiff_le_card_sdiff_iff.mpr cap
    have b := card_le_card (sdiff_subset_sdiff_right S sub)
    exact (card_union_le _ _).trans (by omega)
  · intro y ny
    change y ∈ S ↔ P y
    rw [← mem]
    constructor
    · intro a
      by_contra b
      exact ny (mem_union.mpr (.inl (mem_sdiff.mpr ⟨a,b⟩)))
    · intro a
      by_contra b
      exact ny (mem_union.mpr (.inr (mem_sdiff.mpr ⟨a,b⟩)))

end MO390539.ShiftRigidity

namespace MO390539.ShiftRigidity

/-!
MO390539. Arithmetic approximation for the single-star hull.
The five private lemmas palette, change_size, expansion, step_upper and near
are copied from @snowmanonice's reduction mo-390539.R2.H2.R1 (Apache-2.0).
New arguments for congruence, strict growth and the choice of scales by
qtyan0721 with OpenAI Codex assistance.
-/

open OMA.S_mo_390539 Finset
variable {k m h A D : ℕ}
private theorem palette (hk : 2 < k) (hm : 0 < m) :
    M k (k*m) = (k*m-1).choose (k-1) ∧
    (k*m).choose k = M k (k*m) * m := by
  have hn : 0 < k*m := by positivity
  have e := Nat.add_one_mul_choose_eq (k*m-1) (k-1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel (show 1 ≤ k by omega)] at e
  have a : M k (k*m) = (k*m-1).choose (k-1) := by
    unfold M
    apply Nat.div_eq_of_eq_mul_right hn
    exact (mul_comm _ _).trans e.symm
  refine ⟨a,?_⟩
  rw [a]
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < k)
  rw [← e]
  ring

private theorem change_size (q n u : ℕ) :
    n.choose (q+1) + ∑ j ∈ range u, (n+j).choose q = (n+u).choose (q+1) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [sum_range_succ,← add_assoc,ih,← add_assoc,Nat.choose_succ_succ,add_comm]

private theorem expansion (hk : 2 < k) (hm : 0 < m) (h : ℕ) :
    M k (k*m) + ∑ j ∈ range (k*h), (k*m-1+j).choose (k-2) = M k (k*(m+h)) := by
  rw [(palette hk hm).1,(palette hk (by omega : 0 < m+h)).1,
    show k-1=k-2+1 by omega]
  have pos : 0 < k*m := by positivity
  rw [show k*(m+h)-1=k*m-1+k*h by rw [Nat.mul_add]; omega]
  exact change_size _ _ _

private theorem step_upper (hk : 2 < k) (hm : 0 < m) (ph : 0 < h)
    (ma : M k (k*m) = A) (mc : M k (k*(m+h)) = A+D) :
    m*D ≤ h*((k-1)*(A+D)) := by
  let n := k*(m+h)-1
  let b := n.choose (k-2)
  have e := expansion hk hm h
  rw [ma,mc] at e
  have pm : 0 < k*m := by positivity
  have dn : D ≤ k*h*b := by
    rw [← Nat.add_left_cancel e]
    apply le_trans (b := ∑ _j ∈ range (k*h), b) _ (by simp)
    apply sum_le_sum
    intro j hj
    have jl := mem_range.mp hj
    apply Nat.choose_le_choose
    dsimp [n]
    rw [Nat.mul_add]
    omega
  have c := Nat.choose_succ_right_eq n (k-2)
  have aa : n.choose (k-1) = A+D := (palette hk (by omega : 0 < m+h)).1.symm.trans mc
  rw [show k-2+1=k-1 by omega,aa,mul_comm (A+D)] at c
  have dn' : k*m ≤ n-(k-2) := by
    have := Nat.le_mul_of_pos_right k ph
    dsimp [n]
    rw [Nat.mul_add]
    omega
  calc
    m*D ≤ m*(k*h*b) := Nat.mul_le_mul_left _ dn
    _ = h*(b*(k*m)) := by ring
    _ ≤ h*(b*(n-(k-2))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ dn')
    _ = _ := by rw [← c]

private theorem near {t : ℕ} (hk : 2 < k) (ht : 1 ≤ t) (hm : 0 < m) (ph : 1 ≤ h)
    (low : 4*k*t*h ≤ m)
    (ma : M k (k*m) = A) (mc : M k (k*(m+h)) = A+D) :
    3*t*D ≤ A := by
  have u := step_upper hk hm ph ma mc
  have l : h*(k*(4*t*D)) ≤ h*(k*(A+D)) := by
    calc
      _ = 4*k*t*h*D := by ring
      _ ≤ m*D := Nat.mul_le_mul_right _ low
      _ ≤ _ := u.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
  have s := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left l ph) (by omega : 0 < k)
  nlinarith

private theorem desc_dvd (a b q g : ℕ) (hq : q ≤ a) (hb : g ∣ b) :
    (g : ℤ) ∣ (((a+b).descFactorial q : ℕ) : ℤ) - (a.descFactorial q : ℤ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ,
      show a+b-q=a-q+b by omega]
    simp only [Nat.cast_mul,Nat.cast_add]
    rw [show (((a-q : ℕ) : ℤ)+b) * ((a+b).descFactorial q : ℤ) -
        ((a-q : ℕ) : ℤ) * (a.descFactorial q : ℤ) =
        (b : ℤ) * ((a+b).descFactorial q : ℤ) +
        ((a-q : ℕ) : ℤ) * (((a+b).descFactorial q : ℤ) - (a.descFactorial q : ℤ))
      by ring]
    exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hb) _)
      (dvd_mul_of_dvd_right (ih (by omega)) _)

private theorem choose_dvd (a b q D : ℕ) (hq : q ≤ a) (hb : q.factorial*D ∣ b) :
    (D : ℤ) ∣ (((a+b).choose q : ℕ) : ℤ) - (a.choose q : ℤ) := by
  have eq := desc_dvd a b q _ hq hb
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose] at eq
  simp only [Nat.cast_mul,← mul_sub] at eq
  obtain ⟨z,hz⟩ := eq
  rw [mul_assoc] at hz
  exact ⟨z,mul_left_cancel₀ (by exact_mod_cast (Nat.factorial_pos q).ne') hz⟩

private theorem palette_lt (hk : 2 < k) (hm : 0 < m) (ph : 0 < h) :
    M k (k*m) < M k (k*(m+h)) := by
  have km := Nat.le_mul_of_pos_right k hm
  have kh := Nat.le_mul_of_pos_right k ph
  rw [(palette hk hm).1,(palette hk (by omega : 0 < m+h)).1,
      show k-1=k-2+1 by omega]
  apply lt_of_lt_of_le _ (Nat.choose_le_choose _ (show k*m-1+1 ≤ k*(m+h)-1 by
    rw [Nat.mul_add]; omega))
  rw [Nat.choose_succ_succ,Nat.succ_eq_add_one]
  have po : 0 < (k*m-1).choose (k-2) := Nat.choose_pos (by omega)
  omega

private theorem locate (k m g j u : ℕ) (hk : 2 < k) (pm : 0 < m) (pg : 0 < g)
    (pj : 0 < j) (lo : j*M k (k*m) ≤ u) :
    ∃ n, m ≤ n ∧ g ∣ n-m ∧ j*M k (k*n) ≤ u ∧ u < j*M k (k*(n+g)) := by
  let a (i : ℕ) := j*M k (k*(m+g*i))
  have inc (i : ℕ) : a i < a (i+1) := by
    unfold a
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact Nat.mul_lt_mul_of_pos_left (palette_lt hk (by omega) pg) pj
  have large (i : ℕ) : i ≤ a i := by
    induction i with
    | zero => omega
    | succ i hi => exact hi.trans_lt (inc i)
  have ex : ∃ i, u < a i := ⟨u+1,large (u+1)⟩
  have gt := Nat.find_spec ex
  have ne : Nat.find ex ≠ 0 := by
    intro e
    rw [e] at gt
    simp only [a,Nat.mul_zero,Nat.add_zero] at gt
    omega
  let i := Nat.find ex - 1
  have s : Nat.find ex = i+1 := by unfold i; omega
  have le := Nat.find_min ex (show i < Nat.find ex by omega)
  rw [s] at gt
  unfold a at gt
  rw [Nat.mul_succ, ← Nat.add_assoc] at gt
  refine ⟨m+g*i,by omega,?_,le_of_not_gt le,gt⟩
  rw [Nat.add_sub_cancel_left]
  exact dvd_mul_right g i

private theorem small_gap (k n g m j u : ℕ) (hk : 2 < k) (pm : 0 < m) (pg : 0 < g)
    (hn : m ≤ n) (hg : 2*(g*(k-1)) ≤ m) (lo : j*M k (k*n) ≤ u)
    (hi : u < j*M k (k*(n+g))) :
    m*(u-j*M k (k*n)) ≤ 2*(g*(k-1))*u := by
  let v := M k (k*n)
  let w := M k (k*(n+g))-v
  have pn : 0 < n := by omega
  have h : M k (k*(n+g)) = v+w := (Nat.add_sub_of_le (palette_lt hk pn pg).le).symm
  have h1 := step_upper hk pn pg (rfl : M k (k*n)=v) h
  rw [← Nat.mul_assoc, Nat.mul_add] at h1
  have h2 := Nat.mul_le_mul_right w hg
  rw [Nat.mul_assoc] at h2
  have h3 := Nat.mul_le_mul_right w hn
  change n*w ≤ g*(k-1)*v+g*(k-1)*w at h1
  have h4 : m*w ≤ 2*(g*(k-1)*v) := by omega
  rw [h,Nat.mul_add] at hi
  change j*v ≤ u at lo
  calc
    m*(u-j*v) ≤ m*(j*w) := Nat.mul_le_mul_left _ (by omega)
    _ = j*(m*w) := by ring
    _ ≤ j*(2*(g*(k-1)*v)) := Nat.mul_le_mul_left j h4
    _ = 2*(g*(k-1))*(j*v) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ lo

private theorem scale_est (k m T B : ℕ) (hk : 2 < k) (pm : 0 < m)
    (pT : 0 < T) (pB : 0 < B) (e : T=m/B) :
    M k (k*m) ≤ (2*k*B)^(k-1)*T^(k-1) := by
  have ub : m < (T+1)*B := (Nat.div_lt_iff_lt_mul pB).mp (by omega)
  have hb : m ≤ (2*T)*B := le_trans ub.le (Nat.mul_le_mul_right B (by omega))
  rw [(palette hk pm).1,← Nat.mul_pow]
  refine le_trans (b := (k*m-1).descFactorial (k-1)) ?_ (le_trans (Nat.descFactorial_le_pow _ _) ?_)
  · rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  apply Nat.pow_le_pow_left
  calc
    k*m-1 ≤ k*m := Nat.sub_le _ _
    _ ≤ k*(2*T*B) := Nat.mul_le_mul_left k hb
    _ = _ := by ring

theorem approx (k C D K L r : ℕ) (hk : 2 < k) (pD : 0 < D) (pL : 0 < L)
    (pr : 0 < r) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, 0 < m → ∃ T : ℕ, 0 < T ∧
    8*r*(K*(change (k-1) (k*m-1) (k*((k-1)*T)) L).natAbs) ≤ M k (k*m) ∧
    ∀ d : ℤ, (M k (k*m) : ℤ) ≤ d → d ≤ 2*(C:ℤ)*(M k (k*m) : ℤ) →
    (∃ j : ℕ, 0 < j ∧ j*(M k (k*m) : ℤ) ≤ d ∧ (D : ℤ) ∣ d - j*(M k (k*m) : ℤ)) →
    ∃ (n j s : ℕ), m ≤ n ∧ 0 < j ∧ 2*s ≤ T^(k-1) ∧
      d = j*(M k (k*n) : ℤ)+(D:ℤ)*s := by
  let g := (k-1).factorial*D
  let t := 8*r*(K+1)
  let B := 4*k*t*(k-1)*L
  let F := (2*k*B)^(k-1)
  let G := 2*(g*(k-1))
  have pq : 0 < k-1 := by omega
  have pg : 0 < g := Nat.mul_pos (Nat.factorial_pos _) pD
  have pt : 0 < t := by unfold t; positivity
  have pb : 0 < B := by unfold B; positivity
  refine ⟨B+G+2*G*(2*C)*F,?_⟩
  intro m hm pm
  let T := m/B
  have pT : 0 < T := Nat.div_pos (by omega) pb
  have km := Nat.le_mul_of_pos_right k pm
  refine ⟨T,pT,?_,?_⟩
  · let h := (k-1)*T*L
    have ph : 0 < h := by unfold h; positivity
    have low : 4*k*t*h ≤ m := by
      rw [show 4*k*t*h=B*T by unfold B h;ring]
      exact Nat.mul_div_le _ _
    let w := M k (k*(m+h)) - M k (k*m)
    have e : M k (k*(m+h)) = M k (k*m)+w :=
      (Nat.add_sub_of_le (palette_lt hk pm ph).le).symm
    have h1 := near hk pt pm ph low rfl e
    have eq : change (k-1) (k*m-1) (k*((k-1)*T)) L = (w:ℤ) := by
      unfold change
      rw [show k*m-1+k*((k-1)*T)*L = k*(m+h)-1 by
        rw [Nat.mul_add,show k*h=k*((k-1)*T)*L by unfold h;ring];omega,
        ← (palette hk (by omega : 0 < m+h)).1,← (palette hk pm).1,e]
      push_cast
      ring
    rw [eq,Int.natAbs_natCast,← Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (show 8*r*K ≤ 3*t by unfold t;nlinarith)) h1
  · intro d hd upper w
    obtain ⟨j,pj,lo,dvd⟩ := w
    let u := d.toNat
    have ee : d = (u : ℤ) := by unfold u; omega
    rw [ee] at lo upper dvd
    have lo' : j*M k (k*m) ≤ u := by exact_mod_cast lo
    have up : u ≤ 2*C*M k (k*m) := by exact_mod_cast upper
    obtain ⟨n,hn,gn,ln,un⟩ := locate k m g j u hk pm pg pj lo'
    have gap := small_gap k n g m j u hk pm pg hn (by change G ≤ m; omega) ln un
    have bd := scale_est k m T B hk pm pT pb rfl
    have short : 2*(u-j*M k (k*n)) ≤ T^(k-1) := by
      apply Nat.le_of_mul_le_mul_left _ pm
      calc
        m*(2*(u-j*M k (k*n))) = 2*(m*(u-j*M k (k*n))) := by ring
        _ ≤ 2*(G*u) := Nat.mul_le_mul_left _ gap
        _ ≤ 2*(G*(2*C*(F*T^(k-1)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (up.trans (Nat.mul_le_mul_left _ bd)))
        _ = (2*G*(2*C)*F)*T^(k-1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have diff : (D:ℤ) ∣ (M k (k*n):ℤ)-M k (k*m) := by
      rw [(palette hk pm).1,(palette hk (by omega : 0 < n)).1,
        show k*n-1=k*m-1+k*(n-m) by rw [Nat.mul_sub];have := Nat.mul_le_mul_left k hn;omega]
      exact choose_dvd _ _ _ D (by omega) (dvd_mul_of_dvd_right gn k)
    have sub : D ∣ u-j*M k (k*n) := by
      apply Int.natCast_dvd_natCast.mp
      rw [Int.natCast_sub ln,Nat.cast_mul]
      rw [show (u:ℤ)-j*(M k (k*n):ℤ) =
        ((u:ℤ)-j*(M k (k*m):ℤ))-j*((M k (k*n):ℤ)-M k (k*m)) by ring]
      exact dvd_sub dvd (dvd_mul_of_dvd_right diff _)
    obtain ⟨s,hs⟩ := sub
    have sl := Nat.le_mul_of_pos_left s pD
    refine ⟨n,j,s,hn,pj,by omega,?_⟩
    rw [ee]
    exact_mod_cast (show u=j*M k (k*n)+D*s by omega)
end MO390539.ShiftRigidity

/-!
MO390539. Proof of the single-star rigidity statement.
Author: qtyan0721, with OpenAI Codex assistance. Apache-2.0.
The identity for M is adapted from @snowmanonice's parent reduction.
-/
namespace MO390539.ShiftRigidity
open OMA.S_mo_390539 Finset

private theorem palette_id {k m : ℕ} (hk : 2 < k) (hm : 0 < m) :
    M k (k*m) = (k*m-1).choose (k-1) := by
  have hn : 0 < k*m := by positivity
  have e := Nat.add_one_mul_choose_eq (k*m-1) (k-1)
  rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel (show 1 ≤ k by omega)] at e
  unfold M
  apply Nat.div_eq_of_eq_mul_right hn
  exact (mul_comm _ _).trans e.symm

private theorem palette_positive {k m : ℕ} (hk : 2 < k) (hm : 0 < m) :
    0 < (M k (k*m) : ℤ) := by
  rw [palette_id hk hm]
  exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right (Nat.le_mul_of_pos_right k hm) 1)

theorem star_escape : MO390539.Local.H1 := by
  intro k C hk
  have pq : 0 < k-1 := by omega
  obtain ⟨D,K,L,pD,pL,shifts⟩ := transversal_short_periods (k-1) k C pq (by omega)
  refine ⟨D,pD,?_⟩
  intro r pr
  obtain ⟨m₀,scales⟩ := approx k C D K L r hk pD pL pr
  refine ⟨m₀,?_⟩
  intro m hm pm S sc bound inj
  obtain ⟨T,pT,small,nearby⟩ := scales m hm pm
  let H := T^(k-1)
  let N := K*(change (k-1) (k*m-1) (k*((k-1)*T)) L).natAbs
  let A : ℤ := M k (k*m)
  let U : ℤ := (C:ℤ)*A
  have pa : 0 < A := palette_positive hk pm
  have ps : (S.card : ℤ) = A := by unfold A; exact_mod_cast sc
  have km := Nat.le_mul_of_pos_right k pm
  have per : ∀ t < H, controlled S ((D:ℤ)*t) N := by
    apply shifts (k*m-1) T (Nat.choose_pos (by omega)) pT S
    · rwa [← palette_id hk pm]
    · rwa [← palette_id hk pm]
    · intro i _
      have eq : k*m-1+k*i = k*(m+i)-1 := by rw [Nat.mul_add]; omega
      rw [eq,← palette_id hk (by omega : 0 < m+i)]
      exact inj _ (by omega)
  let G := dense S D H
  have few : (S \ G).card ≤ 4*N := few_sparse (pow_pos pT _) per
  have gb (y) (hy : y ∈ G) : -U ≤ y ∧ y ≤ U := by
    have z : (y.natAbs : ℤ) ≤ U := by
      unfold U A
      exact_mod_cast bound y (mem_filter.mp hy).1
    omega
  have sep : ∀ u ∈ G, ∀ v ∈ G, ∀ j : ℕ, 0 < j → (j:ℤ)*A ≤ v-u →
      (D : ℤ) ∣ v-u-(j:ℤ)*A → False := by
    intro u hu v hv j pj le div
    have lb : A ≤ v-u :=
      (show A ≤ (j:ℤ)*A by simpa using
        mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ j by omega) pa.le).trans le
    have ub : v-u ≤ 2*(C:ℤ)*A := by
      rw [mul_assoc]
      change v-u ≤ 2*U
      have l := gb u hu
      have h := gb v hv
      omega
    obtain ⟨n,b,s,hn,pb,half,eq⟩ := nearby (v-u) lb ub ⟨j,pj,le,div⟩
    exact no_overlap hu hv (palette_positive hk (pm.trans_le hn)) (inj n hn) pb half eq
  obtain ⟨lo,hi,E,ce,out⟩ := class_hull pa ps gb sep
  refine ⟨lo,hi,E,?_,out⟩
  calc
    r*E.card ≤ r*(2*(4*N)) := Nat.mul_le_mul_left _ (ce.trans (Nat.mul_le_mul_left _ few))
    _ = 8*r*N := by ring
    _ ≤ M k (k*m) := small

end MO390539.ShiftRigidity

namespace MO390539.ShiftRigidity
open OMA.S_mo_390539 Finset
theorem params_all (k C D K : ℕ) (hk : 2 < k) (pD : 0 < D) (pK : 0 < K) :
    ∃ r m₀ : ℕ, 0 < r ∧ ∀ m ≥ m₀, ∃ n H e : ℕ,
    0 < m ∧ m < n ∧ (4*K)^2 * H ≤ (k*m).choose (k-1) ∧
    4*(k*m*e) < (k*n-k*m) * (3*(k*m).choose (k-1)) ∧ 0 < H ∧
    0 < M k (k*m) ∧ M k (k*m) ≤ M k (k*n) ∧
    (D : ℤ) ∣ ((M k (k*n) : ℤ) - M k (k*m)) ∧
    (C+1)*(M k (k*n)-M k (k*m)) ≤ H ∧ 2*(M k (k*m)/r) ≤ e := by
  let t := (4*K)^2 * (C+1)
  let s := 4*k*t
  have pt : 0 < t := by unfold t; positivity
  have ps : 0 < s := by unfold s; positivity
  let g := (k-1).factorial*D
  have pg : 0 < g := Nat.mul_pos (Nat.factorial_pos _) pD
  have px := Nat.mul_pos ps pg
  refine ⟨16*s,s*g,by positivity,?_⟩
  intro m hm
  let x := m/(s*g)
  let h := g*x
  let A := M k (k*m)
  let d := M k (k*(m+h))-A
  have pm := px.trans_le hm
  have po : 0 < x := Nat.div_pos hm px
  have ph : 0 < h := Nat.mul_pos pg po
  have lower : s*h ≤ m := by
    unfold h x
    rw [← mul_assoc]
    exact Nat.mul_div_le _ _
  have upper : m ≤ 2*s*h := by
    have e : m < (x+1)*(s*g) := (Nat.div_lt_iff_lt_mul px).mp (by omega)
    calc
      m ≤ (x+1)*(s*g) := e.le
      _ ≤ (2*x)*(s*g) := Nat.mul_le_mul_right _ (by omega)
      _ = 2*s*h := by unfold h; ring
  have km := Nat.le_mul_of_pos_right k pm
  have pa : 0 < A := by
    unfold A
    rw [(palette hk pm).1]
    exact Nat.choose_pos (by omega)
  have ub : A ≤ (k*m).choose (k-1) := by
    unfold A
    rw [(palette hk pm).1]
    exact Nat.choose_le_choose _ (by omega)
  have lt := palette_lt hk pm ph
  have pd : 0 < d := Nat.sub_pos_of_lt lt
  have mc : M k (k*(m+h)) = A+d := (Nat.add_sub_of_le lt.le).symm
  have close := near hk pt pm ph lower (rfl : M k (k*m) = A) mc
  refine ⟨m+h,(C+1)*d,2*(A/(16*s)),pm,by omega,?_,?_,
    Nat.mul_pos (by omega) pd,pa,lt.le,?_,le_rfl,le_rfl⟩
  · rw [← mul_assoc]
    change t*d ≤ _
    exact (Nat.mul_le_mul_right d (Nat.le_mul_of_pos_left t (by decide : 0 < 3))).trans (close.trans ub)
  · rw [Nat.mul_add,Nat.add_sub_cancel_left]
    calc
      4*(k*m*(2*(A/(16*s)))) ≤ 4*(k*(2*s*h)*(2*(A/(16*s)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ upper))
      _ = k*h*(16*s*(A/(16*s))) := by ring
      _ ≤ k*h*A := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ < k*h*(3*(k*m).choose (k-1)) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  · rw [(palette hk pm).1,(palette hk (by omega : 0 < m+h)).1,
       show k*(m+h)-1=k*m-1+k*h by rw [Nat.mul_add]; omega]
    exact choose_dvd _ _ _ D (by omega) (dvd_mul_of_dvd_right (dvd_mul_right g _) _)

namespace OMAHelp
open Finset

/-- Apart from a bounded set of bins, translating by a bounded multiple of
A or B keeps a point inside the same interval for its residue. -/
theorem geometric (A B D C H : ℕ) (lo hi : ℤ → ℤ)
    (hA : 0 < A) (hAB : A ≤ B) (hdvd : (D : ℤ) ∣ ((B : ℤ) - A))
    (hD : 0 < D) (hH : 0 < H) (hwidth : (C + 1) * (B - A) ≤ H) :
    ∃ L : Finset ℕ, L.card ≤ 2 + 4 * D * (2 * C + 1) ∧
      ∀ x y j : ℤ, 0 ≤ x → x < (B : ℤ) → x.toNat / H ∉ L →
      (x < (A : ℤ) ∧ (y = x + j * (A : ℤ) → j.natAbs ≤ C →
      lo (y % (D : ℤ)) ≤ y → y < hi (y % (D : ℤ)) →
      lo ((x + j * (B : ℤ)) % (D : ℤ)) ≤ x + j * (B : ℤ) ∧
      x + j * (B : ℤ) < hi ((x + j * (B : ℤ)) % (D : ℤ)))) := by
  let bins : ℤ → Finset ℕ := fun t => {t.toNat / H, t.toNat / H + 1}
  have two (t : ℤ) : #(bins t) ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  have cover (t x : ℤ) (hl : t ≤ x) (hr : x < t + H) : x.toNat / H ∈ bins t := by
    have h₁ : t.toNat / H ≤ x.toNat / H := Nat.div_le_div_right (by omega)
    have h₂ : x.toNat / H ≤ (t.toNat + H) / H := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right t.toNat hH] at h₂
    simp only [bins, mem_insert, mem_singleton]
    omega
  let I := range D ×ˢ range (2 * C + 1)
  let blocks : ℕ × ℕ → Finset ℕ := fun p =>
    bins (lo p.1 - ((p.2 : ℤ) - C) * A) ∪ bins (hi p.1 - ((p.2 : ℤ) - C) * A - H)
  refine ⟨bins A ∪ I.biUnion blocks, ?_, ?_⟩
  · have four (p : ℕ × ℕ) (_ : p ∈ I) : #(blocks p) ≤ 4 := by
      exact (card_union_le _ _).trans (Nat.add_le_add (two _) (two _))
    refine (card_union_le _ _).trans (Nat.add_le_add (two _) ?_)
    refine (card_biUnion_le_card_mul I blocks 4 four).trans ?_
    simp only [I, card_product, card_range]
    exact le_of_eq (by ring)
  intro x y j hx hxB hxL
  have out := not_or.mp (mem_union.not.mp hxL)
  constructor
  · by_contra! hn
    have hw := (Nat.le_mul_of_pos_left (B - A) (Nat.succ_pos C)).trans hwidth
    exact out.1 (cover A x hn (by omega))
  intro hy hj hlo hhi
  have hmod : (x + j * (B : ℤ)) % (D : ℤ) = y % (D : ℤ) := by
    obtain ⟨u, hu⟩ := hdvd
    rw [show x + j * (B : ℤ) = y + j * u * (D : ℤ) by
      rw [hy, show (B : ℤ) = A + D * u by omega]
      ring]
    exact Int.add_mul_emod_self_right _ _ _
  rw [hmod]
  have bound : (j * ((B : ℤ) - A)).natAbs ≤ H := by
    rw [Int.natAbs_mul, Int.natAbs_sub_of_nonneg_of_le (by omega) (by omega)]
    simpa using (Nat.mul_le_mul_right (B - A) (show j.natAbs ≤ C + 1 by omega)).trans hwidth
  rw [mul_sub] at bound
  let r := y % (D : ℤ)
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrD : r < D := Int.emod_lt_of_pos _ (by omega)
  let p := (r.toNat, (j + C).toNat)
  have hp : p ∈ I := by
    simp only [p, I, mem_product, mem_range]
    omega
  have avoid : x.toNat / H ∉ blocks p := fun hm => out.2 (mem_biUnion.mpr ⟨p, hp, hm⟩)
  have e₁ : (p.1 : ℤ) = r := by simp [p, Int.toNat_of_nonneg hr₀]
  have e₂ : (p.2 : ℤ) - C = j := by simp only [p]; omega
  dsimp only [blocks] at avoid
  rw [e₁, e₂] at avoid
  change lo r ≤ y at hlo
  change y < hi r at hhi
  constructor
  · change lo r ≤ _
    by_contra! hn
    exact avoid (mem_union.mpr (Or.inl (cover _ x (by omega) (by omega))))
  · change _ < hi r
    by_contra! hn
    exact avoid (mem_union.mpr (Or.inr (cover _ x (by omega) (by omega))))

end OMAHelp

open OMA.S_mo_390539 Finset

namespace OMAHelp

private lemma bins (B H : ℕ) (pH : 0 < H) :
    (∀ i ∈ range B, (Ico (↑(i*H) : ℤ) ↑((i+1)*H)).card ≤ H) ∧
    (∀ x : ℤ, 0 ≤ x → x < (B:ℤ) →
     x.toNat / H ∈ range B ∧
     x ∈ Ico (↑(x.toNat / H * H) : ℤ) ↑((x.toNat/H+1)*H)) := by
  constructor
  · intro i _
    rw [Int.card_Ico, Nat.add_mul, one_mul]
    omega
  · intro x hx hi
    refine ⟨mem_range.mpr ((Nat.div_le_self _ _).trans_lt (by omega)), mem_Ico.mpr ?_⟩
    have l := Nat.div_mul_le_self x.toNat H
    have u := (Nat.div_lt_iff_lt_mul pH).mp (Nat.lt_succ_self (x.toNat / H))
    have xe : (x.toNat:ℤ) = x := by omega
    exact ⟨(Int.ofNat_le.mpr l).trans xe.le,xe.ge.trans_lt (Int.ofNat_lt.mpr u)⟩

private lemma rep (A C : ℕ) (pA : 0 < A)
    (S : Finset ℤ) (card : S.card = A) (bd : ∀ y ∈ S, y.natAbs ≤ C*A)
    (inj : Set.InjOn (fun x : ℤ => x % (A : ℤ)) (↑S))
    (x : ℤ) (hx : 0 ≤ x) (ha : x < (A:ℤ)) :
    ∃ j : ℤ, j.natAbs ≤ C ∧ x+j*A ∈ S := by
  have pos : (0:ℤ) < A := by omega
  have im : S.image (fun y => y % (A:ℤ)) = Ico 0 (A:ℤ) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y,_,rfl⟩ := mem_image.mp hz
      exact mem_Ico.mpr ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩
    · rw [Int.card_Ico,card_image_of_injOn inj,card]
      omega
  obtain ⟨y,hy,eq⟩ := mem_image.mp (im.symm ▸ mem_Ico.mpr ⟨hx,ha⟩ :
    x ∈ S.image (fun y => y % (A:ℤ)))
  refine ⟨y/(A:ℤ),?_,?_⟩
  · have lim : |y| ≤ (C:ℤ)*A := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast bd y hy
    have ⟨l,u⟩ := abs_le.mp lim
    have h1 := Int.ediv_le_of_le_mul pos u
    rw [← neg_mul] at l
    have h2 := (Int.le_ediv_iff_mul_le pos).mpr l
    omega
  · change y % (A:ℤ) = x at eq
    rw [← eq,Int.emod_add_ediv_mul]
    exact hy

private lemma exceptions (A B D C H r : ℕ) (pA : 0 < A) (pr : 0 < r)
    (lo hi : ℤ → ℤ) (E L : Finset ℤ) (J : Finset ℕ)
    (card : L.card = A) (bd : ∀ y ∈ L, y.natAbs ≤ C*A)
    (inj : Set.InjOn (fun x : ℤ => x % (A : ℤ)) (↑L))
    (few : r * E.card ≤ A)
    (geom : ∀ x y j : ℤ, 0 ≤ x → x<(B:ℤ) → x.toNat/H ∉ J →
       (x<(A:ℤ) ∧ (y=x+j*(A:ℤ) → j.natAbs ≤ C →
         lo (y%(D:ℤ)) ≤ y → y<hi (y%(D:ℤ)) →
         lo ((x+j*(B:ℤ))%(D:ℤ)) ≤ x+j*(B:ℤ) ∧
         x+j*(B:ℤ)<hi ((x+j*(B:ℤ))%(D:ℤ)))))
    (shape : ∀ y : ℤ, y ∉ E → (y ∈ L ↔ lo (y%(D:ℤ)) ≤ y ∧ y < hi (y%(D:ℤ)))) :
    ∃ F : Finset ℤ, F.card ≤ 2*(A/r) ∧ ∀ x : ℤ, 0 ≤ x → x<(B:ℤ) →
      (∀ y ∈ L, y % (B:ℤ) ≠ x) → x.toNat/H ∉ J → x ∈ F := by
  classical
  refine ⟨E.image (fun y => y % (A:ℤ)) ∪ E.image (fun y => y % (B:ℤ)),?_,?_⟩
  · have le : E.card ≤ A/r := (Nat.le_div_iff_mul_le pr).mpr (by rw [mul_comm];exact few)
    apply le_trans (card_union_le _ _)
    rw [two_mul]
    exact Nat.add_le_add (card_image_le.trans le) (card_image_le.trans le)
  intro x hx xb hole out
  have xa := (geom x 0 0 hx xb out).1
  obtain ⟨j,hj,mem⟩ := rep A C pA L card bd inj x hx xa
  by_cases h : x + j*(A:ℤ) ∈ E
  · exact mem_union_left _ (mem_image.mpr ⟨_,h,(Int.add_mul_emod_self_right _ _ _).trans
      (Int.emod_eq_of_lt hx xa)⟩)
  obtain ⟨hl,hu⟩ := (shape _ h).mp mem
  have inside := (geom x (x+j*A) j hx xb out).2 rfl hj hl hu
  have eq : (x+j*B) % (B:ℤ) = x :=
    (Int.add_mul_emod_self_right _ _ _).trans (Int.emod_eq_of_lt hx xb)
  by_cases h' : x + j*(B:ℤ) ∈ E
  · exact mem_union_right _ (mem_image.mpr ⟨_,h',eq⟩)
  exact (hole _ ((shape _ h').mpr inside) eq).elim

end OMAHelp

theorem missingTransfer : MO390539.Local.H2 := by
  intro k C D hk pD
  let K := 2 + 4*D*(2*C+1)
  have pK : 0 < K := by unfold K; omega
  obtain ⟨r,m₀,pr,chooseSize⟩ := params_all k C D K hk pD pK
  refine ⟨r,m₀,pr,?_⟩
  intro m mm
  obtain ⟨n,H,e,pm,lt,small,gap,pH,pa,le,dvd,width,err⟩ := chooseSize m mm
  obtain ⟨cap,codes⟩ := OMAHelp.bins (M k (k*n)) H pH
  refine ⟨n,K,H,e,range (M k (k*n)),fun x => x.toNat / H,
    fun i => Ico (↑(i*H) : ℤ) ↑((i+1)*H),pm,lt,pK,small,gap,cap,codes,?_⟩
  rintro S card bd inj ⟨lo,hi,E,few,shape⟩
  obtain ⟨J,js,geom⟩ := OMAHelp.geometric _ _ D C H lo hi pa le dvd pD pH width
  obtain ⟨F,fs,cover⟩ := OMAHelp.exceptions _ _ D C H r pa pr lo hi E S J card bd inj few geom shape
  exact ⟨J,F,js,fs.trans err,cover⟩

end MO390539.ShiftRigidity

open OMA.S_mo_390539

/-- Uniform escape from every interval of bounded relative width.
The threshold depends only on k and C, before the level, the coloring,
and the center are supplied. -/
theorem MO390539.escape (k C : ℕ) (hk : 2 < k) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ f : (Fin k → ℕ) → ℤ,
    (∀ t ≥ m, IsColoring k (k*t) f) → ∀ z : ℤ,
    ∃ a : Fin k → ℕ, StrictMono a ∧ (∀ i, a i < k*m) ∧
      C*M k (k*m) < (f a - z).natAbs := by
  obtain ⟨m₀,h⟩ := MO390539.Local.combine MO390539.ShiftRigidity.star_escape
    MO390539.ShiftRigidity.missingTransfer k C hk
  refine ⟨m₀,?_⟩
  intro m mm f all z
  let g (a : Fin k → ℕ) := f a - z
  have cg : ∀ t ≥ m, IsColoring k (k*t) g := by
    intro t ht a b ha hb ba bb eq
    apply all t ht a b ha hb ba bb
    let A := (M k (k*t) : ℤ)
    calc
      f a % A = (g a + z) % A := by rw [show g a + z=f a by unfold g; omega]
      _ = (g b + z) % A := by rw [Int.add_emod,eq,← Int.add_emod]
      _ = f b % A := by rw [show g b + z=f b by unfold g; omega]
  by_contra no
  apply h m mm g cg
  intro a sm bd
  exact le_of_not_gt (fun big => no ⟨a,sm,bd,big⟩)

theorem OMA.solution : OMA.R_mo_390539_R2_H2_R1.H1 := by
  intro k f hk _ C bounded _ all
  obtain ⟨m₀,h⟩ := MO390539.escape k C hk
  have fromHere : ∀ t ≥ m₀+1, IsColoring k (k*t) f := by
    intro t ht
    exact all (k*t) (Nat.mul_pos (by omega) (by omega)) (dvd_mul_right k t)
  obtain ⟨a,sm,bd,big⟩ := h (m₀+1) (by omega) f fromHere 0
  rw [sub_zero] at big
  exact big.not_ge (bounded (m₀+1) (by omega) a sm bd)
