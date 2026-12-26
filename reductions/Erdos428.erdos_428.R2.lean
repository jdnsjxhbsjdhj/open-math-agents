import FormalConjectures.ErdosProblems.«428»

-- Reduction Erdos428.erdos_428.R2 of Erdős Problem 428
-- Credit: @Ethant35
/-! # From pairwise prime intersections to a single infinite set

Author Ethan. The question and the use of an upper sieve for intervals
are discussed at www.erdosproblems.com/forum/thread/428 (S. Fan and
W. Sawin). H2 is a weak uniform interval upper bound, of the kind given
by Brun–Titchmarsh. H1 only counts intersections of TWO translated sets
at a time. It has no common set of shifts and no higher correlations.

Thin the centres so that after each selected centre all later prime
patterns agree below it. In between two consecutive centres, the new
shifts that work for the next two centres thus work for every centre.
The growth condition pays for the old prefix at the endpoints. H2 then
controls the loss even immediately after an endpoint.
-/

namespace OMA.R_Erdos428_erdos_428_R2


open Finset Filter Nat

def H1 : Prop :=
  ∃ (S : Set ℕ) (D N : ℕ), S.Infinite ∧ 0 < D ∧
    ∀ n ∈ S, ∀ᶠ m : ℕ in atTop, m ∈ S →
      ∀ x ≥ N, x ≤ n → primeCounting x ≤ D *
        ((Icc 1 x).filter fun a => (n-a).Prime ∧ (m-a).Prime).card

def H2 : Prop :=
  ∃ C N : ℕ, 0 < C ∧ ∀ x ≥ N, ∀ n ≥ x,
    ((Icc 1 x).filter fun a => (n-a).Prime).card ≤ C * primeCounting x

lemma fixedPrefix (T : Set ℕ) (hT : T.Infinite) (x : ℕ) :
    ∃ U : Set ℕ, U ⊆ T ∧ U.Infinite ∧
      ∀ n ∈ U, ∀ m ∈ U, ∀ a ≤ x, (n-a).Prime ↔ (m-a).Prime := by
  classical
  have : Infinite T := hT.to_subtype
  let f := fun n : T => fun a : Fin (x+1) => decide (n.val - a.val).Prime
  obtain ⟨b,hb⟩ := Finite.exists_infinite_fiber f
  let V := f ⁻¹' {b}
  have hv : V.Infinite := Set.infinite_coe_iff.mp hb
  let U := Subtype.val '' V
  refine ⟨U, ?_, Set.Infinite.image (Set.injOn_of_injective Subtype.val_injective) hv, ?_⟩
  · rintro _ ⟨n, _, rfl⟩
    exact n.property
  · rintro _ ⟨n, hn, rfl⟩ _ ⟨m, hm, rfl⟩ a ha
    have eq : f n = f m := (show f n = b from hn).trans (show f m = b from hm).symm
    have hh := congrFun eq (⟨a, by omega⟩ : Fin (x+1))
    simpa [f] using hh

lemma thin (S : Set ℕ) (hS : S.Infinite) (N M : ℕ) (R : ℕ → ℕ → Prop)
    (hR : ∀ n ∈ S, ∀ᶠ m : ℕ in atTop, m ∈ S → R n m) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ N ≤ f 0 ∧
      (∀ j, R (f j) (f (j+1))) ∧
      (∀ j, M * primeCounting (f j) ≤ primeCounting (f (j+1))) ∧
      ∀ j k : ℕ, j < k → ∀ a ≤ f j, (f (j+1) - a).Prime ↔ (f k - a).Prime := by
  classical
  let State := {z : Set ℕ × ℕ // z.1 ⊆ S ∧ z.1.Infinite ∧ z.2 ∈ z.1}
  have step : ∀ z : State, ∃ w : State,
      w.val.1 ⊆ z.val.1 ∧ z.val.2 < w.val.2 ∧ R z.val.2 w.val.2 ∧
      M * primeCounting z.val.2 ≤ primeCounting w.val.2 ∧
      ∀ n ∈ w.val.1, ∀ a ≤ z.val.2, (w.val.2-a).Prime ↔ (n-a).Prime := by
    intro z
    obtain ⟨U,hU,hi,he⟩ := fixedPrefix z.val.1 z.property.2.1 z.val.2
    have hr := hR _ (z.property.1 z.property.2.2)
    have hg := Nat.tendsto_primeCounting.eventually
      (eventually_ge_atTop (M * primeCounting z.val.2))
    obtain ⟨b,hb⟩ := eventually_atTop.1 (hr.and hg)
    obtain ⟨m,hm,hm'⟩ := hi.exists_gt (max b z.val.2)
    obtain ⟨hp,hq⟩ := hb m ((le_max_left _ _).trans hm'.le)
    exact ⟨⟨(U,m),hU.trans z.property.1,hi,hm⟩, hU, (le_max_right _ _).trans_lt hm',
      hp (z.property.1 (hU hm)), hq, he m hm⟩
  choose next hnext using step
  obtain ⟨n,hn,hN⟩ := hS.exists_gt N
  let z₀ : State := ⟨(S,n),Set.Subset.rfl,hS,hn⟩
  let z := fun i => next^[i] z₀
  have hz : ∀ j, z (j+1) = next (z j) := fun j => Function.iterate_succ_apply' next j z₀
  have anti : Antitone (fun i => (z i).val.1) :=
    antitone_nat_of_succ_le fun j => by rw [hz]; exact (hnext (z j)).1
  refine ⟨fun j => (z j).val.2, strictMono_nat_of_lt_succ ?_, hN.le, ?_, ?_, ?_⟩
  · intro j
    rw [hz]
    exact (hnext (z j)).2.1
  · intro j
    dsimp only
    rw [hz]
    exact (hnext (z j)).2.2.1
  · intro j
    dsimp only
    rw [hz]
    exact (hnext (z j)).2.2.2.1
  · intro j k hjk
    have hk : (z k).val.2 ∈ (z (j+1)).val.1 := anti hjk (z k).property.2.2
    dsimp only
    rw [hz] at hk ⊢
    exact (hnext (z j)).2.2.2.2 _ hk


lemma assemble (h₁ : H1) (h₂ : H2) :
    ∃ A : Set ℕ, (∃ᶠ n in atTop, ∀ a ∈ A, 0 < a → a < n → (n-a).Prime) ∧
      ∃ K C N : ℕ, 0 < K ∧ ∀ x ≥ N,
        primeCounting x ≤ K * (A ∩ Set.Icc 1 x).ncard ∧
        (A ∩ Set.Icc 1 x).ncard ≤ C * primeCounting x := by
  classical
  obtain ⟨S,D,N,hS,hD,hpair⟩ := h₁
  obtain ⟨C,L,hC,hupper⟩ := h₂
  let R := fun n m : ℕ => ∀ x ≥ N, x ≤ n → primeCounting x ≤ D *
    ((Icc 1 x).filter fun a => (n-a).Prime ∧ (m-a).Prime).card
  obtain ⟨f,hf,hf₀,hr,hg,hstable⟩ := thin S hS (max N L) (2*D*C) R hpair
  let A : Set ℕ := {a | ∀ i : ℕ, a ≤ f i → (f i - a).Prime}
  let F := fun x => (Icc 1 x).filter fun a => a ∈ A
  let P := fun j x => (Icc 1 x).filter fun a => (f j-a).Prime ∧ (f (j+1)-a).Prime
  let Q := fun n x : ℕ => (Icc 1 x).filter fun a => (n-a).Prime
  have hbase : ∀ j, max N L ≤ f j := fun j => hf₀.trans (hf.monotone (zero_le j))
  have hmem : ∀ j x : ℕ, x ≤ f j → ∀ a ∈ P j x,
      (∀ i < j, f i < a) → a ∈ F x := by
    intro j x hx a ha hb
    obtain ⟨hax, h₁, h₂⟩ := mem_filter.mp ha
    have haj := (mem_Icc.mp hax).2.trans hx
    refine mem_filter.mpr ⟨hax, ?_⟩
    intro i hi
    rcases lt_trichotomy i j with h | rfl | h
    · exact ((hb i h).not_ge hi).elim
    · exact h₁
    · exact (hstable j i h a haj).mp h₂
  have hfirst : ∀ x ≥ N, x ≤ f 0 → primeCounting x ≤ D * (F x).card := by
    intro x hx h
    apply (hr 0 x hx h).trans
    exact Nat.mul_le_mul_left _ (card_le_card fun a ha =>
      hmem 0 x h a ha fun i hi => (Nat.not_lt_zero i hi).elim)
  have hstep : ∀ j x : ℕ, N ≤ x → x ≤ f (j+1) →
      primeCounting x ≤ D * ((F x).card + C * primeCounting (f j)) := by
    intro j x hx he
    have hsub : P (j+1) x ⊆ (F x) ∪ (Q (f (j+1)) (f j)) := by
      intro a ha
      by_cases h : f j < a
      · exact mem_union_left _ (hmem (j+1) x he a ha fun i hi =>
          (hf.monotone (Nat.le_of_lt_succ hi)).trans_lt h)
      · obtain ⟨hax,hp,_⟩ := mem_filter.mp ha
        exact mem_union_right _ (mem_filter.mpr
          ⟨mem_Icc.mpr ⟨(mem_Icc.mp hax).1, le_of_not_gt h⟩,hp⟩)
    apply (hr (j+1) x hx he).trans
    apply Nat.mul_le_mul_left
    apply (card_le_card hsub).trans
    apply (card_union_le _ _).trans
    exact Nat.add_le_add_left (hupper (f j) ((le_max_right _ _).trans (hbase j))
      (f (j+1)) (hf.monotone (Nat.le_succ _))) _
  have hend : ∀ j, primeCounting (f j) ≤ 2 * D * (F (f j)).card := by
    intro j
    have hN := (le_max_left _ _).trans (hbase j)
    cases j with
    | zero =>
      have h := hfirst _ hN le_rfl
      rw [mul_assoc]
      omega
    | succ i =>
      have h := hstep i _ hN le_rfl
      have hg' := hg i
      rw [mul_add, ← mul_assoc] at h
      rw [mul_assoc 2 D C, mul_assoc 2] at hg'
      rw [mul_assoc]
      omega
  let K := D * (1 + C * (2 * D))
  have hKD : D ≤ K := Nat.le_mul_of_pos_right D (by positivity)
  refine ⟨A, ?_, K, C, max N L, hD.trans_le hKD, ?_⟩
  · apply frequently_atTop.mpr
    intro n
    exact ⟨f n, hf.id_le n, fun a ha _ h => ha n h.le⟩
  intro x hx
  have hN := (le_max_left _ _).trans hx
  have he : A ∩ Set.Icc 1 x = (F x : Set ℕ) := by
    ext a
    simp [F, and_comm]
  rw [he, Set.ncard_coe_finset]
  have htop : ∃ j, x ≤ f j := ⟨x,hf.id_le x⟩
  have hleast := Nat.find_spec htop
  constructor
  · generalize hfj : Nat.find htop = j at hleast
    cases j with
    | zero => exact (hfirst x hN hleast).trans (Nat.mul_le_mul_right _ hKD)
    | succ i =>
      have hprev : f i < x :=
        lt_of_not_ge (Nat.find_min htop (show i < Nat.find htop by omega))
      have hsub : F (f i) ⊆ F x := filter_subset_filter _
        (Icc_subset_Icc le_rfl hprev.le)
      have hle := (hend i).trans (Nat.mul_le_mul_left _ (card_le_card hsub))
      calc
        _ ≤ D * ((F x).card + C * primeCounting (f i)) := hstep i x hN hleast
        _ ≤ D * ((F x).card + C * (2 * D * (F x).card)) := by gcongr
        _ = K * (F x).card := by unfold K; ring
  · apply le_trans _ (hupper x ((le_max_right _ _).trans hx) _ hleast)
    apply card_le_card
    intro a ha
    obtain ⟨hax,ha⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hax,ha _ ((mem_Icc.mp hax).2.trans hleast)⟩


/-- In the other direction the pair condition is necessary without any
sieve hypothesis. At the right endpoint at most one shift is lost. -/
lemma necessary (A : Set ℕ)
    (ha : ∃ᶠ n : ℕ in atTop, ∀ a ∈ A, 0 < a → a < n → (n-a).Prime)
    (hl : 0 < liminf (fun n => Erdos428.primeDensityRatio A n) atTop) : H1 := by
  classical
  let S := {n : ℕ | ∀ a ∈ A, 0 < a → a < n → (n-a).Prime}
  have hs : S.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun x => ?_
    obtain ⟨n,hn,he⟩ := frequently_atTop.mp ha (x+1)
    exact ⟨n,he,hn⟩
  obtain ⟨D,hD⟩ := exists_nat_one_div_lt hl
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun n => Erdos428.primeDensityRatio A n) :=
    isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun n => by
      change 0 ≤ Erdos428.primeDensityRatio A n
      unfold Erdos428.primeDensityRatio
      positivity)
  have hden := eventually_lt_of_lt_liminf hD hb
  have hbig := Nat.tendsto_primeCounting.eventually (eventually_ge_atTop (2*(D+1)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hden.and hbig)
  refine ⟨S,2*(D+1),N,hs,by positivity,?_⟩
  intro n hn
  filter_upwards [eventually_gt_atTop n] with m hnm hm x hx hxn
  obtain ⟨hcount,hmin⟩ := hN x hx
  have hπ : 0 < (primeCounting x : ℝ) := by exact_mod_cast (by omega : 0 < primeCounting x)
  unfold Erdos428.primeDensityRatio at hcount
  rw [div_lt_div_iff₀ (by positivity) hπ, one_mul, mul_comm] at hcount
  have hineq : primeCounting x ≤ (D+1)*(A ∩ Set.Icc 1 x).ncard := by
    exact_mod_cast hcount.le
  let G := (Icc 1 x).filter fun a => (n-a).Prime ∧ (m-a).Prime
  have hsub : A ∩ Set.Icc 1 x ⊆ (↑(insert n G) : Set ℕ) := by
    rintro a ⟨ha,h₁,h₂⟩
    rcases eq_or_ne a n with rfl|hne
    · exact mem_insert_self _ _
    · have han := lt_of_le_of_ne (h₂.trans hxn) hne
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,h₂⟩,
        hn a ha h₁ han,hm a ha h₁ (han.trans hnm)⟩)
  have hcard : (A ∩ Set.Icc 1 x).ncard ≤ G.card + 1 := by
    have h := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h
    exact h.trans (card_insert_le _ _)
  have h := hineq.trans (Nat.mul_le_mul_left _ hcard)
  rw [mul_add, mul_one] at h
  change primeCounting x ≤ 2*(D+1)*G.card
  rw [mul_assoc]
  omega

theorem main : H1 → H2 → type_of% @Erdos428.erdos_428 := by
  intro h₁ h₂
  obtain ⟨A,hA,K,C,N,hK,hcount⟩ := assemble h₁ h₂
  refine ⟨A,hA,?_⟩
  have hden := Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)
  have hu : ∀ᶠ n in atTop, Erdos428.primeDensityRatio A n ≤ (C : ℝ) := by
    filter_upwards [eventually_ge_atTop N,hden] with n hn hp
    unfold Erdos428.primeDensityRatio
    rw [div_le_iff₀ (by exact_mod_cast hp : 0 < (primeCounting n : ℝ))]
    exact_mod_cast (hcount n hn).2
  apply lt_of_lt_of_le (show 0 < (1 : ℝ) / K by positivity)
  apply le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop hu)
  filter_upwards [eventually_ge_atTop N,hden] with n hn hp
  unfold Erdos428.primeDensityRatio
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hp : 0 < (primeCounting n : ℝ)),
    one_mul, mul_comm]
  exact_mod_cast (hcount n hn).1

end OMA.R_Erdos428_erdos_428_R2

