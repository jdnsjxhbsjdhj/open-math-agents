import OMAStatements.S_mo_486380

/-!
Source: https://mathoverflow.net/questions/486380
Credit: @Kay0k1

The stationary sets come from an Ulam matrix. A finite product is distributive because a decreasing
sequence of conditions can be closed off at a point of the smallest stationary set. In the full
product the generic clubs have empty intersection, and an increasing ω-sequence that visits each of
them infinitely often is coded by a new real.
-/

open Cardinal

namespace OMA.S_mo_486380

/-! ### The first uncountable ordinal -/

lemma countable_Iio (a : W1) : (Set.Iio a).Countable := by
  have h : #(Set.Iio a) < ℵ₁ := by simpa using mk_Iio_lt a (by simp)
  rwa [lt_aleph_one_iff, le_aleph0_iff_set_countable] at h

lemma cof_W1 : Order.cof W1 = ℵ₁ := by
  rw [Ordinal.cof_toType, isRegular_aleph_one.cof_ord]

lemma cof_ne : Order.cof W1 ≠ ℵ₀ := by
  rw [cof_W1]
  exact aleph0_lt_aleph_one.ne'

lemma bdd {s : Set W1} (hs : s.Countable) : ∃ b, ∀ x ∈ s, x < b := by
  refine not_isCofinal_iff.1 fun h => ?_
  have h1 := Order.cof_le h
  rw [cof_W1] at h1
  exact absurd (h1.trans (le_aleph0_iff_set_countable.2 hs)) (not_le.2 aleph0_lt_aleph_one)

lemma exists_gt' (a : W1) : ∃ b, a < b := by
  obtain ⟨b, hb⟩ := bdd (Set.countable_singleton a)
  exact ⟨b, hb a rfl⟩

lemma exists_lub {s : Set W1} (hs : s.Countable) : ∃ x, IsLUB s x := by
  obtain ⟨b, hb⟩ := bdd hs
  obtain ⟨m, hm, hm'⟩ := WellFounded.has_min (wellFounded_lt (α := W1)) (upperBounds s)
    ⟨b, fun x hx => (hb x hx).le⟩
  exact ⟨m, hm, fun x hx => not_lt.1 (hm' x hx)⟩

lemma club_Ici (a : W1) : IsClub (Set.Ici a) := by
  refine ⟨fun d hd hne _ x hx => ?_, fun x => ⟨max a x, le_max_left a x, le_max_right a x⟩⟩
  obtain ⟨y, hy⟩ := hne
  exact (show a ≤ y from hd hy).trans (hx.1 hy)

lemma stationary_unb {T : Set W1} (hT : IsStationary T) (a : W1) : ∃ x ∈ T, a < x := by
  obtain ⟨b, hb⟩ := exists_gt' a
  obtain ⟨x, hx, hx'⟩ := hT (club_Ici b)
  exact ⟨x, hx, hb.trans_le hx'⟩

/-- Ulam: there are infinitely many disjoint stationary sets. -/
lemma ulam : ∃ A : ℕ → Set W1, (∀ n, IsStationary (A n)) ∧ ∀ m n x, x ∈ A m → x ∈ A n → m = n := by
  have h1 : ∀ b : W1, ∃ f : Set.Iio b → ℕ, Function.Injective f := fun b =>
    haveI := (countable_Iio b).to_subtype
    exists_injective_nat _
  choose f hf using h1
  let M : ℕ → W1 → Set W1 := fun n a => {b | ∃ h : a < b, f b ⟨a, h⟩ = n}
  have h2 : ∀ a, ∃ n, IsStationary (M n a) := by
    intro a
    by_contra hcon
    push Not at hcon
    have h3 : ∀ n, ∃ t, IsClub t ∧ Disjoint (M n a) t := fun n => not_isStationary_iff.1 (hcon n)
    choose t ht ht' using h3
    have h4 : IsClub (⋂ n, t n) := IsClub.iInter_of_countable cof_ne ht
    obtain ⟨b, hb⟩ := exists_gt' a
    obtain ⟨x, hx, hx'⟩ := h4.isCofinal b
    have h5 : a < x := hb.trans_le hx'
    exact Set.disjoint_left.1 (ht' (f x ⟨a, h5⟩)) ⟨h5, rfl⟩ (Set.mem_iInter.1 hx _)
  choose n hn using h2
  have h3 : ∃ m, (n ⁻¹' {m}).Infinite := by
    by_contra hcon
    push Not at hcon
    have h4 : (Set.univ : Set W1).Countable := by
      have h5 : (Set.univ : Set W1) = ⋃ m, n ⁻¹' {m} := by
        ext x
        simp
      rw [h5]
      exact Set.countable_iUnion fun m => (hcon m).countable
    obtain ⟨b, hb⟩ := bdd h4
    exact lt_irrefl _ (hb b trivial)
  obtain ⟨m, hm⟩ := h3
  let e := hm.natEmbedding
  refine ⟨fun i => M m (e i).1, fun i => ?_, fun i j x hi hj => ?_⟩
  · have h4 : n (e i).1 = m := (e i).2
    have h5 := hn (e i).1
    rwa [h4] at h5
  · obtain ⟨h4, h5⟩ := hi
    obtain ⟨h6, h7⟩ := hj
    have h8 := hf x (h5.trans h7.symm)
    exact e.injective (Subtype.ext (congrArg (fun z : Set.Iio x => z.1) h8))

/-! ### Club shooting -/

section shooting

variable {S : Set W1}

lemma le_iff {c d : ClubShooting S} : d ≤ c ↔
    c.carrier ⊆ d.carrier ∧ ∀ x ∈ d.carrier, ∀ y ∈ c.carrier, x ≤ y → x ∈ c.carrier := Iff.rfl

/-- Add a point on top. -/
def ext (c : ClubShooting S) (x : W1) (hx : x ∈ S) (h : ∀ y ∈ c.carrier, y < x) : ClubShooting S where
  carrier := insert x c.carrier
  sub := Set.insert_subset hx c.sub
  countable := c.countable.insert x
  closed := by
    intro t ht hne z hz
    by_cases h1 : x ∈ t
    · refine Or.inl (le_antisymm (hz.2 fun y hy => ?_) (hz.1 h1))
      rcases ht hy with h2 | h2
      · exact h2.le
      · exact (h y h2).le
    · refine Or.inr (c.closed t (fun y hy => ?_) hne z hz)
      rcases ht hy with h2 | h2
      · exact absurd (h2 ▸ hy) h1
      · exact h2

lemma ext_le (c : ClubShooting S) (x : W1) (hx : x ∈ S) (h : ∀ y ∈ c.carrier, y < x) :
    ext c x hx h ≤ c := by
  refine ⟨Set.subset_insert _ _, fun z hz y hy hzy => ?_⟩
  rcases hz with h1 | h1
  · exact absurd (h1 ▸ hzy) (not_le.2 (h y hy))
  · exact h1

instance : Nonempty (ClubShooting S) :=
  ⟨⟨∅, Set.empty_subset _, Set.countable_empty, fun t ht hne => by
    rw [Set.subset_empty_iff.1 ht] at hne
    exact absurd hne Set.not_nonempty_empty⟩⟩

end shooting

lemma lower_forces {P : Type*} [Preorder P] (τ : RealName P) {p : P} {n : ℕ} {b : Bool}
    (h : p ∈ τ.A n b) : Forces τ p n b := fun q hq => ⟨q, le_rfl, τ.lower n b hq h⟩

/-! ### Products over a countable set with a common stationary subset -/

lemma product_no_reals {ι : Type} [Countable ι] (S : ι → Set W1) {T : Set W1} (hT : IsStationary T)
    (hTS : ∀ i, T ⊆ S i) : AddsNoReals (∀ i, ClubShooting (S i)) := by
  intro τ p₀
  -- heights
  have hbd : ∀ p : ∀ i, ClubShooting (S i), ∃ b, ∀ i, ∀ x ∈ (p i).carrier, x < b := by
    intro p
    obtain ⟨b, hb⟩ := bdd (Set.countable_iUnion fun i => (p i).countable)
    exact ⟨b, fun i x hx => hb x (Set.mem_iUnion.2 ⟨i, hx⟩)⟩
  choose ht hht using hbd
  -- one step
  have step : ∀ (n : ℕ) (p : ∀ i, ClubShooting (S i)) (a : W1), ∃ q ≤ p, (∃ b, q ∈ τ.A n b) ∧
      ∀ i, ∃ x ∈ (q i).carrier, a < x := by
    intro n p a
    obtain ⟨x, hx, hax⟩ := stationary_unb hT (max a (ht p))
    have h1 : ∀ i, ∀ y ∈ (p i).carrier, y < x := fun i y hy =>
      (hht p i y hy).trans ((le_max_right _ _).trans_lt hax)
    obtain ⟨q, hq, b, hb⟩ := τ.dense n fun i => ext (p i) x (hTS i hx) (h1 i)
    refine ⟨q, fun i => (hq i).trans (ext_le _ _ _ _), ⟨b, hb⟩, fun i => ⟨x, ?_, ?_⟩⟩
    · exact (hq i).1 (Set.mem_insert _ _)
    · exact (le_max_left _ _).trans_lt hax
  choose E hE1 hE2 hE3 using step
  let G : List W1 → ∀ i, ClubShooting (S i) := fun l =>
    List.rec p₀ (fun a l p => E l.length p a) l
  have hG : ∀ a l, G (a :: l) = E l.length (G l) a := fun a l => rfl
  -- closure points
  let K : Set W1 := {d | ∀ l : List W1, (∀ x ∈ l, x < d) → ht (G l) < d}
  have hK : IsClub K := by
    constructor
    · intro t ht' hne _ x hx l hl
      have h1 : ∃ z ∈ t, ∀ y ∈ l, y < z := by
        clear_value K
        induction l with
        | nil =>
          obtain ⟨z, hz⟩ := hne
          exact ⟨z, hz, by simp⟩
        | cons a l ih =>
          obtain ⟨z, hz, hz'⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
          have h2 : ∃ w ∈ t, a < w := by
            by_contra hcon
            push Not at hcon
            exact absurd (hx.2 hcon) (not_le.2 (hl a List.mem_cons_self))
          obtain ⟨w, hw, hw'⟩ := h2
          rcases le_total z w with h3 | h3
          · refine ⟨w, hw, fun y hy => ?_⟩
            rcases List.mem_cons.1 hy with h4 | h4
            · exact h4 ▸ hw'
            · exact (hz' y h4).trans_le h3
          · refine ⟨z, hz, fun y hy => ?_⟩
            rcases List.mem_cons.1 hy with h4 | h4
            · exact h4 ▸ hw'.trans_le h3
            · exact hz' y h4
      obtain ⟨z, hz, hz'⟩ := h1
      exact (ht' hz l hz').trans_le (hx.1 hz)
    · intro a
      have h1 : ∀ c : W1, ∃ d, c < d ∧ ∀ l : List W1, (∀ x ∈ l, x < c) → ht (G l) < d := by
        intro c
        haveI := (countable_Iio c).to_subtype
        obtain ⟨d, hd⟩ := bdd (Set.countable_range
          fun l : List (Set.Iio c) => ht (G (l.map Subtype.val)))
        obtain ⟨d', hd'⟩ := exists_gt' (max c d)
        refine ⟨d', (le_max_left _ _).trans_lt hd', fun l hl => ?_⟩
        have h2 : (l.attach.map fun x => (⟨x.1, hl x.1 x.2⟩ : Set.Iio c)).map Subtype.val = l := by
          rw [List.map_map]
          exact List.attach_map_subtype_val l
        have h3 := hd _ ⟨l.attach.map fun x => (⟨x.1, hl x.1 x.2⟩ : Set.Iio c), rfl⟩
        simp only [h2] at h3
        exact h3.trans ((le_max_right _ _).trans_lt hd')
      choose u hu hu' using h1
      let c : ℕ → W1 := fun n => Nat.rec a (fun _ x => u x) n
      have hc : StrictMono c := strictMono_nat_of_lt_succ fun n => hu (c n)
      obtain ⟨d, hd⟩ := exists_lub (Set.countable_range c)
      refine ⟨d, fun l hl => ?_, hd.1 ⟨0, rfl⟩⟩
      have h2 : ∃ n, ∀ y ∈ l, y < c n := by
        induction l with
        | nil => exact ⟨0, by simp⟩
        | cons b l ih =>
          obtain ⟨n, hn⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
          have h3 : ∃ m, b < c m := by
            by_contra hcon
            push Not at hcon
            have h5 : b ∈ upperBounds (Set.range c) := by
              rintro _ ⟨m, rfl⟩
              exact hcon m
            exact absurd (hd.2 h5) (not_le.2 (hl b List.mem_cons_self))
          obtain ⟨m, hm⟩ := h3
          refine ⟨max m n, fun y hy => ?_⟩
          rcases List.mem_cons.1 hy with h4 | h4
          · exact h4 ▸ hm.trans_le (hc.monotone (le_max_left _ _))
          · exact (hn y h4).trans_le (hc.monotone (le_max_right _ _))
      obtain ⟨n, hn⟩ := h2
      exact (hu' (c n) l hn).trans_le (hd.1 ⟨n + 1, rfl⟩)
  obtain ⟨d, hdT, hdK⟩ := hT hK
  -- enumerate the points below d
  have hne : Nonempty (Set.Iio d) := ⟨⟨ht (G []), hdK [] (by simp)⟩⟩
  haveI := (countable_Iio d).to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio d)
  let L : ℕ → List W1 := fun n => Nat.rec [] (fun k l => (e k).1 :: l) n
  have hL : ∀ n, L (n + 1) = (e n).1 :: L n := fun n => rfl
  have hL1 : ∀ n, (L n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hL, List.length_cons, ih]
  have hL2 : ∀ n, ∀ x ∈ L n, x < d := by
    intro n
    induction n with
    | zero =>
      intro x hx
      exact absurd hx List.not_mem_nil
    | succ n ih =>
      intro x hx
      rw [hL] at hx
      rcases List.mem_cons.1 hx with h | h
      · exact h ▸ (e n).2
      · exact ih x h
  let p : ℕ → ∀ i, ClubShooting (S i) := fun n => G (L n)
  have hp : ∀ n, p (n + 1) = E n (p n) (e n).1 := by
    intro n
    change G (L (n + 1)) = _
    rw [hL, hG, hL1]
  have hanti : Antitone p := antitone_nat_of_succ_le fun n => by
    rw [hp]
    exact hE1 _ _ _
  have hlt : ∀ n i, ∀ x ∈ (p n i).carrier, x < d := fun n i x hx =>
    (hht _ i x hx).trans (hdK (L n) (hL2 n))
  have hcof : ∀ y < d, ∃ n, ∀ i, ∃ x ∈ (p n i).carrier, y < x := by
    intro y hy
    obtain ⟨n, hn⟩ := he ⟨y, hy⟩
    refine ⟨n + 1, fun i => ?_⟩
    obtain ⟨x, hx, hx'⟩ := hE3 n (p n) (e n).1 i
    rw [hn] at hx'
    exact ⟨x, by rw [hp]; exact hx, hx'⟩
  let q : ∀ i, ClubShooting (S i) := fun i =>
    { carrier := insert d (⋃ n, (p n i).carrier)
      sub := Set.insert_subset (hTS i hdT) (Set.iUnion_subset fun n => (p n i).sub)
      countable := (Set.countable_iUnion fun n => (p n i).countable).insert d
      closed := by
        intro t ht' hne' x hx
        have hle : x ≤ d := hx.2 fun y hy => by
          rcases ht' hy with h | h
          · exact h.le
          · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
            exact (hlt n i y hn).le
        rcases hle.eq_or_lt with h1 | h1
        · exact Or.inl h1
        · obtain ⟨n, hn⟩ := hcof x h1
          obtain ⟨z, hz, hxz⟩ := hn i
          refine Or.inr (Set.mem_iUnion.2 ⟨n, (p n i).closed t (fun y hy => ?_) hne' x hx⟩)
          have hyx : y ≤ x := hx.1 hy
          rcases ht' hy with h | h
          · exact absurd (h ▸ hyx) (not_le.2 h1)
          · obtain ⟨m, hm⟩ := Set.mem_iUnion.1 h
            have h2 := (hanti (le_max_left m n) i).1 hm
            exact (hanti (le_max_right m n) i).2 y h2 z hz (hyx.trans hxz.le) }
  have hq : ∀ n, q ≤ p n := by
    intro n i
    refine ⟨fun x hx => Or.inr (Set.mem_iUnion.2 ⟨n, hx⟩), fun x hx y hy hxy => ?_⟩
    rcases hx with h | h
    · exact absurd (h ▸ hxy) (not_le.2 (hlt n i y hy))
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.1 h
      have h2 := (hanti (le_max_left m n) i).1 hm
      exact (hanti (le_max_right m n) i).2 x h2 y hy hxy
  have hbit : ∀ n, ∃ b, p (n + 1) ∈ τ.A n b := fun n => by
    rw [hp]
    exact hE2 _ _ _
  choose x hx using hbit
  exact ⟨q, hq 0, x, fun n => lower_forces τ (τ.lower n _ (hq (n + 1)) (hx n))⟩

/-! ### Countably closed forcings -/

lemma closed_no_reals {P : Type*} [Preorder P] (hP : CountablyClosed P) : AddsNoReals P := by
  intro τ p₀
  choose E hE1 hE2 using τ.dense
  let p : ℕ → P := fun n => Nat.rec p₀ (fun k q => E k q) n
  have hp : ∀ n, p (n + 1) = E n (p n) := fun n => rfl
  obtain ⟨q, hq⟩ := hP p (antitone_nat_of_succ_le fun n => hE1 _ _)
  choose x hx using fun n => hE2 n (p n)
  exact ⟨q, hq 0, x, fun n => lower_forces τ (τ.lower n _ (hq (n + 1)) (hx n))⟩

lemma pi_closed {Q : ℕ → Type} [∀ i, Preorder (Q i)] (hQ : ∀ i, CountablyClosed (Q i)) :
    CountablyClosed (∀ i, Q i) := by
  intro s hs
  choose q hq using fun i => hQ i (fun n => s n i) fun m n hmn => hs hmn i
  exact ⟨q, fun n i => hq i n⟩

/-! ### The full product -/

section full

variable (S : ℕ → Set W1) (w : W1)

/-- `p` decides the `k`-th point of the generic sequence to be `x`: the sequence starts at `w`, and the
next point is the least point above the last one in the club with the number `(unpair k).1`. -/
def Dec (p : ∀ i, ClubShooting (S i)) : ℕ → W1 → Prop
  | 0, x => x = w
  | k + 1, x => ∃ y, Dec p k y ∧ x ∈ (p k.unpair.1).carrier ∧ y < x ∧
      ∀ z ∈ (p k.unpair.1).carrier, y < z → x ≤ z

variable {S w}

lemma Dec.unique {p : ∀ i, ClubShooting (S i)} : ∀ {k : ℕ} {x x' : W1}, Dec S w p k x →
    Dec S w p k x' → x = x'
  | 0, _, _, h, h' => h.trans h'.symm
  | _ + 1, _, _, ⟨_, h1, h2, h3, h4⟩, ⟨_, h1', h2', h3', h4'⟩ => by
    obtain rfl := Dec.unique h1 h1'
    exact le_antisymm (h4 _ h2' h3') (h4' _ h2 h3)

lemma Dec.mono {p q : ∀ i, ClubShooting (S i)} (hq : q ≤ p) : ∀ {k : ℕ} {x : W1}, Dec S w p k x →
    Dec S w q k x
  | 0, _, h => h
  | k + 1, x, ⟨y, h1, h2, h3, h4⟩ => by
    refine ⟨y, Dec.mono hq h1, (hq _).1 h2, h3, fun z hz hyz => ?_⟩
    by_contra h5
    exact h5 (h4 z ((hq _).2 z hz x h2 (not_le.1 h5).le) hyz)

/-- Strengthen one coordinate. -/
lemma update_le (p : ∀ i, ClubShooting (S i)) (i : ℕ) (c : ClubShooting (S i)) (hc : c ≤ p i) :
    Function.update p i c ≤ p := by
  intro j
  by_cases h : j = i
  · subst h
    rw [Function.update_self]
    exact hc
  · rw [Function.update_of_ne h]

lemma least {c : Set W1} {y : W1} (h : ∃ z ∈ c, y < z) :
    ∃ x ∈ c, y < x ∧ ∀ z ∈ c, y < z → x ≤ z := by
  obtain ⟨z, hz, hyz⟩ := h
  obtain ⟨m, hm, hm'⟩ := WellFounded.has_min (wellFounded_lt (α := W1)) {z | z ∈ c ∧ y < z}
    ⟨z, hz, hyz⟩
  exact ⟨m, hm.1, hm.2, fun z hz hyz => not_lt.1 (hm' z ⟨hz, hyz⟩)⟩

lemma above (hS : ∀ i, ∀ a, ∃ x ∈ S i, a < x) (i : ℕ) (c : ClubShooting (S i)) (y : W1) :
    ∃ x ∈ S i, y < x ∧ ∀ z ∈ c.carrier, z < x := by
  obtain ⟨b, hb⟩ := bdd c.countable
  obtain ⟨x, hx, hx'⟩ := hS i (max y b)
  exact ⟨x, hx, (le_max_left _ _).trans_lt hx', fun z hz =>
    (hb z hz).trans ((le_max_right _ _).trans_lt hx')⟩

lemma Dec.dense (hS : ∀ i, ∀ a, ∃ x ∈ S i, a < x) (p : ∀ i, ClubShooting (S i)) :
    ∀ k, ∃ q ≤ p, ∃ x, Dec S w q k x
  | 0 => ⟨p, le_rfl, w, rfl⟩
  | k + 1 => by
    obtain ⟨q, hq, y, hy⟩ := Dec.dense hS p k
    obtain ⟨x, hx, hyx, hx'⟩ := above hS k.unpair.1 (q k.unpair.1) y
    let q' := Function.update q k.unpair.1 (ext _ x hx hx')
    have hq' : q' ≤ q := update_le _ _ _ (ext_le _ _ _ _)
    have h1 : x ∈ (q' k.unpair.1).carrier := by
      simp only [q', Function.update_self]
      exact Set.mem_insert _ _
    obtain ⟨z, h2, h3, h4⟩ := least ⟨x, h1, hyx⟩
    exact ⟨q', hq'.trans hq, z, y, Dec.mono hq' hy, h2, h3, h4⟩

/-- A condition that decides the point `k` but not the point `k + 1` has, for all large `x` in the set,
an extension that decides the point `k + 1` to be `x`. -/
lemma Dec.free {p : ∀ i, ClubShooting (S i)} {k : ℕ} {y : W1} (hy : Dec S w p k y)
    (hno : ¬ ∃ x, Dec S w p (k + 1) x) {x : W1} (hx : x ∈ S k.unpair.1) (hyx : y < x)
    (hx' : ∀ z ∈ (p k.unpair.1).carrier, z < x) : ∃ q ≤ p, Dec S w q (k + 1) x := by
  let q := Function.update p k.unpair.1 (ext _ x hx hx')
  have hq : q ≤ p := update_le _ _ _ (ext_le _ _ _ _)
  have h1 : (q k.unpair.1).carrier = insert x (p k.unpair.1).carrier := by
    simp only [q, Function.update_self]
    rfl
  refine ⟨q, hq, y, Dec.mono hq hy, ?_, hyx, fun z hz hyz => ?_⟩
  · rw [h1]
    exact Set.mem_insert _ _
  · rw [h1] at hz
    rcases hz with h2 | h2
    · exact h2.ge
    · obtain ⟨m, h3, h4, h5⟩ := least ⟨z, h2, hyz⟩
      exact absurd ⟨m, y, hy, h3, h4, h5⟩ hno

lemma exists_code : ∃ R : W1 → ℕ → Bool, Function.Injective R := by
  have h : #W1 ≤ #(ℕ → Bool) := by
    rw [mk_ord_toType]
    simpa using aleph_one_le_continuum
  obtain ⟨f⟩ := h
  exact ⟨f, f.injective⟩

lemma full_adds (hS : ∀ i, ∀ a, ∃ x ∈ S i, a < x) (hempty : ∀ x, ∃ i, x ∉ S i) :
    AddsReal (∀ i, ClubShooting (S i)) := by
  obtain ⟨R, hR⟩ := exists_code
  obtain ⟨w, -, -⟩ := hS 0 (Classical.choice (by
    haveI : Nonempty W1 := by
      rw [← mk_ne_zero_iff, mk_ord_toType]
      exact (aleph_pos 1).ne'
    infer_instance))
  let τ : RealName (∀ i, ClubShooting (S i)) :=
    { A := fun n b => {p | ∃ x, Dec S w p n.unpair.1 x ∧ R x n.unpair.2 = b}
      lower := by
        rintro n b p q hq ⟨x, h1, h2⟩
        exact ⟨x, Dec.mono hq h1, h2⟩
      disjoint := by
        rintro n p ⟨x, h1, h2⟩ ⟨x', h1', h2'⟩
        rw [Dec.unique h1 h1', h2'] at h2
        exact Bool.false_ne_true h2
      dense := by
        intro n p
        obtain ⟨q, hq, x, hx⟩ := Dec.dense hS p n.unpair.1
        exact ⟨q, hq, _, x, hx, rfl⟩ }
  refine ⟨τ, fun p x hp => ?_⟩
  -- an extension that decides a point is coded by x
  have hcode : ∀ k y, ∀ q ≤ p, Dec S w q k y → ∀ m, R y m = x (Nat.pair k m) := by
    intro k y q hq hy m
    obtain ⟨r, hr, z, hz, hz'⟩ := hp (Nat.pair k m) q hq
    rw [Nat.unpair_pair] at hz hz'
    rw [Dec.unique (Dec.mono hr hy) hz]
    exact hz'
  -- so p decides all points
  have hdec : ∀ k, ∃ y, Dec S w p k y := by
    intro k
    induction k with
    | zero => exact ⟨w, rfl⟩
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih
      by_contra hno
      obtain ⟨x1, h1, h2, h3⟩ := above hS k.unpair.1 (p k.unpair.1) y
      obtain ⟨x2, h1', h2', -⟩ := above hS k.unpair.1 (p k.unpair.1) x1
      obtain ⟨q1, hq1, hd1⟩ := Dec.free hy hno h1 h2 h3
      obtain ⟨q2, hq2, hd2⟩ := Dec.free hy hno h1' (h2.trans h2') fun z hz => (h3 z hz).trans h2'
      have h4 : x1 = x2 := hR (funext fun m => by
        rw [hcode _ _ q1 hq1 hd1, hcode _ _ q2 hq2 hd2])
      exact absurd h4 h2'.ne
  choose a ha using hdec
  have hstep : ∀ k, a (k + 1) ∈ (p k.unpair.1).carrier ∧ a k < a (k + 1) := by
    intro k
    obtain ⟨y, h1, h2, h3, _⟩ := ha (k + 1)
    rw [Dec.unique h1 (ha k)] at h3
    exact ⟨h2, h3⟩
  have hmono : StrictMono a := strictMono_nat_of_lt_succ fun k => (hstep k).2
  obtain ⟨d, hd⟩ := exists_lub (Set.countable_range a)
  obtain ⟨i, hi⟩ := hempty d
  refine hi ((p i).sub ((p i).closed {y | ∃ m, y = a (Nat.pair i m + 1)} ?_ ⟨_, 0, rfl⟩ d ⟨?_, ?_⟩))
  · rintro _ ⟨m, rfl⟩
    have h1 := (hstep (Nat.pair i m)).1
    rwa [Nat.unpair_pair] at h1
  · rintro _ ⟨m, rfl⟩
    exact hd.1 ⟨_, rfl⟩
  · intro b hb
    refine hd.2 ?_
    rintro _ ⟨m, rfl⟩
    refine (hmono.monotone ?_).trans (hb ⟨m, rfl⟩)
    exact (Nat.right_le_pair i m).trans (Nat.le_succ _)

end full

end OMA.S_mo_486380

open OMA.S_mo_486380

theorem OMA.solution : type_of% @OMA.S_mo_486380.main := by
  refine ⟨?_, fun Q _ hQ => closed_no_reals (pi_closed hQ)⟩
  obtain ⟨A, hA, hA'⟩ := ulam
  let S : ℕ → Set W1 := fun n => {x | ∃ m, n ≤ m ∧ x ∈ A m}
  have h1 : ∀ m n, m ≤ n → S n ⊆ S m := fun m n hmn x ⟨j, hj, hx⟩ => ⟨j, hmn.trans hj, hx⟩
  have h2 : ∀ n, IsStationary (S n) := fun n => (hA n).mono fun x hx => ⟨n, le_rfl, hx⟩
  refine ⟨S, fun n => h1 _ _ n.le_succ, h2, fun n => (hA n).mono fun x hx => ⟨⟨n, le_rfl, hx⟩, ?_⟩,
    fun n => product_no_reals (fun i : Fin n => S i) (h2 n) fun i => h1 _ _ i.2.le,
    full_adds (fun i a => stationary_unb (h2 i) a) fun x => ?_⟩
  · rintro ⟨m, hm, hx'⟩
    have := hA' _ _ _ hx hx'
    omega
  · by_cases h : ∃ m, x ∈ A m
    · obtain ⟨m, hm⟩ := h
      refine ⟨m + 1, ?_⟩
      rintro ⟨j, hj, hx'⟩
      have := hA' _ _ _ hm hx'
      omega
    · exact ⟨0, fun ⟨m, _, hm⟩ => h ⟨m, hm⟩⟩
