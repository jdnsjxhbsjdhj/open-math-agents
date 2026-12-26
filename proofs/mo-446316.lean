import OMAStatements.S_mo_446316
import Mathlib

namespace OMA_Helpers
open Ordinal Cardinal OMA.S_mo_446316

theorem exists_rec {C : Type*} (T : (a : Ordinal.{0}) → (Set.Iio a → C) → C) :
    ∃ c : Ordinal.{0} → C, ∀ a, c a = T a (seg c a) := by
  let c : Ordinal.{0} → C := (wellFounded_lt (α := Ordinal.{0})).fix
    (fun a ih => T a (fun b => ih b.1 b.2))
  exact ⟨c, fun a => WellFounded.fix_eq _ _ a⟩

theorem seg_eq {C : Type*} {r r' : Ordinal.{0} → C} {a : Ordinal.{0}} :
    seg r a = seg r' a ↔ ∀ b < a, r b = r' b :=
  ⟨fun h b hb => congrFun h ⟨b, hb⟩, fun h => funext fun b => h b.1 b.2⟩

theorem local_pos {K : Type} (P : Ordinal.{0} → (Ordinal.{0} → K) → Prop)
    (hP : ∀ a r r', seg r a = seg r' a → P a r → P a r') :
    ∃ X : Pos K, ∀ a r, X a (seg r a) ↔ P a r :=
  ⟨fun a u => ∀ r, seg r a = u → P a r, fun a r =>
    ⟨fun h => h r rfl, fun h r' hr' => hP a r r' hr'.symm h⟩⟩

theorem succ_lt {a : Ordinal.{0}} (h : a < ω_ 1) : a + 1 < ω_ 1 :=
  (isSuccLimit_omega 1).succ_lt h

theorem least {K : Type} {X : Pos K} {r : Ordinal.{0} → K} (h : Out X r) :
    ∃ a < ω_ 1, ¬ X a (seg r a) ∧ ∀ b < a, X b (seg r b) := by
  obtain ⟨a, ⟨ha, hX⟩, hmin⟩ := (wellFounded_lt (α := Ordinal.{0})).has_min
    {a | a < ω_ 1 ∧ ¬ X a (seg r a)} h
  refine ⟨a, ha, hX, fun b hb => ?_⟩
  by_contra hc
  exact hmin b ⟨hb.trans ha, hc⟩ hb

theorem part1a {K : Type} [Nonempty K] (X : Pos K) (h : Win1 X) :
    ∃ (C : Type 1) (lt : C → C → Prop), Clock C lt ∧ ClockWin X C lt := by
  classical
  obtain ⟨s, hs⟩ := h
  let lt : (Ordinal.{0} × (Ordinal.{0} → K)) → (Ordinal.{0} × (Ordinal.{0} → K)) → Prop :=
    fun p q => p.1 < q.1 ∧ (∀ b < p.1, p.2 b = q.2 b) ∧ (∀ b ≤ q.1, X b (seg q.2 b)) ∧
      (∀ b < q.1, Turn1 b → q.2 b = s b (seg q.2 b))
  refine ⟨_, lt, ⟨?_, ?_⟩, ?_⟩
  · rintro x y z ⟨h1, h2, -, -⟩ ⟨h3, h4, h5, h6⟩
    exact ⟨h1.trans h3, fun b hb => (h2 b hb).trans (h4 b (hb.trans h1)), h5, h6⟩
  · rintro ⟨g, hg⟩
    have hge : ∀ a < ω_ 1, a ≤ (g a).1 := by
      intro a
      induction a using WellFoundedLT.induction with
      | ind a ih =>
        intro ha
        by_contra hc
        push Not at hc
        have h1 := ih _ hc (hc.trans ha)
        exact absurd (hg _ _ hc ha).1 (not_lt.2 h1)
    let r : Ordinal.{0} → K := fun b => (g (b + 1)).2 b
    have hr : ∀ a < ω_ 1, ∀ b < a, r b = (g a).2 b := by
      intro a ha b hb
      have hb1 : b + 1 ≤ a := Order.add_one_le_of_lt hb
      rcases hb1.eq_or_lt with h | h
      · simp only [r, h]
      · exact (hg _ _ h ha).2.1 b (lt_of_lt_of_le (Order.lt_add_one_iff.2 le_rfl) (hge _ (h.trans ha)))
    have key : ∀ a < ω_ 1, X a (seg r a) ∧ (Turn1 a → r a = s a (seg r a)) := by
      intro a ha
      have ha1 := succ_lt ha
      have hlt : a < a + 1 := Order.lt_add_one_iff.2 le_rfl
      have hG := hg a (a + 1) hlt ha1
      have hle := hge _ ha1
      have e : seg r a = seg (g (a+1)).2 a :=
        seg_eq.2 fun b hb => hr _ ha1 b (hb.trans hlt)
      rw [e]
      exact ⟨hG.2.2.1 a (hlt.le.trans hle), hG.2.2.2 a (hlt.trans_le hle)⟩
    obtain ⟨a, ha, hX⟩ := hs r (fun a ha => (key a ha).2)
    exact hX (key a ha).1
  · let e : (a : Ordinal.{0}) → (Set.Iio a → K) → Ordinal.{0} → K := fun a u b =>
      if h : b < a then u ⟨b, h⟩ else Classical.arbitrary K
    have he : ∀ (r : Ordinal.{0} → K) a, ∀ b < a, e a (seg r a) b = r b := by
      intro r a b hb
      simp [e, hb, seg]
    refine ⟨fun a u _ => s a u, fun a u _ => (a, e a u), fun r c hc hr => ?_⟩
    obtain ⟨a, ha, hX, hm⟩ := least (hs r hr)
    refine ⟨a, ha, hX, fun b b' hb hb' => ?_⟩
    rw [hc b ((hb.trans hb').trans ha), hc b' (hb'.trans ha)]
    have hs' : ∀ d ≤ b', seg (e b' (seg r b')) d = seg r d := fun d hd =>
      seg_eq.2 fun x hx => he r b' x (hx.trans_le hd)
    refine ⟨hb, fun d hd => ?_, fun d hd => ?_, fun d hd ht => ?_⟩
    · exact (he r b d hd).trans (he r b' d (hd.trans hb)).symm
    · change X d (seg (e b' (seg r b')) d)
      rw [hs' d hd]; exact hm d (lt_of_le_of_lt hd hb')
    · change e b' (seg r b') d = s d (seg (e b' (seg r b')) d)
      rw [hs' d hd.le, he r b' d hd]
      exact hr d ((hd.trans hb').trans ha) ht

theorem part1b {K : Type} [Nonempty K] (X : Pos K) (C : Type 1) (lt : C → C → Prop)
    (h : ClockWin X C lt) : Win1 X := by
  classical
  obtain ⟨s, t, h⟩ := h
  choose cc hcc using fun r : Ordinal.{0} → K =>
    exists_rec (fun a v => t a (seg r a) v)
  have hloc : ∀ r r' a, seg r a = seg r' a → ∀ b < a, cc r b = cc r' b := by
    intro r r' a hrr b
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      intro hb
      rw [hcc r b, hcc r' b]
      have e1 : seg r b = seg r' b := seg_eq.2 fun x hx => seg_eq.1 hrr x (hx.trans hb)
      have e2 : seg (cc r) b = seg (cc r') b := seg_eq.2 fun x hx => ih x hx (hx.trans hb)
      rw [e1, e2]
  let e : (a : Ordinal.{0}) → (Set.Iio a → K) → Ordinal.{0} → K := fun a u b =>
    if h : b < a then u ⟨b, h⟩ else Classical.arbitrary K
  have he : ∀ (r : Ordinal.{0} → K) a, seg (e a (seg r a)) a = seg r a := by
    intro r a
    refine seg_eq.2 fun b hb => ?_
    simp [e, hb, seg]
  refine ⟨fun a u => s a u (seg (cc (e a u)) a), fun r hr => ?_⟩
  obtain ⟨a, ha, hX, -⟩ := h r (cc r) (fun a _ => hcc r a) (fun a ha ht => by
    rw [hr a ha ht]
    have : seg (cc (e a (seg r a))) a = seg (cc r) a :=
      seg_eq.2 (hloc _ _ a (he r a))
    simp only [this])
  exact ⟨a, ha, hX⟩

theorem part1c {K : Type} (X : Pos K) (C : Type 1) (lt : C → C → Prop) (h : Clock C lt)
    (r : Ordinal.{0} → K) (c : Ordinal.{0} → C) :
    ∃ a < ω_ 1, (¬ X a (seg r a) ∧ Inc lt c a) ∨ ¬ Inc lt c a := by
  by_contra hc
  push Not at hc
  refine h.2 ⟨c, fun a b hab hb => ?_⟩
  exact (hc (b+1) (succ_lt hb)).2 a b hab (Order.lt_add_one_iff.2 le_rfl)

theorem turn_nat (n : ℕ) : Turn1 (n : Ordinal.{0}) ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨β, m, h⟩
    rcases eq_or_ne β 0 with rfl | hβ
    · rw [mul_zero, zero_add] at h
      have : n = 2 * m := by exact_mod_cast h
      omega
    · exfalso
      have h1 : ω ≤ ω * β := Ordinal.le_mul_left _ (_root_.pos_iff_ne_zero.2 hβ)
      have h2 : ω * β ≤ (n : Ordinal.{0}) := by rw [h]; exact le_self_add
      exact absurd (natCast_lt_omega0 n) (not_lt.2 (h1.trans h2))
  · intro h
    refine ⟨0, n / 2, ?_⟩
    rw [mul_zero, zero_add]
    congr 1
    omega

theorem exists_F : ∃ F : (ℕ → ℕ) → Ordinal.{0}, (∀ x, F x < ω_ 1) ∧ ∀ α < ω_ 1, ∃ x, F x = α := by
  have h : #(ω_ 1 : Ordinal.{0}).ToType ≤ #(ℕ → ℕ) := by
    rw [mk_toType, card_omega]
    simpa using aleph_one_le_continuum
  obtain ⟨f⟩ := h
  haveI : Nonempty (ω_ 1 : Ordinal.{0}).ToType :=
    ⟨ToType.mk ⟨0, (isSuccLimit_omega 1).bot_lt⟩⟩
  refine ⟨fun x => (ToType.mk.symm (Function.invFun f x)).1, fun x => (ToType.mk.symm _).2,
    fun α hα => ⟨f (ToType.mk ⟨α, hα⟩), ?_⟩⟩
  simp [Function.leftInverse_invFun f.injective _]

theorem part2 : ∃ X : Pos ℕ, (∀ r, Out X r) ∧ ∀ α < ω_ 1, ∀ s : Strategy ℕ,
    ∃ r : Ordinal.{0} → ℕ,
      (∀ a, Turn1 a → r a = s a (seg r a)) ∧ ∀ a ≤ α, X a (seg r a) := by
  classical
  obtain ⟨F, hF, hs⟩ := exists_F
  obtain ⟨X, hX⟩ := local_pos (K := ℕ)
    (fun a r => ω ≤ a → a ≤ F (fun n => r ((2 * n + 1 : ℕ) : Ordinal.{0}))) (by
      intro a r r' h hP ha
      have : (fun n : ℕ => r' ((2 * n + 1 : ℕ) : Ordinal.{0})) =
          (fun n : ℕ => r ((2 * n + 1 : ℕ) : Ordinal.{0})) :=
        funext fun n => (seg_eq.1 h _ ((natCast_lt_omega0 _).trans_le ha)).symm
      rw [this]; exact hP ha)
  refine ⟨X, fun r => ?_, fun α hα s => ?_⟩
  · refine ⟨max ω (F (fun n => r ((2 * n + 1 : ℕ) : Ordinal.{0}))) + 1,
      succ_lt (max_lt omega0_lt_omega_one (hF _)), ?_⟩
    rw [hX]
    intro h
    have := h ((le_max_left _ _).trans le_self_add)
    exact absurd (Order.lt_add_one_iff.2 (le_max_right ω _)) (not_lt.2 this)
  · obtain ⟨x, hx⟩ := hs α hα
    obtain ⟨r, hr⟩ := exists_rec (fun a u => if Turn1 a then s a u else
      x ((Cardinal.toNat a.card - 1) / 2))
    refine ⟨r, fun a ha => by rw [hr a, if_pos ha], fun a ha => ?_⟩
    rw [hX]
    intro _
    have : (fun n : ℕ => r ((2 * n + 1 : ℕ) : Ordinal.{0})) = x := by
      funext n
      rw [hr, if_neg (by rw [turn_nat]; omega), card_nat, Cardinal.toNat_natCast]
      congr 1; omega
    rw [this, hx]; exact ha

theorem choice {I α : Type} (hI : #I = 𝔠) (S : I → Set α) (hS : ∀ i, 𝔠 ≤ #(S i)) :
    ∃ f : I → α, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  obtain ⟨r, wo, hr⟩ := exists_ord_eq I
  have ex : ∀ (i : I) (g : {j // r j i} → α), ∃ x ∈ S i, x ∉ Set.range g := by
    intro i g
    by_contra hc
    push Not at hc
    have h1 : #(S i) ≤ #(Set.range g) := mk_le_mk_of_subset hc
    have h2 : #{j // r j i} < #I := card_typein_lt i hr
    exact absurd ((hS i).trans (h1.trans mk_range_le)) (not_le.2 (hI ▸ h2))
  choose G hG hG' using ex
  let f : I → α := wo.wf.fix (fun i ih => G i (fun j => ih j.1 j.2))
  have hf : ∀ i, f i = G i (fun j => f j.1) := fun i => WellFounded.fix_eq _ _ i
  have hne : ∀ i j, r j i → f j ≠ f i := by
    intro i j hj h
    refine hG' i (fun j => f j.1) ?_
    rw [← hf, ← h]
    exact ⟨⟨j, hj⟩, rfl⟩
  refine ⟨f, fun i j h => ?_, fun i => by rw [hf]; exact hG _ _⟩
  by_contra hij
  rcases trichotomous_of r i j with h' | h' | h'
  · exact hne _ _ h' h
  · exact hij h'
  · exact hne _ _ h' h.symm

/-- plays of length omega in which the player with parity p follows tau -/
def Plays (τ : List Bool → Bool) (p : Bool) : Set (ℕ → Bool) :=
  {x | ∀ n, n % 2 = p.toNat → x n = τ ((List.range n).map x)}

theorem plays_card (τ : List Bool → Bool) (p : Bool) : 𝔠 ≤ #(Plays τ p) := by
  have ex : ∀ y : ℕ → Bool, ∃ x : ℕ → Bool, ∀ n, x n =
      if n % 2 = p.toNat then τ ((List.range n).map x) else y (n / 2) := by
    intro y
    let L : ℕ → List Bool := fun n => Nat.rec [] (fun n l => l ++
      [if n % 2 = p.toNat then τ l else y (n / 2)]) n
    let x : ℕ → Bool := fun n => if n % 2 = p.toNat then τ (L n) else y (n / 2)
    have hL : ∀ n, L n = (List.range n).map x := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.map_append, ← ih]
        rfl
    exact ⟨x, fun n => by rw [← hL]⟩
  choose f hf using ex
  have h : #(ℕ → Bool) ≤ #(Plays τ p) := by
    refine Cardinal.mk_le_of_injective
      (f := fun y => ⟨f y, fun n hn => by rw [hf y n, if_pos hn]⟩) ?_
    intro y y' h
    have h' : f y = f y' := congrArg Subtype.val h
    funext k
    have h1 := hf y (2 * k + (1 - p.toNat))
    have h2 := hf y' (2 * k + (1 - p.toNat))
    have hp : p.toNat ≤ 1 := Bool.toNat_le p
    rw [if_neg (by omega), show (2 * k + (1 - p.toNat)) / 2 = k by omega] at h1 h2
    rw [← h1, ← h2, h']
  simpa using h

theorem exists_A : ∃ A : Set (ℕ → Bool), ∀ τ p, (∃ x ∈ Plays τ p, x ∈ A) ∧
    ∃ x ∈ Plays τ p, x ∉ A := by
  obtain ⟨f, hf, hS⟩ := choice (I := (List Bool → Bool) × Bool × Bool) (by simp)
    (fun i => Plays i.1 i.2.1) (fun i => plays_card _ _)
  refine ⟨{x | ∃ τ p, x = f (τ, p, true)}, fun τ p => ⟨⟨_, hS (τ, p, true), τ, p, rfl⟩,
    ⟨_, hS (τ, p, false), ?_⟩⟩⟩
  rintro ⟨τ', p', h⟩
  have := hf h
  simp at this

/-- realize a play against a strategy -/
theorem realize (s : Strategy Bool) (p : Bool) : ∃ τ, ∀ x ∈ Plays τ p,
    ∃ r : Ordinal.{0} → Bool, (∀ n : ℕ, r n = x n) ∧
      (∀ n : ℕ, n % 2 = p.toNat → r n = s n (seg r n)) ∧ ∀ a, ω ≤ a → r a = s a (seg r a) := by
  classical
  let T : ℕ → (ℕ → Bool) → Bool := fun m x => s m (fun b => x (Cardinal.toNat b.1.card))
  refine ⟨fun l => T l.length (fun k => l.getD k false), fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := exists_rec (fun a u => if a < ω then x (Cardinal.toNat a.card) else s a u)
  have hn : ∀ n : ℕ, r n = x n := fun n => by
    rw [hr, if_pos (natCast_lt_omega0 n), card_nat, Cardinal.toNat_natCast]
  refine ⟨r, hn, fun n h => ?_, fun a ha => by rw [hr a, if_neg (not_lt.2 ha)]⟩
  rw [hn, hx n h]
  simp only [List.length_map, List.length_range, T]
  congr 1
  funext ⟨b, hb⟩
  obtain ⟨m, rfl⟩ := lt_omega0.1 (lt_trans hb (natCast_lt_omega0 n))
  have hm : m < n := Nat.cast_lt.1 (show (m : Ordinal.{0}) < n from hb)
  simp [seg, hn, hm]

theorem part3 : ∃ X : Pos Bool,
    (∀ a, Order.IsSuccLimit a → ∀ r, (∀ b < a, X b (seg r b)) → X a (seg r a)) ∧
      (∀ r, Out X r ↔ ¬ X (ω + 1) (seg r (ω + 1))) ∧ ¬ Win1 X ∧ ¬ Win2 X := by
  obtain ⟨A, hA⟩ := exists_A
  have hw : ω < ω + 1 := Order.lt_add_one_iff.2 le_rfl
  obtain ⟨X, hX⟩ := local_pos (K := Bool)
    (fun a r => ω + 1 ≤ a → (fun n : ℕ => r (n : Ordinal.{0})) ∈ A) (by
      intro a r r' h hP ha
      have : (fun n : ℕ => r' (n : Ordinal.{0})) = (fun n : ℕ => r (n : Ordinal.{0})) :=
        funext fun n => (seg_eq.1 h _ (((natCast_lt_omega0 _).trans hw).trans_le ha)).symm
      rw [this]; exact hP ha)
  have hout : ∀ r, Out X r ↔ (fun n : ℕ => r (n : Ordinal.{0})) ∉ A := by
    intro r
    constructor
    · rintro ⟨a, -, h⟩ hc
      exact h ((hX a r).2 fun _ => hc)
    · exact fun h => ⟨ω + 1, succ_lt omega0_lt_omega_one, fun hc => h ((hX _ r).1 hc le_rfl)⟩
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro a ha r h
    rw [hX]
    intro hle
    have hlt : ω + 1 < a := ha.succ_lt (hw.trans_le hle)
    exact (hX _ r).1 (h _ hlt) le_rfl
  · intro r
    rw [hout, hX]
    simp
  · rintro ⟨s, hs⟩
    obtain ⟨τ, hτ⟩ := realize s false
    obtain ⟨x, hx, hxA⟩ := (hA τ false).1
    obtain ⟨r, h1, h2, h3⟩ := hτ x hx
    refine (hout r).1 (hs r fun a _ ht => ?_) (by simpa only [h1] using hxA)
    rcases lt_or_ge a ω with h | h
    · obtain ⟨n, rfl⟩ := lt_omega0.1 h
      exact h2 n ((turn_nat n).1 ht)
    · exact h3 a h
  · rintro ⟨s, hs⟩
    obtain ⟨τ, hτ⟩ := realize s true
    obtain ⟨x, hx, hxA⟩ := (hA τ true).2
    obtain ⟨r, h1, h2, h3⟩ := hτ x hx
    refine hs r (fun a _ ht => ?_) ((hout r).2 (by simpa only [h1] using hxA))
    rcases lt_or_ge a ω with h | h
    · obtain ⟨n, rfl⟩ := lt_omega0.1 h
      rw [turn_nat] at ht
      exact h2 n (by simp; omega)
    · exact h3 a h

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_446316.main := by
  refine ⟨fun K _ X => ⟨⟨OMA_Helpers.part1a X, ?_⟩, OMA_Helpers.part1c X⟩,
    OMA_Helpers.part2, OMA_Helpers.part3⟩
  rintro ⟨C, lt, -, h⟩
  exact OMA_Helpers.part1b X C lt h
