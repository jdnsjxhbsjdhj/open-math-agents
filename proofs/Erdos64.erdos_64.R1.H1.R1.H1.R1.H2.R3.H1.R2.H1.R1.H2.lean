import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1
import Mathlib


/-! Order-35 cubic incidence geometry. The problem reduction is by
@animeinc and @lozeio. The early incidence arguments adapt Sean McLellan's
smaller-order lemmas (@Oceanswave, PR 216508). This proof combines
paired-tree normalization, finite certificates, and the two-sheet cover
classification. -/
namespace Erdos64Cage35

open Finset Matrix

abbrev linked {n : ℕ} (R : Fin n → Fin n → Bool) (x y : Fin n) : Prop :=
  x ≠ y ∧ ∃ z : Fin n, R x z = true ∧ R y z = true

private abbrev exc {n : ℕ} (R : Fin n → Fin n → Bool) (x y : Fin n) : Prop :=
  x ≠ y ∧ ¬ linked R x y ∧ ∀ w : Fin n, ¬ (linked R x w ∧ linked R w y)

structure ValidInc (n : ℕ) (R : Fin n → Fin n → Bool) : Prop where
  rows : ∀ x : Fin n, (univ.filter (fun z => R x z = true)).card = 3
  cols : ∀ z : Fin n, (univ.filter (fun x => R x z = true)).card = 3
  pair : ∀ x y a b : Fin n, x ≠ y → R x a = true → R y a = true →
    R x b = true → R y b = true → a = b
  sq : ∀ x y a b : Fin n, x ≠ y → linked R x a → linked R y a →
    linked R x b → linked R y b → a = b

private lemma linked_symm {n : ℕ} {R : Fin n → Fin n → Bool} {x y : Fin n}
    (h : linked R x y) : linked R y x :=
  ⟨h.1.symm, let ⟨z, hx, hy⟩ := h.2; ⟨z, hy, hx⟩⟩

private lemma exc_symm {n : ℕ} {R : Fin n → Fin n → Bool} {x y : Fin n}
    (h : exc R x y) : exc R y x :=
  ⟨h.1.symm, fun hxy => h.2.1 (linked_symm hxy),
    fun w hw => h.2.2 w ⟨linked_symm hw.2, linked_symm hw.1⟩⟩

private lemma card_filter_perm {n : ℕ} (ρ : Equiv.Perm (Fin n)) (b : Fin n → Bool) :
    (univ.filter (fun x => b (ρ x) = true)).card =
      (univ.filter (fun x => b x = true)).card := by
  have eq : (univ.filter (fun x => b (ρ x) = true)).map ρ.toEmbedding =
      univ.filter (fun x => b x = true) := by
    ext y
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨ρ.symm y, by simpa using hy, ρ.apply_symm_apply y⟩
  simpa using congrArg Finset.card eq

lemma ValidInc.perm {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    (σ τ : Equiv.Perm (Fin n)) : ValidInc n (fun x z => R (σ x) (τ z)) where
  rows x := (card_filter_perm τ (R (σ x))).trans (h.rows (σ x))
  cols z := (card_filter_perm σ (fun v => R v (τ z))).trans (h.cols (τ z))
  pair x y a b hxy h1 h2 h3 h4 :=
    τ.injective (h.pair (σ x) (σ y) (τ a) (τ b) (fun e => hxy (σ.injective e)) h1 h2 h3 h4)
  sq x y a b hxy h1 h2 h3 h4 := by
    have lift : ∀ u v, linked (fun p q => R (σ p) (τ q)) u v → linked R (σ u) (σ v) := by
      rintro u v ⟨hne, z, hu, hv⟩
      exact ⟨fun e => hne (σ.injective e), τ z, hu, hv⟩
    exact σ.injective (h.sq (σ x) (σ y) (σ a) (σ b)
      (fun e => hxy (σ.injective e)) (lift _ _ h1) (lift _ _ h2) (lift _ _ h3) (lift _ _ h4))

lemma ValidInc.no_4cycle {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y a b : Fin n} (hxy : x ≠ y) (hab : a ≠ b)
    (hxa : R x a = true) (hya : R y a = true) (hxb : R x b = true) (hyb : R y b = true) :
    False :=
  hab (h.pair x y a b hxy hxa hya hxb hyb)

private lemma ValidInc.exists_third_point {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y a : Fin n} (hxy : x ≠ y) (hxa : R x a = true) (hya : R y a = true) :
    ∃ u : Fin n, u ≠ x ∧ u ≠ y ∧ R u a = true := by
  let s := ((univ.filter (fun p => R p a = true)).erase x).erase y
  have hx : x ∈ univ.filter (fun p => R p a = true) := mem_filter.mpr ⟨mem_univ _, hxa⟩
  have hy : y ∈ (univ.filter (fun p => R p a = true)).erase x :=
    mem_erase.mpr ⟨hxy.symm, mem_filter.mpr ⟨mem_univ _, hya⟩⟩
  have hcard : s.card = 1 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, h.cols a]
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hu1 := mem_erase.mp hu
  have hu2 := mem_erase.mp hu1.2
  exact ⟨u, hu2.1, hu1.1, (mem_filter.mp hu2.2).2⟩

lemma ValidInc.no_6cycle {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y w a b c : Fin n}
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hab : a ≠ b)
    (hxa : R x a = true) (hya : R y a = true)
    (hyb : R y b = true) (hwb : R w b = true)
    (hwc : R w c = true) (hxc : R x c = true) : False := by
  obtain ⟨u, hux, huy, hua⟩ := h.exists_third_point hxy hxa hya
  have huw : u ≠ w := by
    intro e
    subst e
    exact hab (h.pair u y a b hyw.symm hua hya hwb hyb)
  exact huw (h.sq x y u w hxy
    ⟨hux.symm, a, hxa, hua⟩ ⟨huy.symm, a, hya, hua⟩
    ⟨hxw, c, hxc, hwc⟩ ⟨hyw, b, hyb, hwb⟩)

lemma ValidInc.no_8cycle {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y u v a b c d : Fin n}
    (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u) (hxv : x ≠ v) (hyv : y ≠ v) (huv : u ≠ v)
    (hxa : R x a = true) (hua : R u a = true)
    (hub : R u b = true) (hyb : R y b = true)
    (hyc : R y c = true) (hvc : R v c = true)
    (hvd : R v d = true) (hxd : R x d = true) : False :=
  huv (h.sq x y u v hxy
    ⟨hxu, a, hxa, hua⟩ ⟨hyu, b, hyb, hub⟩
    ⟨hxv, d, hxd, hvd⟩ ⟨hyv, c, hyc, hvc⟩)

private lemma ValidInc.not_four_lines {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {p a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : R p a = true) (hb : R p b = true) (hc : R p c = true) (hd : R p d = true) :
    False := by
  let s : Finset (Fin n) := {a, b, c, d}
  have hsub : s ⊆ univ.filter (fun z => R p z = true) := by
    intro z hz
    simp only [s, mem_insert, mem_singleton] at hz
    simp only [mem_filter, mem_univ, true_and]
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard : s.card = 4 := by
    dsimp [s]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]),
      Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  rw [hcard, h.rows p] at hle
  omega

lemma ValidInc.transpose {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) :
    ValidInc n (fun z x => R x z) where
  rows := h.cols
  cols := h.rows
  pair a b x y hab h1 h2 h3 h4 := by
    by_contra hxy
    exact h.no_4cycle hxy hab h1 h3 h2 h4
  sq a b l1 l2 hab h1 h2 h3 h4 := by
    by_contra hl12
    rcases h1 with ⟨hal1, p1, hp1a, hp1l1⟩
    rcases h2 with ⟨hbl1, p2, hp2b, hp2l1⟩
    rcases h3 with ⟨hal2, p4, hp4a, hp4l2⟩
    rcases h4 with ⟨hbl2, p3, hp3b, hp3l2⟩
    have not4 : ∀ p, R p a = true → R p b = true → R p l1 = true → R p l2 = true → False :=
      fun p => h.not_four_lines hab hal1 hal2 hbl1 hbl2 hl12
    by_cases h12 : p1 = p2
    · subst h12
      by_cases h34 : p3 = p4
      · subst h34
        by_cases h13 : p1 = p3
        · subst h13
          exact not4 p1 hp1a hp2b hp1l1 hp3l2
        · exact h.no_4cycle h13 hab hp1a hp4a hp2b hp3b
      · have h13 : p1 ≠ p3 := fun e => by subst e; exact not4 p1 hp1a hp2b hp1l1 hp3l2
        have h14 : p1 ≠ p4 := fun e => by subst e; exact not4 p1 hp1a hp2b hp1l1 hp4l2
        exact h.no_6cycle h13 h14 h34 hbl2 hp2b hp3b hp3l2 hp4l2 hp4a hp1a
    · by_cases h34 : p3 = p4
      · subst h34
        have h31 : p3 ≠ p1 := fun e => by subst e; exact not4 p3 hp4a hp3b hp1l1 hp3l2
        have h32 : p3 ≠ p2 := fun e => by subst e; exact not4 p3 hp4a hp3b hp2l1 hp3l2
        exact h.no_6cycle h31 h32 h12 hal1 hp4a hp1a hp1l1 hp2l1 hp2b hp3b
      · by_cases h13 : p1 = p3
        · subst h13
          exact not4 p1 hp1a hp3b hp1l1 hp3l2
        · by_cases h24 : p2 = p4
          · subst h24
            exact not4 p2 hp4a hp2b hp2l1 hp4l2
          · by_cases h14 : p1 = p4
            · subst h14
              have h23 : p2 ≠ p3 := fun e => by
                subst e; exact h.no_4cycle h12 hl12 hp1l1 hp2l1 hp4l2 hp3l2
              exact h.no_6cycle h12 h13 h23 hbl1.symm hp1l1 hp2l1 hp2b hp3b hp3l2 hp4l2
            · by_cases h23 : p2 = p3
              · subst h23
                exact h.no_6cycle (Ne.symm h12) h24 h14 hal1.symm
                  hp2l1 hp1l1 hp1a hp4a hp4l2 hp3l2
              · exact h.no_8cycle h13 h12 (Ne.symm h23) h14 h34 h24
                  hp1l1 hp2l1 hp2b hp3b hp3l2 hp4l2 hp4a hp1a

def Supports (b c : Fin 3 → Vector (Fin 35) 35) (R : Fin 35 → Fin 35 → Bool) : Prop :=
  ∃ t : Fin 3, ∃ flip : Bool, ∃ p l : Equiv.Perm (Fin 35), ∀ x y : Fin 35,
    y = x ∨ y = (b t).get x ∨ y = (c t).get x →
      (if flip then R (p y) (l x) else R (p x) (l y)) = true

theorem supports_of_relabel {b c : Fin 3 → Vector (Fin 35) 35} {R : Fin 35 → Fin 35 → Bool}
    (σ τ : Equiv.Perm (Fin 35)) (hs : Supports b c (fun x z => R (σ x) (τ z))) :
    Supports b c R := by
  obtain ⟨t, flip, p, l, h⟩ := hs
  exact ⟨t, flip, p.trans σ, l.trans τ, fun x y hxy => h x y hxy⟩

theorem supports_of_transpose {b c : Fin 3 → Vector (Fin 35) 35} {R : Fin 35 → Fin 35 → Bool}
    (hs : Supports b c (fun x z => R z x)) : Supports b c R := by
  obtain ⟨t, flip, p, l, h⟩ := hs
  cases flip with
  | false => exact ⟨t, true, l, p, fun x y hxy => h x y hxy⟩
  | true => exact ⟨t, false, l, p, fun x y hxy => h x y hxy⟩

end Erdos64Cage35

namespace Cage70.PartialHall
open Finset Erdos64Cage35

private lemma linked_symm' {n : ℕ} {R : Fin n → Fin n → Bool} {x y : Fin n}
    (h : linked R x y) : linked R y x := by
  obtain ⟨hne, a, hx, hy⟩ := h
  exact ⟨hne.symm, a, hy, hx⟩

private lemma linked_card' {n : ℕ} {R : Fin n → Fin n → Bool}
    (h : ValidInc n R) (x : Fin n) :
    (univ.filter (fun y => linked R x y)).card = 6 := by
  let ls := univ.filter (fun z => R x z = true)
  let pts : Fin n → Finset (Fin n) := fun z =>
    (univ.filter (fun a => R a z = true)).erase x
  have covers : univ.filter (fun y => linked R x y) = ls.biUnion pts := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, ls, pts, mem_erase]
    constructor
    · rintro ⟨hne, z, hxz, hyz⟩
      exact ⟨z, hxz, hne.symm, hyz⟩
    · rintro ⟨z, hxz, hne, hyz⟩
      exact ⟨hne.symm, z, hxz, hyz⟩
  have disj : (ls : Set (Fin n)).PairwiseDisjoint pts := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro y hya hyb
    have hya' := mem_erase.mp hya
    have hyb' := mem_erase.mp hyb
    exact hab (h.pair x y a b hya'.1.symm (mem_filter.mp ha).2
      (mem_filter.mp hya'.2).2 (mem_filter.mp hb).2 (mem_filter.mp hyb'.2).2)
  rw [covers, Finset.card_biUnion disj]
  calc
    ∑ z ∈ ls, (pts z).card = ∑ _z ∈ ls, 2 := by
      apply Finset.sum_congr rfl
      intro z hz
      dsimp only [pts]
      have hm : x ∈ univ.filter (fun a => R a z = true) :=
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
      rw [Finset.card_erase_of_mem hm, h.cols z]
    _ = 6 := by
      rw [Finset.sum_const, smul_eq_mul]
      dsimp only [ls]
      rw [h.rows x]

def second {n : ℕ} (R : Fin n → Fin n → Bool) (x y : Fin n) : Finset (Fin n) :=
  univ.filter (fun z => linked R y z ∧ z ≠ x ∧ ¬ linked R x z)

theorem second_card {n : ℕ} {R : Fin n → Fin n → Bool}
    (h : ValidInc n R) {x y : Fin n} (hxy : linked R x y) :
    (second R x y).card = 4 := by
  obtain ⟨hne, a, hxa, hya⟩ := hxy
  let s := ((univ.filter (fun p => R p a = true)).erase x).erase y
  have hx : x ∈ univ.filter (fun p => R p a = true) :=
    mem_filter.mpr ⟨mem_univ _, hxa⟩
  have hy : y ∈ (univ.filter (fun p => R p a = true)).erase x :=
    mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨mem_univ _, hya⟩⟩
  have hs : s.card = 1 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, h.cols a]
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hw1 := mem_erase.mp hw
  have hw2 := mem_erase.mp hw1.2
  have hwa := (mem_filter.mp hw2.2).2
  have hxw : linked R x w := ⟨hw2.1.symm, a, hxa, hwa⟩
  have hyw : linked R y w := ⟨hw1.1.symm, a, hya, hwa⟩
  have hyx : linked R y x := ⟨hne.symm, a, hya, hxa⟩
  let L := univ.filter (fun z => linked R y z)
  have hxL : x ∈ L := mem_filter.mpr ⟨mem_univ _, hyx⟩
  have hwL : w ∈ L.erase x :=
    mem_erase.mpr ⟨hw2.1, mem_filter.mpr ⟨mem_univ _, hyw⟩⟩
  have eq : second R x y = (L.erase x).erase w := by
    ext z
    simp only [second, L, mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro ⟨hyz, hzx, hn⟩
      refine ⟨?_, hzx, hyz⟩
      intro e
      subst z
      exact hn hxw
    · rintro ⟨hzw, hzx, hyz⟩
      refine ⟨hyz, hzx, ?_⟩
      intro hxz
      exact hzw (h.sq x y z w hne hxz hyz hxw hyw)
  rw [eq, Finset.card_erase_of_mem hwL, Finset.card_erase_of_mem hxL]
  change (univ.filter (fun z => linked R y z)).card - 1 - 1 = 4
  rw [linked_card' h y]

def upperFront {n : ℕ} (U : Fin n → Fin n → Bool) (x : Fin n)
    (K : Finset (Fin n)) (y : Fin n) : Finset (Fin n) :=
  univ.filter (fun z => (z = y ∨ linked U y z) ∧ z ≠ x ∧ z ∉ K)

theorem partial_hall {n : ℕ} {R U : Fin n → Fin n → Bool}
    (h : ValidInc n R) (inc : ∀ p l, R p l = true → U p l = true)
    (x : Fin n) (K T : Finset (Fin n)) (sub : T ⊆ K)
    (known : ∀ y ∈ K, linked R x y) :
    4 * T.card ≤ (T.biUnion (upperFront U x K)).card := by
  have disj : (T : Set (Fin n)).PairwiseDisjoint (second R x) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    have hza' := (mem_filter.mp hza).2
    have hzb' := (mem_filter.mp hzb).2
    have hax := linked_symm' (known a (sub ha))
    have hbx := linked_symm' (known b (sub hb))
    exact hza'.2.1 (h.sq a b x z hab hax hbx hza'.1 hzb'.1).symm
  have card : (T.biUnion (second R x)).card = 4 * T.card := by
    rw [Finset.card_biUnion disj]
    calc
      ∑ y ∈ T, (second R x y).card = ∑ _y ∈ T, 4 := by
        apply Finset.sum_congr rfl
        intro y hy
        exact second_card h (known y (sub hy))
      _ = 4 * T.card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have incl : T.biUnion (second R x) ⊆ T.biUnion (upperFront U x K) := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_biUnion.mp hz
    have hz' := (mem_filter.mp hzy).2
    obtain ⟨hne, l, hyl, hzl⟩ := hz'.1
    have hU : linked U y z := ⟨hne, l, inc y l hyl, inc z l hzl⟩
    have hnot : z ∉ K := fun hk => hz'.2.2 (known z hk)
    exact mem_biUnion.mpr ⟨y, hy,
      mem_filter.mpr ⟨mem_univ _, Or.inr hU, hz'.2.1, hnot⟩⟩
  rw [← card]
  exact Finset.card_le_card incl

def fourBall {n : ℕ} (U : Fin n → Fin n → Bool) (x : Fin n) : Finset (Fin n) :=
  univ.filter (fun z => z = x ∨ linked U x z ∨
    ∃ y : Fin n, linked U x y ∧ linked U y z)

theorem fourBall_card {n : ℕ} {R U : Fin n → Fin n → Bool}
    (h : ValidInc n R) (inc : ∀ p l, R p l = true → U p l = true)
    (x : Fin n) : 31 ≤ (fourBall U x).card := by
  let K := univ.filter (fun y => linked R x y)
  have known : ∀ y ∈ K, linked R x y := fun y hy => (mem_filter.mp hy).2
  have kc : K.card = 6 := linked_card' h x
  have xx : x ∉ K := by
    intro hx
    exact (known x hx).1 rfl
  have nc : (insert x K).card = 7 := by
    rw [card_insert_of_notMem xx, kc]
  let F := K.biUnion (upperFront U x K)
  have fc : 24 ≤ F.card := by
    have hf := partial_hall h inc x K K (Subset.refl K) known
    rw [kc] at hf
    exact hf
  have mono : ∀ {a b : Fin n}, linked R a b → linked U a b := by
    rintro a b ⟨hne, z, ha, hb⟩
    exact ⟨hne, z, inc a z ha, inc b z hb⟩
  have disj : Disjoint (insert x K) F := by
    apply disjoint_left.mpr
    intro z hn hf
    obtain ⟨y, hy, hz⟩ := mem_biUnion.mp hf
    have hz' := (mem_filter.mp hz).2
    rcases mem_insert.mp hn with hx | hk
    · exact hz'.2.1 hx
    · exact hz'.2.2 hk
  have sub : insert x K ∪ F ⊆ fourBall U x := by
    intro z hz
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hz with hn | hf
    · rcases mem_insert.mp hn with hx | hk
      · exact Or.inl hx
      · exact Or.inr (Or.inl (mono (known z hk)))
    · obtain ⟨y, hy, hzy⟩ := mem_biUnion.mp hf
      rcases (mem_filter.mp hzy).2.1 with he | hlink
      · subst z
        exact Or.inr (Or.inl (mono (known y hy)))
      · exact Or.inr (Or.inr ⟨y, mono (known y hy), hlink⟩)
  have card := card_le_card sub
  rw [card_union_of_disjoint disj, nc] at card
  omega

end Cage70.PartialHall

namespace Cage70.PartialHall

open Finset Erdos64Cage35

theorem fourBall_card_eq {n : ℕ} {R : Fin n → Fin n → Bool}
    (h : ValidInc n R) (x : Fin n) : (fourBall R x).card = 31 := by
  let K := univ.filter (fun y => linked R x y)
  have kc : K.card = 6 := linked_card' h x
  have cover : fourBall R x ⊆ insert x K ∪ K.biUnion (second R x) := by
    intro z hz
    by_cases hx : z = x
    · exact mem_union.mpr (Or.inl (mem_insert.mpr (Or.inl hx)))
    by_cases hk : linked R x z
    · exact mem_union.mpr (Or.inl (mem_insert.mpr
        (Or.inr (mem_filter.mpr ⟨mem_univ _, hk⟩))))
    rcases (mem_filter.mp hz).2 with he | hl | ⟨y, hxy, hyz⟩
    · exact (hx he).elim
    · exact (hk hl).elim
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨y, mem_filter.mpr ⟨mem_univ _, hxy⟩,
          mem_filter.mpr ⟨mem_univ _, hyz, hx, hk⟩⟩))
  have total : (K.biUnion (second R x)).card ≤ 24 := by
    calc
      _ ≤ ∑ y ∈ K, (second R x y).card := Finset.card_biUnion_le
      _ = ∑ _y ∈ K, 4 := by
        apply Finset.sum_congr rfl
        intro y hy
        exact second_card h (mem_filter.mp hy).2
      _ = 24 := by rw [Finset.sum_const, smul_eq_mul, kc]
  have first := Finset.card_insert_le x K
  have top := (card_le_card cover).trans (Finset.card_union_le _ _)
  have bottom := fourBall_card (U := R) h (fun _ _ he => he) x
  omega

abbrev Vertex35 := Fin 35
abbrev Matrix35 := Vertex35 → Vertex35 → Bool

def outside (R : Matrix35) (x : Vertex35) : Finset Vertex35 :=
  (fourBall R x)ᶜ

theorem outside_card {R : Matrix35} (h : ValidInc 35 R) (x : Vertex35) :
    (outside R x).card = 4 := by
  rw [outside, Finset.card_compl, Fintype.card_fin, fourBall_card_eq h]

end Cage70.PartialHall

/-! ## Five mutually distant vertices
The five centers leave thirty other points. Label these by the two lifts
of each of the fifteen edges of the Petersen graph. The missing color and
a rank in that color index a base edge. -/
namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall

structure Five (R : Matrix35) (S : Finset Vertex35) : Prop where
  size : S.card = 5
  far : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∈ outside R x

def groupAt (R : Matrix35) (a : Vertex35) : Finset Vertex35 :=
  univ.filter (fun x => linked R a x)

def pencil (R : Matrix35) (x : Vertex35) : Finset Vertex35 :=
  univ.filter (fun z => R x z = true)

def transversals (R : Matrix35) (S : Finset Vertex35) : Finset Vertex35 :=
  (S.biUnion (pencil R))ᶜ

variable {R : Matrix35} {S : Finset Vertex35}

theorem group_card (h : ValidInc 35 R) (a : Vertex35) :
    (groupAt R a).card = 6 := linked_card' h a

theorem center_outside (h : ValidInc 35 R) (hs : Five R S)
    {a : Vertex35} (ha : a ∈ S) : outside R a = S.erase a := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    exact hs.far a ha x (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm
  · rw [outside_card h, card_erase_of_mem ha, hs.size]

theorem group_not_center (hs : Five R S) {a x : Vertex35}
    (ha : a ∈ S) (hx : x ∈ groupAt R a) : x ∉ S := by
  intro hxS
  have hax : linked R a x := (mem_filter.mp hx).2
  exact (mem_compl.mp (hs.far a ha x hxS hax.1))
    (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl hax)⟩)

theorem groups_disjoint (hs : Five R S) :
    (S : Set Vertex35).PairwiseDisjoint (groupAt R) := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro x hxa hxb
  have hax : linked R a x := (mem_filter.mp hxa).2
  have hxb' : linked R x b := linked_symm' (mem_filter.mp hxb).2
  exact (mem_compl.mp (hs.far a ha b hb hab))
    (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨x, hax, hxb'⟩)⟩)

theorem group_partition (h : ValidInc 35 R) (hs : Five R S) :
    S.biUnion (groupAt R) = Sᶜ := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
    exact mem_compl.mpr (group_not_center hs ha hxa)
  · rw [Finset.card_compl, Fintype.card_fin, hs.size, card_biUnion (groups_disjoint hs)]
    have total : (∑ a ∈ S, (groupAt R a).card) = 30 := by
      calc
        _ = ∑ _a ∈ S, 6 := by
          apply Finset.sum_congr rfl
          intro a _
          exact group_card h a
        _ = 30 := by rw [Finset.sum_const, smul_eq_mul, hs.size]
    rw [total]

theorem unique_cross_neighbor (h : ValidInc 35 R) (hs : Five R S)
    {a b x : Vertex35} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hx : x ∈ groupAt R a) :
    ∃! y, y ∈ groupAt R b ∧ linked R x y := by
  have nx := group_not_center hs ha hx
  have nb : b ≠ x := fun eq => nx (eq ▸ hb)
  have notB : x ∉ groupAt R b :=
    fun hxb => Finset.disjoint_left.mp (groups_disjoint hs ha hb hab) hx hxb
  have notFar : x ∉ outside R b := by
    rw [center_outside h hs hb]
    exact fun hmem => nx (mem_erase.mp hmem).2
  have reached : x ∈ fourBall R b := by
    by_contra missing
    exact notFar (mem_compl.mpr missing)
  rcases (mem_filter.mp reached).2 with he | hl | ⟨y, hby, hyx⟩
  · exact (nb he.symm).elim
  · exact (notB (mem_filter.mpr ⟨mem_univ _, hl⟩)).elim
  · have hxy := linked_symm' hyx
    refine ⟨y, ⟨mem_filter.mpr ⟨mem_univ _, hby⟩, hxy⟩, ?_⟩
    intro z hz
    exact h.sq b x z y nb (mem_filter.mp hz.1).2 hz.2 hby hxy

theorem center_pencils_disjoint (hs : Five R S) :
    (S : Set Vertex35).PairwiseDisjoint (pencil R) := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro z hza hzb
  have link : linked R a b := ⟨hab, z, (mem_filter.mp hza).2, (mem_filter.mp hzb).2⟩
  exact group_not_center hs ha (mem_filter.mpr ⟨mem_univ _, link⟩) hb

theorem transversal_count (h : ValidInc 35 R) (hs : Five R S) :
    (transversals R S).card = 20 := by
  have stars : (S.biUnion (pencil R)).card = 15 := by
    rw [card_biUnion (center_pencils_disjoint hs)]
    calc
      _ = ∑ _a ∈ S, 3 := by
        apply Finset.sum_congr rfl
        intro a _
        exact h.rows a
      _ = 15 := by rw [Finset.sum_const, smul_eq_mul, hs.size]
  rw [transversals, card_compl, Fintype.card_fin, stars]

theorem transversal_not_center {a z : Vertex35} (ha : a ∈ S)
    (hz : z ∈ transversals R S) (haz : R a z = true) : False :=
  (mem_compl.mp hz) (mem_biUnion.mpr
    ⟨a, ha, mem_filter.mpr ⟨mem_univ _, haz⟩⟩)

theorem transversal_group_unique (h : ValidInc 35 R)
    {a x y z : Vertex35} (ha : a ∈ S) (hz : z ∈ transversals R S)
    (hx : x ∈ groupAt R a) (hy : y ∈ groupAt R a)
    (hxz : R x z = true) (hyz : R y z = true) : x = y := by
  by_contra hxy
  obtain ⟨hax, l, hal, hxl⟩ := (mem_filter.mp hx).2
  obtain ⟨hay, m, ham, hym⟩ := (mem_filter.mp hy).2
  exact h.no_6cycle hxy hax.symm hay.symm (a := z) (b := m) (c := l)
    (by
      intro eq
      subst m
      exact transversal_not_center ha hz ham)
    hxz hyz hym ham hal hxl

end Cage70.Petersen

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall

variable {R : Matrix35} {S : Finset Vertex35}

def through (R : Matrix35) (S : Finset Vertex35) (x : Vertex35) : Finset Vertex35 :=
  pencil R x ∩ transversals R S

def hits (R : Matrix35) (S : Finset Vertex35) (a : Vertex35) : Finset Vertex35 :=
  (groupAt R a).biUnion (through R S)

def omitting (R : Matrix35) (S : Finset Vertex35) (a b : Vertex35) : Finset Vertex35 :=
  transversals R S \ (hits R S a ∪ hits R S b)

theorem through_iff {x z : Vertex35} :
    z ∈ through R S x ↔ R x z = true ∧ z ∈ transversals R S := by
  simp only [through, pencil, mem_inter, mem_filter, mem_univ, true_and]

theorem hits_sub (R : Matrix35) (S : Finset Vertex35) (a : Vertex35) :
    hits R S a ⊆ transversals R S := by
  intro z hz
  obtain ⟨x, _, hx⟩ := mem_biUnion.mp hz
  exact (through_iff.mp hx).2

theorem center_eq_of_incident (hs : Five R S) {a b x z : Vertex35}
    (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ groupAt R a)
    (hbz : R b z = true) (hxz : R x z = true) : a = b := by
  by_contra hab
  have hbx : b ≠ x := fun e => group_not_center hs ha hx (e ▸ hb)
  have hxb : x ∈ groupAt R b :=
    mem_filter.mpr ⟨mem_univ _, hbx, z, hbz, hxz⟩
  exact Finset.disjoint_left.mp (groups_disjoint hs ha hb hab) hx hxb

theorem through_card (h : ValidInc 35 R) (hs : Five R S) {a x : Vertex35}
    (ha : a ∈ S) (hx : x ∈ groupAt R a) : (through R S x).card = 2 := by
  obtain ⟨hax, l, hal, hxl⟩ := (mem_filter.mp hx).2
  have hl : l ∈ pencil R x := mem_filter.mpr ⟨mem_univ _, hxl⟩
  have eq : through R S x = (pencil R x).erase l := by
    ext z
    rw [through_iff, mem_erase]
    constructor
    · rintro ⟨hxz, hz⟩
      refine ⟨?_, mem_filter.mpr ⟨mem_univ _, hxz⟩⟩
      intro he
      subst z
      exact transversal_not_center ha hz hal
    · rintro ⟨hne, hz⟩
      have hxz := (mem_filter.mp hz).2
      refine ⟨hxz, mem_compl.mpr ?_⟩
      intro hcenter
      obtain ⟨b, hb, hbz⟩ := mem_biUnion.mp hcenter
      have hbz' := (mem_filter.mp hbz).2
      have hab := center_eq_of_incident hs ha hb hx hbz' hxz
      subst b
      exact hne (h.pair a x z l hax hbz' hxz hal hxl)
  rw [eq, card_erase_of_mem hl]
  have row : (pencil R x).card = 3 := h.rows x
  rw [row]

theorem through_disjoint (h : ValidInc 35 R) {a : Vertex35} (ha : a ∈ S) :
    (groupAt R a : Set Vertex35).PairwiseDisjoint (through R S) := by
  intro x hx y hy hxy
  apply Finset.disjoint_left.mpr
  intro z hxz hyz
  exact hxy (transversal_group_unique h ha (through_iff.mp hxz).2 hx hy
    (through_iff.mp hxz).1 (through_iff.mp hyz).1)

theorem hits_card (h : ValidInc 35 R) (hs : Five R S) {a : Vertex35} (ha : a ∈ S) :
    (hits R S a).card = 12 := by
  rw [hits, card_biUnion (through_disjoint h ha)]
  calc
    _ = ∑ _x ∈ groupAt R a, 2 := by
      apply Finset.sum_congr rfl
      intro x hx
      exact through_card h hs ha hx
    _ = 12 := by rw [Finset.sum_const, smul_eq_mul, group_card h a]

theorem cross_transversal (hs : Five R S) {a b x y z : Vertex35}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hx : x ∈ groupAt R a) (hy : y ∈ groupAt R b)
    (hxz : R x z = true) (hyz : R y z = true) : z ∈ transversals R S := by
  apply mem_compl.mpr
  intro hz
  obtain ⟨c, hc, hcz⟩ := mem_biUnion.mp hz
  have hcz' := (mem_filter.mp hcz).2
  have hac := center_eq_of_incident hs ha hc hx hcz' hxz
  have hbc := center_eq_of_incident hs hb hc hy hcz' hyz
  exact hab (hac.trans hbc.symm)

theorem cross_through_singleton (h : ValidInc 35 R) (hs : Five R S)
    {a b x : Vertex35} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hx : x ∈ groupAt R a) :
    (through R S x ∩ hits R S b).card = 1 := by
  obtain ⟨y, ⟨hy, hxy, z, hxz, hyz⟩, huniq⟩ := unique_cross_neighbor h hs ha hb hab hx
  have ht := cross_transversal hs ha hb hab hx hy hxz hyz
  apply Finset.card_eq_one.mpr
  refine ⟨z, ?_⟩
  ext w
  rw [mem_inter, mem_singleton]
  constructor
  · rintro ⟨hxw, hw⟩
    obtain ⟨u, hu, huw⟩ := mem_biUnion.mp hw
    have hxu : x ≠ u := by
      intro he
      subst u
      exact Finset.disjoint_left.mp (groups_disjoint hs ha hb hab) hx hu
    have hxw' := (through_iff.mp hxw).1
    have huw' := (through_iff.mp huw).1
    have huy := huniq u ⟨hu, hxu, w, hxw', huw'⟩
    subst u
    exact h.pair x y w z hxy hxw' huw' hxz hyz
  · rintro rfl
    exact ⟨through_iff.mpr ⟨hxz, ht⟩, mem_biUnion.mpr
      ⟨y, hy, through_iff.mpr ⟨hyz, ht⟩⟩⟩

theorem hits_inter_card (h : ValidInc 35 R) (hs : Five R S)
    {a b : Vertex35} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    (hits R S a ∩ hits R S b).card = 6 := by
  let f := fun x => through R S x ∩ hits R S b
  have eq : hits R S a ∩ hits R S b = (groupAt R a).biUnion f := by
    ext z
    constructor
    · intro hz
      obtain ⟨hza, hzb⟩ := mem_inter.mp hz
      obtain ⟨x, hx, hxz⟩ := mem_biUnion.mp hza
      exact mem_biUnion.mpr ⟨x, hx, mem_inter.mpr ⟨hxz, hzb⟩⟩
    · intro hz
      obtain ⟨x, hx, hxz⟩ := mem_biUnion.mp hz
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x, hx, (mem_inter.mp hxz).1⟩, (mem_inter.mp hxz).2⟩
  have dj : (groupAt R a : Set Vertex35).PairwiseDisjoint f := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact Finset.disjoint_left.mp (through_disjoint h ha hx hy hxy)
      (mem_inter.mp hz).1 (mem_inter.mp hz').1
  rw [eq, card_biUnion dj]
  calc
    _ = ∑ _x ∈ groupAt R a, 1 := by
      apply Finset.sum_congr rfl
      intro x hx
      exact cross_through_singleton h hs ha hb hab hx
    _ = 6 := by rw [Finset.sum_const, smul_eq_mul, group_card h a]

theorem omitting_card (h : ValidInc 35 R) (hs : Five R S)
    {a b : Vertex35} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    (omitting R S a b).card = 2 := by
  have sub : hits R S a ∪ hits R S b ⊆ transversals R S :=
    Finset.union_subset (hits_sub R S a) (hits_sub R S b)
  have count := Finset.card_union_add_card_inter (hits R S a) (hits R S b)
  rw [hits_card h hs ha, hits_card h hs hb, hits_inter_card h hs ha hb hab] at count
  rw [omitting, card_sdiff_of_subset sub, transversal_count h hs]
  omega

def colors (R : Matrix35) (S : Finset Vertex35) (z : Vertex35) : Finset Vertex35 :=
  S.filter (fun a => z ∈ hits R S a)

def label (R : Matrix35) (S : Finset Vertex35) (z : Vertex35) : Finset Vertex35 :=
  S \ colors R S z

def fiber (R : Matrix35) (S Q : Finset Vertex35) : Finset Vertex35 :=
  (transversals R S).filter (fun z => label R S z = Q)

theorem colors_sub (R : Matrix35) (S : Finset Vertex35) (z : Vertex35) :
    colors R S z ⊆ S := Finset.filter_subset _ _

theorem color_of_incident {a x z : Vertex35} (ha : a ∈ S) (hx : x ∈ groupAt R a)
    (hxz : z ∈ through R S x) : a ∈ colors R S z :=
  mem_filter.mpr ⟨ha, mem_biUnion.mpr ⟨x, hx, hxz⟩⟩

theorem incident_group (h : ValidInc 35 R) (hs : Five R S) {x z : Vertex35}
    (hz : z ∈ transversals R S) (hxz : R x z = true) :
    ∃ a ∈ S, x ∈ groupAt R a := by
  have nx : x ∉ S := fun hx => transversal_not_center hx hz hxz
  have hu : x ∈ S.biUnion (groupAt R) := by
    rw [group_partition h hs]
    exact mem_compl.mpr nx
  exact mem_biUnion.mp hu

theorem colors_card (h : ValidInc 35 R) (hs : Five R S) {z : Vertex35}
    (hz : z ∈ transversals R S) : (colors R S z).card = 3 := by
  have hits_point : ∀ a ∈ colors R S z, ∃ x, x ∈ groupAt R a ∧ R x z = true := by
    intro a ha
    obtain ⟨x, hx, hxz⟩ := mem_biUnion.mp (mem_filter.mp ha).2
    exact ⟨x, hx, (through_iff.mp hxz).1⟩
  choose pt hpt using hits_point
  apply Eq.trans _ (h.cols z)
  apply Finset.card_bij pt
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (hpt a ha).2⟩
  · intro a ha b hb he
    by_contra hab
    have x : pt a ha ∈ groupAt R b := he.symm ▸ (hpt b hb).1
    exact Finset.disjoint_left.mp
      (groups_disjoint hs (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab) (hpt a ha).1 x
  · intro x hx
    have hxz := (mem_filter.mp hx).2
    obtain ⟨a, ha, hxa⟩ := incident_group h hs hz hxz
    have hac := color_of_incident ha hxa (through_iff.mpr ⟨hxz, hz⟩)
    exact ⟨a, hac, transversal_group_unique h ha hz (hpt a hac).1 hxa (hpt a hac).2 hxz⟩

theorem label_card (h : ValidInc 35 R) (hs : Five R S) {z : Vertex35}
    (hz : z ∈ transversals R S) : (label R S z).card = 2 := by
  rw [label, card_sdiff_of_subset (colors_sub R S z), hs.size, colors_card h hs hz]

theorem fiber_card (h : ValidInc 35 R) (hs : Five R S)
    {Q : Finset Vertex35} (hq : Q ⊆ S) (hsize : Q.card = 2) :
    (fiber R S Q).card = 2 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hsize
  have ha : a ∈ S := hq (by simp)
  have hb : b ∈ S := hq (by simp)
  have eq : fiber R S {a, b} = omitting R S a b := by
    ext z
    rw [fiber, mem_filter, omitting, mem_sdiff, mem_union]
    constructor
    · rintro ⟨hz, he⟩
      have hna := (mem_sdiff.mp (show a ∈ label R S z by rw [he]; simp)).2
      have hnb := (mem_sdiff.mp (show b ∈ label R S z by rw [he]; simp)).2
      refine ⟨hz, ?_⟩
      rintro (hza | hzb)
      · exact hna (mem_filter.mpr ⟨ha, hza⟩)
      · exact hnb (mem_filter.mpr ⟨hb, hzb⟩)
    · rintro ⟨hz, hn⟩
      refine ⟨hz, Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_sdiff.mpr ⟨ha, fun hm => hn (Or.inl (mem_filter.mp hm).2)⟩
        · have hx' := mem_singleton.mp hx
          subst x
          exact mem_sdiff.mpr ⟨hb, fun hm => hn (Or.inr (mem_filter.mp hm).2)⟩
      · exact le_of_eq (by rw [label_card h hs hz, Finset.card_pair hab])
  rw [eq, omitting_card h hs ha hb hab]

theorem partner_label (h : ValidInc 35 R) (hs : Five R S)
    {a x z w : Vertex35} (ha : a ∈ S) (hx : x ∈ groupAt R a)
    (hz : z ∈ through R S x) (hw : w ∈ through R S x) (hne : z ≠ w) :
    label R S w = (colors R S z).erase a := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨hba, hbc⟩ := mem_erase.mp hb
    have hbs := (mem_filter.mp hbc).1
    apply mem_sdiff.mpr
    refine ⟨hbs, ?_⟩
    intro hb'
    obtain ⟨l, hl⟩ := card_eq_one.mp (cross_through_singleton h hs ha hbs hba.symm hx)
    have hzl : z ∈ through R S x ∩ hits R S b :=
      mem_inter.mpr ⟨hz, (mem_filter.mp hbc).2⟩
    have hwl : w ∈ through R S x ∩ hits R S b :=
      mem_inter.mpr ⟨hw, (mem_filter.mp hb').2⟩
    rw [hl, mem_singleton] at hzl hwl
    exact hne (hzl.trans hwl.symm)
  · apply le_of_eq
    rw [label_card h hs (through_iff.mp hw).2, card_erase_of_mem (color_of_incident ha hx hz),
      colors_card h hs (through_iff.mp hz).2]

theorem projected_disjoint (h : ValidInc 35 R) (hs : Five R S)
    {z w : Vertex35} (hz : z ∈ transversals R S) (hw : w ∈ transversals R S)
    (hedge : linked (fun l p => R p l) z w) :
    Disjoint (label R S z) (label R S w) := by
  obtain ⟨hne, x, hxz, hxw⟩ := hedge
  obtain ⟨a, ha, hx⟩ := incident_group h hs hz hxz
  rw [partner_label h hs ha hx (through_iff.mpr ⟨hxz, hz⟩)
    (through_iff.mpr ⟨hxw, hw⟩) hne]
  apply Finset.disjoint_left.mpr
  intro b hb hb'
  exact (mem_sdiff.mp hb).2 (mem_erase.mp hb').2

theorem unique_lift (h : ValidInc 35 R) (hs : Five R S) {z : Vertex35}
    (hz : z ∈ transversals R S) {Q : Finset Vertex35} (hq : Q ⊆ S)
    (hsize : Q.card = 2) (hd : Disjoint (label R S z) Q) :
    ∃! w, w ∈ fiber R S Q ∧ linked (fun l p => R p l) z w := by
  have sub : Q ⊆ colors R S z := by
    intro b hb
    by_contra miss
    exact Finset.disjoint_left.mp hd (mem_sdiff.mpr ⟨hq hb, miss⟩) hb
  have one : (colors R S z \ Q).card = 1 := by
    rw [card_sdiff_of_subset sub, colors_card h hs hz, hsize]
  obtain ⟨a, ha⟩ := card_eq_one.mp one
  have hm : a ∈ colors R S z \ Q := by rw [ha, mem_singleton]
  obtain ⟨hac, han⟩ := mem_sdiff.mp hm
  have hsa := (mem_filter.mp hac).1
  have eq : Q = (colors R S z).erase a := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      exact mem_erase.mpr ⟨fun he => han (he ▸ hb), sub hb⟩
    · exact le_of_eq (by rw [card_erase_of_mem hac, colors_card h hs hz, hsize])
  obtain ⟨x, hx, hxz⟩ := mem_biUnion.mp (mem_filter.mp hac).2
  have one' : ((through R S x).erase z).card = 1 := by
    rw [card_erase_of_mem hxz, through_card h hs hsa hx]
  obtain ⟨w, hw⟩ := card_eq_one.mp one'
  have hmw : w ∈ (through R S x).erase z := by rw [hw, mem_singleton]
  obtain ⟨hwz, hxw⟩ := mem_erase.mp hmw
  have hwq := (partner_label h hs hsa hx hxz hxw hwz.symm).trans eq.symm
  refine ⟨w, ⟨mem_filter.mpr ⟨(through_iff.mp hxw).2, hwq⟩, hwz.symm,
    x, (through_iff.mp hxz).1, (through_iff.mp hxw).1⟩, ?_⟩
  rintro u ⟨hu, hzu, y, hyz, hyu⟩
  obtain ⟨hut, huq⟩ := mem_filter.mp hu
  obtain ⟨b, hb, hy⟩ := incident_group h hs hz hyz
  have hbc := color_of_incident hb hy (through_iff.mpr ⟨hyz, hz⟩)
  have hbq : b ∉ Q := by
    rw [← huq]
    intro hmem
    exact (mem_sdiff.mp hmem).2 (color_of_incident hb hy (through_iff.mpr ⟨hyu, hut⟩))
  have hba : b ∈ colors R S z \ Q := mem_sdiff.mpr ⟨hbc, hbq⟩
  rw [ha, mem_singleton] at hba
  subst b
  have hyx := transversal_group_unique h hsa hz hy hx hyz (through_iff.mp hxz).1
  subst y
  have umem : u ∈ (through R S x).erase z :=
    mem_erase.mpr ⟨hzu.symm, through_iff.mpr ⟨hyu, hut⟩⟩
  rwa [hw, mem_singleton] at umem

end Cage70.Petersen

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall

abbrev Sheet := ZMod 2
abbrev GroupLabel := Finset Vertex35
abbrev SectionMap := GroupLabel → Sheet → Vertex35
abbrev VoltageMap := GroupLabel → GroupLabel → Sheet

def IsLabel (S P : GroupLabel) : Prop := P ⊆ S ∧ P.card = 2

def Adjacent (S P Q : GroupLabel) : Prop :=
  IsLabel S P ∧ IsLabel S Q ∧ Disjoint P Q

def Sections (R : Matrix35) (S : GroupLabel) (l : SectionMap) : Prop :=
  ∀ P, IsLabel S P → Function.Injective (l P) ∧
    ∀ z, z ∈ fiber R S P ↔ ∃ i, z = l P i

def Voltages (R : Matrix35) (S : GroupLabel) (l : SectionMap) (v : VoltageMap) : Prop :=
  ∀ P Q, Adjacent S P Q → ∀ i j,
    linked (fun z x => R x z) (l P i) (l Q j) ↔ j = i + v P Q

variable {R : Matrix35} {S P Q : GroupLabel} {l : SectionMap} {v : VoltageMap}

theorem sheet_cases : ∀ i : Sheet, i = 0 ∨ i = 1 := by decide

theorem adjacent_swap (ha : Adjacent S P Q) : Adjacent S Q P :=
  ⟨ha.2.1, ha.1, ha.2.2.symm⟩

theorem choose_sections (h : ValidInc 35 R) (hs : Five R S) :
    ∃ l, Sections R S l := by
  classical
  let valid (P : GroupLabel) (f : Sheet → Vertex35) : Prop :=
    IsLabel S P → Function.Injective f ∧ ∀ z, z ∈ fiber R S P ↔ ∃ i, z = f i
  have one (P : GroupLabel) : ∃ f, valid P f := by
    by_cases hp : IsLabel S P
    · obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (fiber_card h hs hp.1 hp.2)
      refine ⟨fun i => if i = 0 then a else b, fun _ => ⟨?_, ?_⟩⟩
      · intro i j heq
        rcases sheet_cases i with rfl | rfl <;> rcases sheet_cases j with rfl | rfl
        · rfl
        · exact (hab (by simpa using heq)).elim
        · exact (hab.symm (by simpa using heq)).elim
        · rfl
      · intro z
        rw [he, mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩
        · rintro ⟨i, rfl⟩
          rcases sheet_cases i with rfl | rfl <;> simp
    · exact ⟨fun _ => 0, fun bad => (hp bad).elim⟩
  choose l hl using one
  exact ⟨l, hl⟩

theorem section_mem (hl : Sections R S l) (hp : IsLabel S P) (i : Sheet) :
    l P i ∈ fiber R S P := ((hl P hp).2 _).mpr ⟨i, rfl⟩

theorem section_label (hl : Sections R S l) (hp : IsLabel S P) (i : Sheet) :
    label R S (l P i) = P := (mem_filter.mp (section_mem hl hp i)).2

theorem section_transversal (hl : Sections R S l) (hp : IsLabel S P) (i : Sheet) :
    l P i ∈ transversals R S := (mem_filter.mp (section_mem hl hp i)).1

theorem dual_link_rev {z w : Vertex35}
    (hw : linked (fun z x => R x z) z w) : linked (fun z x => R x z) w z := by
  obtain ⟨hne, x, hxz, hxw⟩ := hw
  exact ⟨hne.symm, x, hxw, hxz⟩

theorem sheet_neighbor (h : ValidInc 35 R) (hs : Five R S) (hl : Sections R S l)
    (ha : Adjacent S P Q) (i : Sheet) :
    ∃! j, linked (fun z x => R x z) (l P i) (l Q j) := by
  have hd : Disjoint (label R S (l P i)) Q := by
    rw [section_label hl ha.1 i]
    exact ha.2.2
  obtain ⟨w, ⟨hw, hedge⟩, huniq⟩ := unique_lift h hs
    (section_transversal hl ha.1 i) ha.2.1.1 ha.2.1.2 hd
  obtain ⟨j, rfl⟩ := ((hl Q ha.2.1).2 w).mp hw
  refine ⟨j, hedge, ?_⟩
  intro k hk
  exact (hl Q ha.2.1).1 (huniq _ ⟨section_mem hl ha.2.1 k, hk⟩)

theorem translation_of_injective (f : Sheet → Sheet) (hf : Function.Injective f)
    (i : Sheet) : f i = i + f 0 := by
  rcases sheet_cases i with rfl | rfl
  · rw [zero_add]
  · have hn : f 0 ≠ f 1 := hf.ne (by decide)
    have aux : ∀ a b : Sheet, a ≠ b → b = 1 + a := by decide
    exact aux _ _ hn

theorem choose_voltages (h : ValidInc 35 R) (hs : Five R S)
    (hl : Sections R S l) : ∃ v, Voltages R S l v := by
  classical
  let valid (P Q : GroupLabel) (b : Sheet) : Prop :=
    Adjacent S P Q → ∀ i j, linked (fun z x => R x z) (l P i) (l Q j) ↔ j = i + b
  have one (P Q : GroupLabel) : ∃ b, valid P Q b := by
    by_cases ha : Adjacent S P Q
    · have nb (i : Sheet) := sheet_neighbor h hs hl ha i
      have ex (i : Sheet) := (nb i).exists
      choose f hf using ex
      have inj : Function.Injective f := by
        intro i j hij
        have hed : linked (fun z x => R x z) (l Q (f j)) (l P i) := by
          rw [← hij]
          exact dual_link_rev (hf i)
        exact (sheet_neighbor h hs hl (adjacent_swap ha) (f j)).unique
          hed (dual_link_rev (hf j))
      refine ⟨f 0, fun _ i j => ?_⟩
      rw [← translation_of_injective f inj i]
      exact ⟨fun edge => (nb i).unique edge (hf i), fun e => e.symm ▸ hf i⟩
    · exact ⟨0, fun bad => (ha bad).elim⟩
  choose v hv using one
  exact ⟨v, hv⟩

theorem voltage_symm (hv : Voltages R S l v) (ha : Adjacent S P Q) :
    v P Q = v Q P := by
  have edge := (hv P Q ha 0 (v P Q)).mpr (zero_add _).symm
  have back := (hv Q P (adjacent_swap ha) (v P Q) 0).mp (dual_link_rev edge)
  have aux : ∀ a b : Sheet, 0 = a + b → a = b := by decide
  exact aux _ _ back

theorem lifted_point (h : ValidInc 35 R) (hv : Voltages R S l v)
    (ha : Adjacent S P Q) (i : Sheet) :
    ∃! x, R x (l P i) = true ∧ R x (l Q (i + v P Q)) = true := by
  obtain ⟨hne, x, hx, hx'⟩ := (hv P Q ha i (i + v P Q)).mpr rfl
  refine ⟨x, ⟨hx, hx'⟩, ?_⟩
  intro y hy
  by_contra hyx
  exact hne (h.pair y x _ _ hyx hy.1 hx hy.2 hx')

end Cage70.Petersen

namespace Cage70.PetersenMates

abbrev Rank3 := Fin 3
abbrev Color := Fin 5

def act (reflection : Bool) (r x : Rank3) : Rank3 :=
  if reflection then r + r - x else x + r

theorem encode (f : Rank3 → Rank3) (hf : Function.Injective f) :
    ∃ (s : Bool) (r : Rank3), ∀ x, f x = act s r x := by
  have all : ∀ a b c : Rank3, a ≠ b → a ≠ c → b ≠ c →
      ∃ (s : Bool) (r : Rank3), a = act s r 0 ∧ b = act s r 1 ∧ c = act s r 2 := by
    decide +kernel
  obtain ⟨s, r, h0, h1, h2⟩ := all (f 0) (f 1) (f 2)
    (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))
  refine ⟨s, r, ?_⟩
  intro x
  fin_cases x
  · exact h0
  · exact h1
  · exact h2

theorem compatibility : ∀ (b : Rank3) (s t : Bool) (a c : Rank3),
    (∀ x : Rank3, act t c (b - x) ≠ b - act s a x) ↔
    (s = t ∧ a + c ≠ if s then b else 0) := by
  decide +kernel

def bias : Color → Color → Rank3 :=
  ![![0,0,0,1,2], ![0,0,0,2,1], ![0,0,0,0,0], ![1,2,0,0,0], ![2,1,0,0,0]]

def transport (i j : Color) (x : Rank3) : Rank3 := bias i j - x

abbrev compatibleFive (s : Bool) (a b c d e : Rank3) : Prop :=
  a + b ≠ 0 ∧ a + c ≠ 0 ∧ a + d ≠ (if s then 1 else 0) ∧
  a + e ≠ (if s then 2 else 0) ∧ b + c ≠ 0 ∧
  b + d ≠ (if s then 2 else 0) ∧ b + e ≠ (if s then 1 else 0) ∧
  c + d ≠ 0 ∧ c + e ≠ 0 ∧ d + e ≠ 0

def assignments (reflection : Bool) : List (List Rank3) :=
  if reflection then
    [[0,1,1,0,1], [0,2,2,2,0], [2,0,2,0,2], [2,2,0,1,1], [1,0,1,1,0], [1,1,0,2,2]]
  else
    [[0,2,2,2,2], [0,1,1,1,1], [1,0,1,1,1], [1,1,0,1,1], [1,1,1,0,1], [1,1,1,1,0],
     [1,1,1,1,1], [2,0,2,2,2], [2,2,0,2,2], [2,2,2,0,2], [2,2,2,2,0], [2,2,2,2,2]]

set_option maxHeartbeats 1000000 in
theorem rotation_cases : ∀ a b c d e : Rank3,
    compatibleFive false a b c d e ↔ [a,b,c,d,e] ∈ assignments false := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem reflection_cases : ∀ a b c d e : Rank3,
    compatibleFive true a b c d e ↔ [a,b,c,d,e] ∈ assignments true := by
  decide +kernel

theorem classify (f : Color → Rank3 → Rank3) (hf : ∀ i, Function.Injective (f i))
    (noSquare : ∀ i j, i ≠ j → ∀ x, f j (transport i j x) ≠ transport i j (f i x)) :
    ∃ (s : Bool) (r : Color → Rank3), (∀ i x, f i x = act s (r i) x) ∧
      [r 0, r 1, r 2, r 3, r 4] ∈ assignments s := by
  choose sign r hr using fun i => encode (f i) (hf i)
  have pairwise (i j : Color) (hne : i ≠ j) :
      sign i = sign j ∧ r i + r j ≠ if sign i then bias i j else 0 := by
    apply (compatibility (bias i j) (sign i) (sign j) (r i) (r j)).mp
    intro x
    have ns := noSquare i j hne x
    unfold transport at ns
    rw [hr, hr] at ns
    exact ns
  have same (i : Color) : sign i = sign 0 := by
    by_cases hi : i = 0
    · exact congrArg sign hi
    · exact (pairwise i 0 hi).1
  refine ⟨sign 0, r, ?_, ?_⟩
  · intro i x
    exact (hr i x).trans (by rw [same i])
  · have diff (i j : Color) (hne : i ≠ j) :
        r i + r j ≠ if sign 0 then bias i j else 0 := by
      have localDiff := (pairwise i j hne).2
      rw [same i] at localDiff
      exact localDiff
    have zero (i j : Color) (hne : i ≠ j) (hz : bias i j = 0) :
        r i + r j ≠ 0 := by
      simpa only [hz, ite_self] using diff i j hne
    have good : compatibleFive (sign 0) (r 0) (r 1) (r 2) (r 3) (r 4) :=
      ⟨zero 0 1 (by decide) rfl, zero 0 2 (by decide) rfl,
        diff 0 3 (by decide), diff 0 4 (by decide),
        zero 1 2 (by decide) rfl, diff 1 3 (by decide), diff 1 4 (by decide),
        zero 2 3 (by decide) rfl, zero 2 4 (by decide) rfl, zero 3 4 (by decide) rfl⟩
    cases h : sign 0
    · rw [h] at good
      exact (rotation_cases _ _ _ _ _).mp good
    · rw [h] at good
      exact (reflection_cases _ _ _ _ _).mp good

end Cage70.PetersenMates

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall Cage70.PetersenMates

abbrev Chart := Color ↪ Vertex35

def firstPair : Color → Rank3 → Finset Color :=
  ![![{1,2}, {1,3}, {1,4}],
    ![{0,2}, {0,4}, {0,3}],
    ![{0,1}, {0,3}, {0,4}],
    ![{0,1}, {0,4}, {0,2}],
    ![{0,1}, {0,2}, {0,3}]]

def secondPair : Color → Rank3 → Finset Color :=
  ![![{3,4}, {2,4}, {2,3}],
    ![{3,4}, {2,3}, {2,4}],
    ![{3,4}, {1,4}, {1,3}],
    ![{2,4}, {1,2}, {1,4}],
    ![{2,3}, {1,3}, {1,2}]]

theorem first_size : ∀ a r, (firstPair a r).card = 2 := by decide +kernel
theorem second_size : ∀ a r, (secondPair a r).card = 2 := by decide +kernel

theorem pair_disjoint : ∀ a r x, x ∈ firstPair a r → x ∉ secondPair a r := by
  decide +kernel

theorem omitted_unique : ∀ a r x, x ∉ firstPair a r → x ∉ secondPair a r → x = a := by
  decide +kernel

theorem first_inj : ∀ a r s, firstPair a r = firstPair a s → r = s := by
  decide +kernel

theorem first_ne_second : ∀ a r s, firstPair a r ≠ secondPair a s := by
  decide +kernel

theorem transport_adjacent : ∀ a b, a ≠ b → ∀ r,
    firstPair a r = firstPair b (transport a b r) ∨
    firstPair a r = secondPair b (transport a b r) ∨
    secondPair a r = firstPair b (transport a b r) ∨
    secondPair a r = secondPair b (transport a b r) := by
  decide +kernel

def leftLabel (c : Chart) (a : Color) (r : Rank3) := (firstPair a r).map c

def rightLabel (c : Chart) (a : Color) (r : Rank3) := (secondPair a r).map c

variable {R : Matrix35} {S : GroupLabel} {l : SectionMap} {v : VoltageMap}
    {c : Chart} {a : Color} {r : Rank3}

theorem chart_exists (hs : Five R S) : ∃ c : Chart, univ.map c = S := by
  have hc : Fintype.card Color = Fintype.card (↥S) := by
    rw [Fintype.card_fin, Fintype.card_coe, hs.size]
  let e := Fintype.equivOfCardEq hc
  let c : Chart := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨c, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (e i).property
  · rw [card_map, card_univ, Fintype.card_fin, hs.size]

theorem chart_mem (hc : univ.map c = S) (i : Color) : c i ∈ S := by
  rw [← hc]
  exact mem_map.mpr ⟨i, mem_univ _, rfl⟩

theorem chart_sub (hc : univ.map c = S) (P : Finset Color) :
    P.map c ⊆ S := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := mem_map.mp hx
  exact chart_mem hc a

theorem chart_inj {P Q : Finset Color} (he : P.map c = Q.map c) : P = Q := by
  ext a
  have eq : c a ∈ P.map c ↔ c a ∈ Q.map c := by rw [he]
  simpa using eq

theorem chart_adjacent (hc : univ.map c = S) (a : Color) (r : Rank3) :
    Adjacent S (leftLabel c a r) (rightLabel c a r) := by
  refine ⟨⟨chart_sub hc _, ?_⟩, ⟨chart_sub hc _, ?_⟩, ?_⟩
  · rw [leftLabel, card_map, first_size]
  · rw [rightLabel, card_map, second_size]
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, he⟩ := mem_map.mp hy
    have eq := c.injective he
    subst j
    exact pair_disjoint a r i hi hj

theorem unique_mate (h : ValidInc 35 R) {u x : Vertex35} (hx : x ∈ groupAt R u) :
    ∃! y, y ∈ groupAt R u ∧ linked R x y := by
  obtain ⟨hux, z, huz, hxz⟩ := (mem_filter.mp hx).2
  let pts := univ.filter (fun y => R y z = true)
  have hu : u ∈ pts := mem_filter.mpr ⟨mem_univ _, huz⟩
  have hxe : x ∈ pts.erase u :=
    mem_erase.mpr ⟨hux.symm, mem_filter.mpr ⟨mem_univ _, hxz⟩⟩
  have ht : pts.card = 3 := h.cols z
  have he : ((pts.erase u).erase x).card = 1 := by
    rw [card_erase_of_mem hxe, card_erase_of_mem hu, ht]
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < ((pts.erase u).erase x).card by omega)
  obtain ⟨hyx, hye⟩ := mem_erase.mp hy
  obtain ⟨hyu, hyt⟩ := mem_erase.mp hye
  have hyz := (mem_filter.mp hyt).2
  have huy : linked R u y := ⟨hyu.symm, z, huz, hyz⟩
  have hxy : linked R x y := ⟨hyx.symm, z, hxz, hyz⟩
  refine ⟨y, ⟨mem_filter.mpr ⟨mem_univ _, huy⟩, hxy⟩, ?_⟩
  intro w hw
  exact h.sq u x w y hux (mem_filter.mp hw.1).2 hw.2 huy hxy

abbrev LiftMap := Color → Rank3 → Sheet → Vertex35

def Coordinates (R : Matrix35) (c : Chart) (l : SectionMap)
    (v : VoltageMap) (p : LiftMap) : Prop :=
  ∀ a r i, R (p a r i) (l (leftLabel c a r) i) = true ∧
    R (p a r i) (l (rightLabel c a r) (i + v (leftLabel c a r) (rightLabel c a r))) = true

variable {p : LiftMap}

theorem choose_coordinates (h : ValidInc 35 R) (hc : univ.map c = S)
    (hv : Voltages R S l v) : ∃ p, Coordinates R c l v p := by
  have ex (a : Color) (r : Rank3) (i : Sheet) :=
    (lifted_point h hv (chart_adjacent hc a r) i).exists
  choose p hp using ex
  exact ⟨p, hp⟩

theorem group_of_labels (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l)
    {x : Vertex35} {i j : Sheet}
    (hx : R x (l (leftLabel c a r) i) = true)
    (hy : R x (l (rightLabel c a r) j) = true) :
    x ∈ groupAt R (c a) := by
  have adj := chart_adjacent hc a r
  have hlt := section_transversal hl adj.1 i
  have hrt := section_transversal hl adj.2.1 j
  obtain ⟨u, hu, hxu⟩ := incident_group h hs hlt hx
  have hlc := color_of_incident hu hxu (through_iff.mpr ⟨hx, hlt⟩)
  have hrc := color_of_incident hu hxu (through_iff.mpr ⟨hy, hrt⟩)
  have nL : u ∉ leftLabel c a r := by
    rw [← section_label hl adj.1 i]
    exact fun hm => (mem_sdiff.mp hm).2 hlc
  have nR : u ∉ rightLabel c a r := by
    rw [← section_label hl adj.2.1 j]
    exact fun hm => (mem_sdiff.mp hm).2 hrc
  rw [← hc] at hu
  obtain ⟨b, _, rfl⟩ := mem_map.mp hu
  have he := omitted_unique a r b
    (fun hb => nL (mem_map.mpr ⟨b, hb, rfl⟩))
    (fun hb => nR (mem_map.mpr ⟨b, hb, rfl⟩))
  subst b
  exact hxu

theorem coordinate_group (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l)
    (hp : Coordinates R c l v p) (a : Color) (r : Rank3) (i : Sheet) :
    p a r i ∈ groupAt R (c a) :=
  group_of_labels h hs hc hl (hp a r i).1 (hp a r i).2

theorem left_ne_right (hc : univ.map c = S) (hl : Sections R S l)
    (a : Color) (r s : Rank3) (i j : Sheet) :
    l (leftLabel c a r) i ≠ l (rightLabel c a s) j := by
  intro he
  have eq := section_label hl (chart_adjacent hc a r).1 i
  rw [he, section_label hl (chart_adjacent hc a s).2.1 j] at eq
  exact first_ne_second a r s (chart_inj eq.symm)

theorem coordinate_injective (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l)
    (hp : Coordinates R c l v p) (a : Color) :
    Function.Injective (fun u : Rank3 × Sheet => p a u.1 u.2) := by
  rintro ⟨r, i⟩ ⟨s, j⟩ he
  change p a r i = p a s j at he
  let z := l (leftLabel c a r) i
  let k := i + v (leftLabel c a r) (rightLabel c a r)
  let w := l (rightLabel c a r) k
  let t := l (leftLabel c a s) j
  have hz : z ∈ through R S (p a r i) :=
    through_iff.mpr ⟨(hp a r i).1, section_transversal hl (chart_adjacent hc a r).1 i⟩
  have hw : w ∈ through R S (p a r i) :=
    through_iff.mpr ⟨(hp a r i).2, section_transversal hl (chart_adjacent hc a r).2.1 k⟩
  have ht : t ∈ through R S (p a r i) := by
    rw [he]
    exact through_iff.mpr ⟨(hp a s j).1, section_transversal hl (chart_adjacent hc a s).1 j⟩
  have exactTwo : ({z, w} : Finset Vertex35) = through R S (p a r i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hz
      · exact hw
    · have hpt := coordinate_group h hs hc hl hp a r i
      have ne : z ≠ w := left_ne_right hc hl a r r i k
      rw [through_card h hs (chart_mem hc a) hpt, Finset.card_pair ne]
  rw [← exactTwo, mem_insert, mem_singleton] at ht
  have eq : t = z := ht.resolve_right (left_ne_right hc hl a s r j k)
  have hte : l (leftLabel c a s) j = l (leftLabel c a r) i := eq
  have labelEq := section_label hl (chart_adjacent hc a s).1 j
  rw [hte, section_label hl (chart_adjacent hc a r).1 i] at labelEq
  have hrs := first_inj a r s (chart_inj labelEq)
  subst s
  have hji := (hl _ (chart_adjacent hc a r).1).1 hte
  subst j
  rfl

theorem coordinate_range (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l)
    (hp : Coordinates R c l v p) (a : Color) :
    univ.image (fun u : Rank3 × Sheet => p a u.1 u.2) = groupAt R (c a) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    exact coordinate_group h hs hc hl hp _ _ _
  · rw [group_card h, card_image_of_injective _ (coordinate_injective h hs hc hl hp a),
      card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]

end Cage70.Petersen

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall Cage70.PetersenMates

def SplitAt (c : Chart) (v : VoltageMap) : Prop :=
  ∀ a r, v (leftLabel c a r) (rightLabel c a r) = 0

def Mated (R : Matrix35) (p : LiftMap) (f : Color → Rank3 → Rank3) : Prop :=
  ∀ a r, linked R (p a r 0) (p a (f a r) 1)

variable {R : Matrix35} {S : GroupLabel} {l : SectionMap} {v : VoltageMap}
    {c : Chart} {p : LiftMap} {f : Color → Rank3 → Rank3}

theorem distinct_colors (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    {a b : Color} (hab : a ≠ b) (r s : Rank3) (i j : Sheet) :
    p a r i ≠ p b s j := by
  intro he
  have hx := coordinate_group h hs hc hl hp a r i
  rw [he] at hx
  exact Finset.disjoint_left.mp (groups_disjoint hs (chart_mem hc a)
    (chart_mem hc b) (c.injective.ne hab)) hx (coordinate_group h hs hc hl hp b s j)

theorem split_incidents (hp : Coordinates R c l v p) (hv : SplitAt c v)
    (a : Color) (r : Rank3) (i : Sheet) :
    R (p a r i) (l (leftLabel c a r) i) = true ∧
    R (p a r i) (l (rightLabel c a r) i) = true := by
  have edges := hp a r i
  rw [hv a r, add_zero] at edges
  exact edges

theorem transport_link (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hv : SplitAt c v) {a b : Color} (hab : a ≠ b) (r : Rank3) (i : Sheet) :
    linked R (p a r i) (p b (transport a b r) i) := by
  refine ⟨distinct_colors h hs hc hl hp hab _ _ _ _, ?_⟩
  obtain ⟨xa, xb⟩ := split_incidents hp hv a r i
  obtain ⟨ya, yb⟩ := split_incidents hp hv b (transport a b r) i
  unfold leftLabel at xa ya
  unfold rightLabel at xb yb
  rcases transport_adjacent a b hab r with e | e | e | e
  · rw [e] at xa
    exact ⟨_, xa, ya⟩
  · rw [e] at xa
    exact ⟨_, xa, yb⟩
  · rw [e] at xb
    exact ⟨_, xb, ya⟩
  · rw [e] at xb
    exact ⟨_, xb, yb⟩

set_option maxHeartbeats 1000000 in
theorem three_steps : ∀ (a : Color) (r s : Rank3), r ≠ s →
    ∃ b d, a ≠ b ∧ b ≠ d ∧ a ≠ d ∧
    transport d a (transport b d (transport a b r)) = s := by
  decide +kernel

theorem rev_link {x y : Vertex35} (e : linked R x y) : linked R y x := by
  obtain ⟨hne, l, hx, hy⟩ := e
  exact ⟨hne.symm, l, hy, hx⟩

theorem same_sheet_forbidden (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hv : SplitAt c v) (a : Color) (r s : Rank3) (i : Sheet) :
    ¬ linked R (p a r i) (p a s i) := by
  intro he
  have hrs : r ≠ s := by
    intro eq
    subst s
    exact he.1 rfl
  obtain ⟨b, d, hab, hbd, had, eq⟩ := three_steps a r s hrs
  have e1 := transport_link h hs hc hl hp hv hab r i
  have e2 := transport_link h hs hc hl hp hv hbd (transport a b r) i
  have e3 := transport_link h hs hc hl hp hv had.symm (transport b d (transport a b r)) i
  rw [eq] at e3
  exact distinct_colors h hs hc hl hp hab.symm _ _ _ _
    (h.sq _ _ _ _ (distinct_colors h hs hc hl hp had _ _ _ _) e1 (rev_link e2) he e3)

theorem choose_mates (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hv : SplitAt c v) : ∃ f, Mated R p f := by
  have ex (a : Color) (r : Rank3) : ∃ s, linked R (p a r 0) (p a s 1) := by
    obtain ⟨y, ⟨hy, he⟩, _⟩ :=
      unique_mate h (coordinate_group h hs hc hl hp a r 0)
    rw [← coordinate_range h hs hc hl hp a] at hy
    obtain ⟨⟨s, i⟩, _, eq⟩ := mem_image.mp hy
    change p a s i = y at eq
    subst y
    rcases sheet_cases i with rfl | rfl
    · exact (same_sheet_forbidden h hs hc hl hp hv a r s 0 he).elim
    · exact ⟨s, he⟩
  choose f hf using ex
  exact ⟨f, hf⟩

theorem mate_injective (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hf : Mated R p f) (a : Color) : Function.Injective (f a) := by
  intro r s eq
  have mate := unique_mate h (coordinate_group h hs hc hl hp a (f a s) 1)
  have hr := hf a r
  rw [eq] at hr
  have same : p a r 0 = p a s 0 :=
    mate.unique ⟨coordinate_group h hs hc hl hp a r 0, rev_link hr⟩
      ⟨coordinate_group h hs hc hl hp a s 0, rev_link (hf a s)⟩
  have pairEq : ((r, 0) : Rank3 × Sheet) = (s, 0) :=
    coordinate_injective h hs hc hl hp a same
  exact congrArg Prod.fst pairEq

theorem no_commuting_square (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hv : SplitAt c v) (hf : Mated R p f) (a b : Color) (hab : a ≠ b) (r : Rank3) :
    f b (transport a b r) ≠ transport a b (f a r) := by
  intro he
  have front := transport_link h hs hc hl hp hv hab r 0
  have back := transport_link h hs hc hl hp hv hab (f a r) 1
  rw [← he] at back
  have nb := hf b (transport a b r)
  have na := hf a r
  exact distinct_colors h hs hc hl hp hab.symm _ _ _ _
    (h.sq _ _ _ _ (distinct_colors h hs hc hl hp hab _ _ _ _)
      front (rev_link nb) na (rev_link back))

theorem classify_split (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hv : SplitAt c v) :
    ∃ (sign : Bool) (r : Color → Rank3),
      [r 0, r 1, r 2, r 3, r 4] ∈ assignments sign ∧
      ∀ a x, linked R (p a x 0) (p a (act sign (r a) x) 1) := by
  obtain ⟨f, hf⟩ := choose_mates h hs hc hl hp hv
  obtain ⟨sign, r, shape, hlist⟩ :=
    Cage70.PetersenMates.classify f (mate_injective h hs hc hl hp hf)
      (no_commuting_square h hs hc hl hp hv hf)
  refine ⟨sign, r, hlist, ?_⟩
  intro a x
  rw [← shape a x]
  exact hf a x

end Cage70.Petersen

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall Cage70.PetersenMates

abbrev EdgeBits := Color → Rank3 → Sheet

def chartBits (c : Chart) (v : VoltageMap) : EdgeBits :=
  fun a r => v (leftLabel c a r) (rightLabel c a r)

def transit (w : EdgeBits) (a b : Color) (r : Rank3) : Sheet :=
  let s := transport a b r
  if firstPair a r = firstPair b s then 0
  else if firstPair a r = secondPair b s then w b s
  else if secondPair a r = firstPair b s then w a r
  else w a r + w b s

def route (w : EdgeBits) (a b d : Color) (r : Rank3) : Sheet :=
  transit w a b r + transit w b d (transport a b r) +
  transit w d a (transport b d (transport a b r))

def Landing (a b d : Color) (r s : Rank3) : Prop :=
  a ≠ b ∧ b ≠ d ∧ a ≠ d ∧ transport d a (transport b d (transport a b r)) = s

def MeetsMate (R : Matrix35) (p : LiftMap) (a : Color) (r s : Rank3) : Prop :=
  ∃ i j, linked R (p a r i) (p a s j)

def Coherent (w : EdgeBits) (a : Color) (r s : Rank3) : Prop :=
  ∀ b d u t, Landing a b d r s → Landing a u t r s →
    route w a b d r = route w a u t r

variable {R : Matrix35} {S : GroupLabel} {l : SectionMap} {v : VoltageMap}
    {c : Chart} {p : LiftMap} {a b d : Color} {r s : Rank3}

theorem add_twice : ∀ i j : Sheet, i + j + j = i := by decide

theorem transit_link (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hab : a ≠ b) (r : Rank3) (i : Sheet) :
    linked R (p a r i) (p b (transport a b r) (i + transit (chartBits c v) a b r)) := by
  refine ⟨distinct_colors h hs hc hl hp hab _ _ _ _, ?_⟩
  let s := transport a b r
  let j := i + transit (chartBits c v) a b r
  change ∃ z, R (p a r i) z = true ∧ R (p b s j) z = true
  have hj : j = i + (if firstPair a r = firstPair b s then 0
      else if firstPair a r = secondPair b s then chartBits c v b s
      else if secondPair a r = firstPair b s then chartBits c v a r
      else chartBits c v a r + chartBits c v b s) := rfl
  have x := hp a r i
  have y := hp b s j
  change R (p a r i) (l (leftLabel c a r) i) = true ∧
    R (p a r i) (l (rightLabel c a r) (i + chartBits c v a r)) = true at x
  change R (p b s j) (l (leftLabel c b s) j) = true ∧
    R (p b s j) (l (rightLabel c b s) (j + chartBits c v b s)) = true at y
  obtain ⟨xa, xb⟩ := x
  obtain ⟨ya, yb⟩ := y
  unfold leftLabel at xa ya
  unfold rightLabel at xb yb
  by_cases e1 : firstPair a r = firstPair b s
  · have eq : i = j := by
      rw [hj, if_pos e1, add_zero]
    rw [e1] at xa
    exact ⟨_, xa, by rw [eq]; exact ya⟩
  by_cases e2 : firstPair a r = secondPair b s
  · have eq : i = j + chartBits c v b s := by
      rw [hj, if_neg e1, if_pos e2, add_twice]
    rw [e2] at xa
    exact ⟨_, xa, by rw [eq]; exact yb⟩
  by_cases e3 : secondPair a r = firstPair b s
  · have eq : i + chartBits c v a r = j := by
      rw [hj, if_neg e1, if_neg e2, if_pos e3]
    rw [e3] at xb
    exact ⟨_, xb, by rw [eq]; exact ya⟩
  have e4 : secondPair a r = secondPair b s :=
    (((transport_adjacent a b hab r).resolve_left e1).resolve_left e2).resolve_left e3
  have eq : i + chartBits c v a r = j + chartBits c v b s := by
    rw [hj, if_neg e1, if_neg e2, if_neg e3, ← add_assoc, add_twice]
  rw [e4] at xb
  exact ⟨_, xb, by rw [eq]; exact yb⟩

theorem route_excluded (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (land : Landing a b d r s) (i : Sheet) :
    ¬ linked R (p a r i) (p a s (i + route (chartBits c v) a b d r)) := by
  intro he
  obtain ⟨hab, hbd, had, hfinal⟩ := land
  let w := chartBits c v
  let x := transport a b r
  let y := transport b d x
  let j := i + transit w a b r
  let k := j + transit w b d x
  have e1 := transit_link h hs hc hl hp hab r i
  have e2 := transit_link h hs hc hl hp hbd x j
  have e3 := transit_link h hs hc hl hp had.symm y k
  have stop : transport d a y = s := hfinal
  have shift : k + transit w d a y = i + route w a b d r := by
    dsimp only [k, j, route, y, x]
    simp only [add_assoc]
  change linked R (p d y k) (p a (transport d a y) (k + transit w d a y)) at e3
  rw [stop, shift] at e3
  exact distinct_colors h hs hc hl hp hab.symm _ _ _ _
    (h.sq _ _ _ _ (distinct_colors h hs hc hl hp had _ _ _ _) e1 (rev_link e2) he e3)

theorem mate_coherent (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hm : MeetsMate R p a r s) : Coherent (chartBits c v) a r s := by
  obtain ⟨i, j, he⟩ := hm
  have miss (b d : Color) (ht : Landing a b d r s) :
      j ≠ i + route (chartBits c v) a b d r := by
    intro eq
    apply route_excluded h hs hc hl hp ht i
    rw [← eq]
    exact he
  have aux : ∀ i j x y : Sheet, j ≠ i + x → j ≠ i + y → x = y := by decide
  intro b d u t one two
  exact aux i j _ _ (miss b d one) (miss u t two)

def ForcedTwin (w : EdgeBits) (a : Color) (r : Rank3) : Prop :=
  ∀ s, r ≠ s → ¬ Coherent w a r s

theorem forced_mate (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (forced : ForcedTwin (chartBits c v) a r) (i : Sheet) :
    linked R (p a r i) (p a r (i + 1)) := by
  obtain ⟨y, ⟨hy, he⟩, _⟩ := unique_mate h (coordinate_group h hs hc hl hp a r i)
  rw [← coordinate_range h hs hc hl hp a] at hy
  obtain ⟨⟨s, j⟩, _, eq⟩ := mem_image.mp hy
  change p a s j = y at eq
  subst y
  have hrs : r = s := by
    by_contra ne
    exact forced s ne (mate_coherent h hs hc hl hp ⟨i, j, he⟩)
  subst s
  have ne : i ≠ j := by
    intro eq
    subst j
    exact he.1 rfl
  have aux : ∀ i j : Sheet, i ≠ j → j = i + 1 := by decide
  rw [← aux i j ne]
  exact he

theorem no_adjacent_forced (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hab : a ≠ b) (x : ForcedTwin (chartBits c v) a r)
    (y : ForcedTwin (chartBits c v) b (transport a b r)) : False := by
  have front := transit_link h hs hc hl hp hab r 0
  have back := transit_link h hs hc hl hp hab r 1
  rw [zero_add] at front
  rw [add_comm (1 : Sheet)] at back
  have mate1 := forced_mate h hs hc hl hp x 0
  rw [zero_add] at mate1
  have mate2 := forced_mate h hs hc hl hp y (transit (chartBits c v) a b r)
  exact distinct_colors h hs hc hl hp hab.symm _ _ _ _
    (h.sq _ _ _ _ (distinct_colors h hs hc hl hp hab _ _ _ _)
      front (rev_link mate2) mate1 (rev_link back))

end Cage70.Petersen

/-! Choose sheet origins on a spanning tree. Six shift bits remain.
To rule out different ranks as mates, it suffices to exhibit a forbidden
length-three transport. The next finite test covers the six bits using
seven pairs of adjacent edges. -/
namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall Cage70.PetersenMates

def TreeZero (w : EdgeBits) : Prop :=
  w 0 0 = 0 ∧ w 0 1 = 0 ∧ w 0 2 = 0 ∧
  w 1 0 = 0 ∧ w 1 1 = 0 ∧ w 1 2 = 0 ∧
  w 2 0 = 0 ∧ w 3 0 = 0 ∧ w 4 0 = 0

def potential (w : EdgeBits) (P : Finset Color) : Sheet :=
  if P = {3,4} then w 2 0 else
  if P = {2,4} then w 3 0 else
  if P = {2,3} then w 4 0 else
  if P = {1,2} then w 0 0 + w 2 0 else
  if P = {1,3} then w 0 1 + w 3 0 else
  if P = {1,4} then w 0 2 + w 4 0 else
  if P = {0,2} then w 1 0 + w 2 0 else
  if P = {0,4} then w 1 1 + w 4 0 else
  if P = {0,3} then w 1 2 + w 3 0 else
  0

def normalize (w : EdgeBits) : EdgeBits :=
  fun a r => w a r + potential w (firstPair a r) + potential w (secondPair a r)

theorem normalize_tree (w : EdgeBits) : TreeZero (normalize w) := by
  have one : ∀ x y : Sheet, x + (x + y) + y = 0 := by decide
  have two : ∀ x : Sheet, x + 0 + x = 0 := by decide
  exact ⟨one (w 0 0) (w 2 0), one (w 0 1) (w 3 0), one (w 0 2) (w 4 0),
    one (w 1 0) (w 2 0), one (w 1 1) (w 4 0), one (w 1 2) (w 3 0),
    two (w 2 0), two (w 3 0), two (w 4 0)⟩

def pull (c : Chart) (P : GroupLabel) : Finset Color :=
  univ.filter (fun a => c a ∈ P)

theorem pull_map (c : Chart) (P : Finset Color) : pull c (P.map c) = P := by
  ext i
  simp [pull]

variable {R : Matrix35} {S : GroupLabel} {l : SectionMap} {v : VoltageMap}

theorem normalized_sections (c : Chart) (hl : Sections R S l) (hv : Voltages R S l v) :
    ∃ l' v', Sections R S l' ∧ Voltages R S l' v' ∧ TreeZero (chartBits c v') := by
  let t := fun P : GroupLabel => potential (chartBits c v) (pull c P)
  let l' : SectionMap := fun P i => l P (i + t P)
  let v' : VoltageMap := fun P Q => v P Q + t P + t Q
  refine ⟨l', v', ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨hinj, hrange⟩ := hl P hP
    refine ⟨fun _ _ he => add_right_cancel (hinj he), ?_⟩
    intro z
    rw [hrange]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i + t P, by simp only [l', add_twice]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i + t P, rfl⟩
  · have aux : ∀ i j x y z : Sheet, j + y = i + x + z ↔ j = i + (z + x + y) := by
      decide
    intro P Q ha i j
    exact (hv P Q ha (i + t P) (j + t Q)).trans (aux i j _ _ _)
  · have eq : chartBits c v' = normalize (chartBits c v) := by
      funext a r
      simp only [chartBits, v', t, leftLabel, rightLabel, pull_map, normalize]
    rw [eq]
    exact normalize_tree _

end Cage70.Petersen

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall Cage70.PetersenMates


abbrev sameFour (a b c d : Sheet) : Prop := a = b ∧ a = c ∧ a = d

abbrev open0 (w : EdgeBits) : Prop :=
  sameFour (route w 0 1 4 0) (route w 0 2 3 0) (route w 0 3 2 0) (route w 0 4 1 0) ∨
  sameFour (route w 0 1 3 0) (route w 0 2 4 0) (route w 0 3 1 0) (route w 0 4 2 0)

local instance decOpen0 (w : EdgeBits) : Decidable (open0 w) := by
  unfold open0 sameFour
  infer_instance

theorem blocked0 (w : EdgeBits) (hn : ¬ open0 w) : ForcedTwin w 0 0 := by
  intro s ne hc
  fin_cases s
  · exact ne rfl
  · apply hn
    left
    exact ⟨hc 1 4 2 3 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 1 4 3 2 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 1 4 4 1 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · apply hn
    right
    exact ⟨hc 1 3 2 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 1 3 3 1 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 1 3 4 2 (by unfold Landing; decide) (by unfold Landing; decide)⟩

abbrev open3 (w : EdgeBits) : Prop :=
  sameFour (route w 1 0 3 0) (route w 1 2 4 0) (route w 1 3 0 0) (route w 1 4 2 0) ∨
  sameFour (route w 1 0 4 0) (route w 1 2 3 0) (route w 1 3 2 0) (route w 1 4 0 0)

local instance decOpen3 (w : EdgeBits) : Decidable (open3 w) := by
  unfold open3 sameFour
  infer_instance

theorem blocked3 (w : EdgeBits) (hn : ¬ open3 w) : ForcedTwin w 1 0 := by
  intro s ne hc
  fin_cases s
  · exact ne rfl
  · apply hn
    left
    exact ⟨hc 0 3 2 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 3 3 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 3 4 2 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · apply hn
    right
    exact ⟨hc 0 4 2 3 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 3 2 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 4 0 (by unfold Landing; decide) (by unfold Landing; decide)⟩

abbrev open7 (w : EdgeBits) : Prop :=
  sameFour (route w 2 0 4 1) (route w 2 1 3 1) (route w 2 3 1 1) (route w 2 4 0 1) ∨
  sameFour (route w 2 0 1 1) (route w 2 1 0 1) (route w 2 3 4 1) (route w 2 4 3 1)

local instance decOpen7 (w : EdgeBits) : Decidable (open7 w) := by
  unfold open7 sameFour
  infer_instance

theorem blocked7 (w : EdgeBits) (hn : ¬ open7 w) : ForcedTwin w 2 1 := by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 0 4 1 3 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 3 1 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 4 0 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · exact ne rfl
  · apply hn
    right
    exact ⟨hc 0 1 1 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 3 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 4 3 (by unfold Landing; decide) (by unfold Landing; decide)⟩

abbrev open11 (w : EdgeBits) : Prop :=
  sameFour (route w 3 0 4 2) (route w 3 1 2 2) (route w 3 2 1 2) (route w 3 4 0 2) ∨
  sameFour (route w 3 0 1 2) (route w 3 1 0 2) (route w 3 2 4 2) (route w 3 4 2 2)

local instance decOpen11 (w : EdgeBits) : Decidable (open11 w) := by
  unfold open11 sameFour
  infer_instance

theorem blocked11 (w : EdgeBits) (hn : ¬ open11 w) : ForcedTwin w 3 2 := by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 0 4 1 2 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 2 1 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 4 0 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · apply hn
    right
    exact ⟨hc 0 1 1 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 2 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 4 2 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · exact ne rfl

abbrev open8 (w : EdgeBits) : Prop :=
  sameFour (route w 2 0 3 2) (route w 2 1 4 2) (route w 2 3 0 2) (route w 2 4 1 2) ∨
  sameFour (route w 2 0 1 2) (route w 2 1 0 2) (route w 2 3 4 2) (route w 2 4 3 2)

local instance decOpen8 (w : EdgeBits) : Decidable (open8 w) := by
  unfold open8 sameFour
  infer_instance

theorem blocked8 (w : EdgeBits) (hn : ¬ open8 w) : ForcedTwin w 2 2 := by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 0 3 1 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 3 3 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 3 4 1 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · apply hn
    right
    exact ⟨hc 0 1 1 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 3 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 4 3 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · exact ne rfl

abbrev open10 (w : EdgeBits) : Prop :=
  sameFour (route w 3 0 2 1) (route w 3 1 4 1) (route w 3 2 0 1) (route w 3 4 1 1) ∨
  sameFour (route w 3 0 1 1) (route w 3 1 0 1) (route w 3 2 4 1) (route w 3 4 2 1)

local instance decOpen10 (w : EdgeBits) : Decidable (open10 w) := by
  unfold open10 sameFour
  infer_instance

theorem blocked10 (w : EdgeBits) (hn : ¬ open10 w) : ForcedTwin w 3 1 := by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 0 2 1 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 2 2 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 2 4 1 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · exact ne rfl
  · apply hn
    right
    exact ⟨hc 0 1 1 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 2 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 4 2 (by unfold Landing; decide) (by unfold Landing; decide)⟩

abbrev open1 (w : EdgeBits) : Prop :=
  sameFour (route w 0 1 4 1) (route w 0 2 3 1) (route w 0 3 2 1) (route w 0 4 1 1) ∨
  sameFour (route w 0 1 2 1) (route w 0 2 1 1) (route w 0 3 4 1) (route w 0 4 3 1)

local instance decOpen1 (w : EdgeBits) : Decidable (open1 w) := by
  unfold open1 sameFour
  infer_instance

theorem blocked1 (w : EdgeBits) (hn : ¬ open1 w) : ForcedTwin w 0 1 := by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 1 4 2 3 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 1 4 3 2 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 1 4 4 1 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · exact ne rfl
  · apply hn
    right
    exact ⟨hc 1 2 2 1 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 1 2 3 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 1 2 4 3 (by unfold Landing; decide) (by unfold Landing; decide)⟩

abbrev open9 (w : EdgeBits) : Prop :=
  sameFour (route w 3 0 2 0) (route w 3 1 4 0) (route w 3 2 0 0) (route w 3 4 1 0) ∨
  sameFour (route w 3 0 4 0) (route w 3 1 2 0) (route w 3 2 1 0) (route w 3 4 0 0)

local instance decOpen9 (w : EdgeBits) : Decidable (open9 w) := by
  unfold open9 sameFour
  infer_instance

theorem blocked9 (w : EdgeBits) (hn : ¬ open9 w) : ForcedTwin w 3 0 := by
  intro s ne hc
  fin_cases s
  · exact ne rfl
  · apply hn
    left
    exact ⟨hc 0 2 1 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 2 2 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 2 4 1 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · apply hn
    right
    exact ⟨hc 0 4 1 2 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 2 1 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 4 0 (by unfold Landing; decide) (by unfold Landing; decide)⟩

abbrev open13 (w : EdgeBits) : Prop :=
  sameFour (route w 4 0 3 1) (route w 4 1 2 1) (route w 4 2 1 1) (route w 4 3 0 1) ∨
  sameFour (route w 4 0 1 1) (route w 4 1 0 1) (route w 4 2 3 1) (route w 4 3 2 1)

local instance decOpen13 (w : EdgeBits) : Decidable (open13 w) := by
  unfold open13 sameFour
  infer_instance

theorem blocked13 (w : EdgeBits) (hn : ¬ open13 w) : ForcedTwin w 4 1 := by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 0 3 1 2 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 3 2 1 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 3 3 0 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · exact ne rfl
  · apply hn
    right
    exact ⟨hc 0 1 1 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 2 3 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 3 2 (by unfold Landing; decide) (by unfold Landing; decide)⟩

abbrev open14 (w : EdgeBits) : Prop :=
  sameFour (route w 4 0 2 2) (route w 4 1 3 2) (route w 4 2 0 2) (route w 4 3 1 2) ∨
  sameFour (route w 4 0 1 2) (route w 4 1 0 2) (route w 4 2 3 2) (route w 4 3 2 2)

local instance decOpen14 (w : EdgeBits) : Decidable (open14 w) := by
  unfold open14 sameFour
  infer_instance

theorem blocked14 (w : EdgeBits) (hn : ¬ open14 w) : ForcedTwin w 4 2 := by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 0 2 1 3 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 2 2 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 2 3 1 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · apply hn
    right
    exact ⟨hc 0 1 1 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 2 3 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 3 2 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · exact ne rfl

abbrev open6 (w : EdgeBits) : Prop :=
  sameFour (route w 2 0 4 0) (route w 2 1 3 0) (route w 2 3 1 0) (route w 2 4 0 0) ∨
  sameFour (route w 2 0 3 0) (route w 2 1 4 0) (route w 2 3 0 0) (route w 2 4 1 0)

local instance decOpen6 (w : EdgeBits) : Decidable (open6 w) := by
  unfold open6 sameFour
  infer_instance

theorem blocked6 (w : EdgeBits) (hn : ¬ open6 w) : ForcedTwin w 2 0 := by
  intro s ne hc
  fin_cases s
  · exact ne rfl
  · apply hn
    left
    exact ⟨hc 0 4 1 3 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 3 1 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 4 0 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · apply hn
    right
    exact ⟨hc 0 3 1 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 3 3 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 3 4 1 (by unfold Landing; decide) (by unfold Landing; decide)⟩

abbrev tests (w : EdgeBits) : Prop :=
  (open0 w ∨ open3 w) ∧
  (open7 w ∨ open11 w) ∧
  (open8 w ∨ open10 w) ∧
  (open1 w ∨ open9 w) ∧
  (open8 w ∨ open13 w) ∧
  (open7 w ∨ open14 w) ∧
  (open6 w ∨ open9 w)

local instance decTests (w : EdgeBits) : Decidable (tests w) := by
  unfold tests
  infer_instance

def signature (a b c d e f : Sheet) : EdgeBits :=
  ![![0,0,0], ![0,0,0], ![0,a,b], ![0,c,d], ![0,e,f]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem six_bits : ∀ a b c d e f : Sheet, tests (signature a b c d e f) →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  decide +kernel

theorem zero_of_tests (w : EdgeBits) (hz : TreeZero w) (ht : tests w) :
    ∀ a r, w a r = 0 := by
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z9, z12⟩ := hz
  have eq : w = signature (w 2 1) (w 2 2) (w 3 1) (w 3 2) (w 4 1) (w 4 2) := by
    funext a r
    fin_cases a <;> fin_cases r
    · exact z0
    · exact z1
    · exact z2
    · exact z3
    · exact z4
    · exact z5
    · exact z6
    · rfl
    · rfl
    · exact z9
    · rfl
    · rfl
    · exact z12
    · rfl
    · rfl
  rw [eq] at ht
  obtain ⟨z7, z8, z10, z11, z13, z14⟩ := six_bits _ _ _ _ _ _ ht
  intro a r
  fin_cases a <;> fin_cases r
  · exact z0
  · exact z1
  · exact z2
  · exact z3
  · exact z4
  · exact z5
  · exact z6
  · exact z7
  · exact z8
  · exact z9
  · exact z10
  · exact z11
  · exact z12
  · exact z13
  · exact z14

variable {R : Matrix35} {S : GroupLabel} {l : SectionMap} {v : VoltageMap}
    {c : Chart} {p : LiftMap}

theorem cover_tests (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p) :
    tests (chartBits c v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hn
    have he := not_or.mp hn
    exact no_adjacent_forced (a := 0) (b := 1) (r := 0) h hs hc hl hp (by decide)
      (blocked0 _ he.1) (blocked3 _ he.2)
  · by_contra hn
    have he := not_or.mp hn
    exact no_adjacent_forced (a := 2) (b := 3) (r := 1) h hs hc hl hp (by decide)
      (blocked7 _ he.1) (blocked11 _ he.2)
  · by_contra hn
    have he := not_or.mp hn
    exact no_adjacent_forced (a := 2) (b := 3) (r := 2) h hs hc hl hp (by decide)
      (blocked8 _ he.1) (blocked10 _ he.2)
  · by_contra hn
    have he := not_or.mp hn
    exact no_adjacent_forced (a := 0) (b := 3) (r := 1) h hs hc hl hp (by decide)
      (blocked1 _ he.1) (blocked9 _ he.2)
  · by_contra hn
    have he := not_or.mp hn
    exact no_adjacent_forced (a := 2) (b := 4) (r := 2) h hs hc hl hp (by decide)
      (blocked8 _ he.1) (blocked13 _ he.2)
  · by_contra hn
    have he := not_or.mp hn
    exact no_adjacent_forced (a := 2) (b := 4) (r := 1) h hs hc hl hp (by decide)
      (blocked7 _ he.1) (blocked14 _ he.2)
  · by_contra hn
    have he := not_or.mp hn
    exact no_adjacent_forced (a := 2) (b := 3) (r := 0) h hs hc hl hp (by decide)
      (blocked6 _ he.1) (blocked9 _ he.2)

theorem split_cover (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) :
    ∃ l v p, Sections R S l ∧ Coordinates R c l v p ∧ SplitAt c v := by
  obtain ⟨l, hl⟩ := choose_sections h hs
  obtain ⟨v, hv⟩ := choose_voltages h hs hl
  obtain ⟨m, u, hm, hu, hz⟩ := normalized_sections c hl hv
  obtain ⟨p, hp⟩ := choose_coordinates h hc hu
  exact ⟨m, u, p, hm, hp, zero_of_tests _ hz (cover_tests h hs hc hm hp)⟩

end Cage70.Petersen

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall Cage70.PetersenMates

abbrev PointCode := Color ⊕ (Color × Rank3 × Sheet)
abbrev LineCode := (Fin 10 × Sheet) ⊕ (Color × Rank3)
abbrev StarMap := Color → Rank3 → Vertex35
abbrev RankMap := Color → Rank3 → Rank3

def pairCode : Fin 10 → Finset Color :=
  ![{0,1}, {0,2}, {0,3}, {0,4}, {1,2}, {1,3}, {1,4}, {2,3}, {2,4}, {3,4}]

theorem pairCode_card : ∀ k, (pairCode k).card = 2 := by decide +kernel

theorem pairCode_inj : ∀ k m, pairCode k = pairCode m → k = m := by decide +kernel

def decodePoint (c : Chart) (p : LiftMap) : PointCode → Vertex35
  | .inl a => c a
  | .inr (a, r, i) => p a r i

def decodeLine (c : Chart) (l : SectionMap) (z : StarMap) : LineCode → Vertex35
  | .inl (k, i) => l ((pairCode k).map c) i
  | .inr (a, r) => z a r

def Stars (R : Matrix35) (c : Chart) (p : LiftMap) (f : RankMap) (z : StarMap) : Prop :=
  ∀ a r, R (c a) (z a r) = true ∧ R (p a r 0) (z a r) = true ∧
    R (p a (f a r) 1) (z a r) = true

variable {R : Matrix35} {S : GroupLabel} {l : SectionMap} {v : VoltageMap}
    {c : Chart} {p : LiftMap} {f : RankMap} {z : StarMap}

theorem decodePoint_inj (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p) :
    Function.Injective (decodePoint c p) := by
  have diff (a b : Color) (r : Rank3) (i : Sheet) : c a ≠ p b r i := by
    intro eq
    exact group_not_center hs (chart_mem hc b) (coordinate_group h hs hc hl hp b r i)
      (eq ▸ chart_mem hc a)
  rintro (a | ⟨a, r, i⟩) (b | ⟨b, s, j⟩) eq
  · exact congrArg Sum.inl (c.injective eq)
  · exact (diff _ _ _ _ eq).elim
  · exact (diff _ _ _ _ eq.symm).elim
  · have ab : a = b := by
      by_contra ne
      exact distinct_colors h hs hc hl hp ne r s i j eq
    subst b
    have e : (r, i) = (s, j) := coordinate_injective h hs hc hl hp a
      (a₁ := (r, i)) (a₂ := (s, j)) eq
    cases e
    rfl

theorem choose_stars (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hf : Mated R p f) : ∃ z, Stars R c p f z := by
  have ex (a : Color) (r : Rank3) : ∃ w, R (c a) w = true ∧
      R (p a r 0) w = true ∧ R (p a (f a r) 1) w = true := by
    obtain ⟨hx, u, hcu, hxu⟩ := (mem_filter.mp (coordinate_group h hs hc hl hp a r 0)).2
    obtain ⟨hy, t, hct, hyt⟩ := (mem_filter.mp (coordinate_group h hs hc hl hp a (f a r) 1)).2
    obtain ⟨ne, w, hxw, hyw⟩ := hf a r
    have eq : w = t := by
      by_contra neq
      exact h.no_6cycle ne hx.symm hy.symm neq hxw hyw hyt hct hcu hxu
    exact ⟨w, eq.symm ▸ hct, hxw, hyw⟩
  choose z hz using ex
  exact ⟨z, hz⟩

theorem star_inj (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hv : SplitAt c v) (hz : Stars R c p f z)
    {a b : Color} {r s : Rank3} (he : z a r = z b s) : (a, r) = (b, s) := by
  have ab : a = b := by
    by_contra ne
    have e1 : z a r ∈ pencil R (c a) := mem_filter.mpr ⟨mem_univ _, (hz a r).1⟩
    have e2 : z b s ∈ pencil R (c b) := mem_filter.mpr ⟨mem_univ _, (hz b s).1⟩
    rw [he] at e1
    exact Finset.disjoint_left.mp (center_pencils_disjoint hs (chart_mem hc a)
      (chart_mem hc b) (c.injective.ne ne)) e1 e2
  subst b
  have rs : r = s := by
    by_contra ne
    have neq : p a r 0 ≠ p a s 0 := by
      intro eq
      have pair : (r, (0 : Sheet)) = (s, (0 : Sheet)) :=
        coordinate_injective h hs hc hl hp a (a₁ := (r, 0)) (a₂ := (s, 0)) eq
      exact ne (congrArg Prod.fst pair)
    apply same_sheet_forbidden h hs hc hl hp hv a r s 0
    exact ⟨neq, z a r, (hz a r).2.1, by rw [he]; exact (hz a s).2.1⟩
  rw [rs]

theorem decodeLine_inj (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p)
    (hv : SplitAt c v) (hz : Stars R c p f z) :
    Function.Injective (decodeLine c l z) := by
  have ok (k : Fin 10) : IsLabel S ((pairCode k).map c) :=
    ⟨chart_sub hc _, by rw [card_map, pairCode_card]⟩
  have diff (k : Fin 10) (i : Sheet) (a : Color) (r : Rank3) :
      l ((pairCode k).map c) i ≠ z a r := by
    intro eq
    exact transversal_not_center (chart_mem hc a) (section_transversal hl (ok k) i)
      (by rw [eq]; exact (hz a r).1)
  rintro (⟨k, i⟩ | ⟨a, r⟩) (⟨m, j⟩ | ⟨b, s⟩) eq
  · change l ((pairCode k).map c) i = l ((pairCode m).map c) j at eq
    have lab := section_label hl (ok k) i
    rw [eq, section_label hl (ok m) j] at lab
    have km := pairCode_inj m k (chart_inj lab)
    subst m
    have ij := (hl _ (ok k)).1 eq
    rw [ij]
  · exact (diff _ _ _ _ eq).elim
  · exact (diff _ _ _ _ eq.symm).elim
  · exact congrArg Sum.inr (star_inj (a := a) (b := b) (r := r) (s := s) h hs hc hl hp hv hz eq)

def codeInc (f : RankMap) : PointCode → LineCode → Bool
  | .inl _, .inl _ => false
  | .inl a, .inr (b, _) => decide (a = b)
  | .inr (a, r, i), .inl (k, j) =>
    decide (i = j ∧ (pairCode k = firstPair a r ∨ pairCode k = secondPair a r))
  | .inr (a, r, i), .inr (b, s) =>
    decide (a = b ∧ ((r = s ∧ i = 0) ∨ (r = f b s ∧ i = 1)))

theorem code_sound (hp : Coordinates R c l v p) (hv : SplitAt c v)
    (hz : Stars R c p f z) (x : PointCode) (y : LineCode)
    (he : codeInc f x y = true) : R (decodePoint c p x) (decodeLine c l z y) = true := by
  rcases x with a | ⟨a, r, i⟩ <;> rcases y with ⟨k, j⟩ | ⟨b, s⟩
  · exact Bool.false_ne_true he |>.elim
  · have eq : a = b := of_decide_eq_true he
    subst b
    exact (hz a s).1
  · have eq : i = j ∧ (pairCode k = firstPair a r ∨ pairCode k = secondPair a r) :=
      of_decide_eq_true he
    change R (p a r i) (l ((pairCode k).map c) j) = true
    rcases eq with ⟨rfl, e | e⟩
    · rw [e]
      exact (split_incidents hp hv a r i).1
    · rw [e]
      exact (split_incidents hp hv a r i).2
  · have eq : a = b ∧ ((r = s ∧ i = 0) ∨ (r = f b s ∧ i = 1)) := of_decide_eq_true he
    rcases eq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hz a r).2.1
    · exact (hz a s).2.2

end Cage70.Petersen

/-! Each of the eighteen surviving systems comes with a map from a canonical
model. Check injectivity on points and lines, and all three incidences in
each row. This gives relabeling by permutations of the two sets of 35. -/
namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall Cage70.PetersenMates


def canonicalB : Fin 3 → Vector Vertex35 35 :=
  ![#v[3,0,13,17,22,23,5,15,1,10,29,33,2,28,32,16,14,8,31,4,30,26,24,34,12,20,25,11,27,6,7,9,18,19,21],
    #v[6,10,1,0,22,26,27,23,7,20,16,12,32,28,2,3,25,24,17,4,14,29,34,13,5,21,19,15,8,30,18,9,33,31,11],
    #v[6,8,1,17,0,23,29,15,34,10,16,2,24,22,13,11,3,28,26,4,25,30,21,33,9,5,32,31,27,7,18,19,12,20,14]]

def canonicalC : Fin 3 → Vector Vertex35 35 :=
  ![#v[5,10,0,16,3,25,27,1,26,24,19,2,30,34,13,11,29,12,17,28,4,22,32,15,23,14,33,9,8,21,6,20,7,18,31],
    #v[1,7,12,17,0,6,30,29,19,10,34,15,24,2,25,23,3,8,31,33,4,22,28,5,20,26,11,9,27,32,14,21,16,13,18],
    #v[1,10,13,0,21,6,27,8,28,31,20,25,2,33,19,3,14,24,17,7,4,9,32,15,23,34,5,11,22,12,29,26,16,18,30]]

abbrev ModelTest (f : RankMap) (t : Fin 3)
    (P : Vector PointCode 35) (L : Vector LineCode 35) : Prop :=
  (∀ x y, P.get x = P.get y → x = y) ∧
  (∀ x y, L.get x = L.get y → x = y) ∧
  ∀ x, codeInc f (P.get x) (L.get x) = true ∧
    codeInc f (P.get x) (L.get ((canonicalB t).get x)) = true ∧
    codeInc f (P.get x) (L.get ((canonicalC t).get x)) = true

def Present (f : RankMap) : Prop :=
  ∃ t P L, ModelTest f t P L

def applyRanks (sign : Bool) (u : Color → Rank3) : RankMap :=
  fun a x => act sign (u a) x

private abbrev pcCenter (a : Color) : PointCode := .inl a
private abbrev pcLift (a : Color) (r : Rank3) (i : Sheet) : PointCode := .inr (a,r,i)
private abbrev lcCross (k : Fin 10) (i : Sheet) : LineCode := .inl (k,i)
private abbrev lcStar (a : Color) (r : Rank3) : LineCode := .inr (a,r)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem present_true_01101 : Present (applyRanks true ![0,1,1,0,1]) := by
  refine ⟨2,
    #v[pcLift 0 0 0, pcLift 1 0 0, pcLift 2 0 0, pcCenter 0, pcLift 0 0 1, pcLift 4 2 0, pcLift 3 1 0,
       pcLift 3 2 0, pcLift 4 1 0, pcCenter 1, pcLift 1 2 1, pcLift 4 0 0, pcLift 3 0 0, pcCenter 2,
       pcLift 2 2 1, pcLift 0 2 0, pcLift 0 1 1, pcLift 0 1 0, pcLift 0 2 1, pcLift 3 1 1, pcLift 4 2 1,
       pcLift 1 0 1, pcLift 2 0 1, pcLift 2 1 0, pcLift 1 2 0, pcCenter 4, pcLift 4 0 1, pcLift 1 1 0,
       pcLift 2 2 0, pcCenter 3, pcLift 3 2 1, pcLift 1 1 1, pcLift 3 0 1, pcLift 2 1 1, pcLift 4 1 1],
    #v[lcStar 0 0, lcCross 9 0, lcCross 0 0, lcStar 0 2, lcCross 4 1, lcStar 4 2, lcCross 4 0,
       lcStar 3 2, lcCross 1 0, lcStar 1 2, lcStar 1 0, lcCross 7 0, lcStar 3 0, lcStar 2 0,
       lcCross 5 1, lcCross 6 0, lcCross 8 1, lcStar 0 1, lcCross 6 1, lcCross 3 1, lcCross 2 1,
       lcCross 9 1, lcStar 2 2, lcCross 2 0, lcCross 8 0, lcStar 4 0, lcCross 7 1, lcCross 3 0,
       lcCross 5 0, lcStar 3 1, lcCross 1 1, lcStar 1 1, lcCross 0 1, lcStar 2 1, lcStar 4 1], ?_⟩
  unfold ModelTest
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem present_true_02220 : Present (applyRanks true ![0,2,2,2,0]) := by
  refine ⟨2,
    #v[pcLift 0 0 0, pcLift 1 0 0, pcLift 2 0 0, pcCenter 0, pcLift 0 0 1, pcLift 3 1 0, pcLift 4 2 0,
       pcLift 4 1 0, pcLift 3 2 0, pcCenter 1, pcLift 1 1 1, pcLift 3 0 0, pcLift 4 0 0, pcCenter 2,
       pcLift 2 1 1, pcLift 0 1 0, pcLift 0 2 1, pcLift 0 2 0, pcLift 0 1 1, pcLift 4 2 1, pcLift 3 1 1,
       pcLift 1 0 1, pcLift 2 0 1, pcLift 2 2 0, pcLift 1 1 0, pcCenter 3, pcLift 3 0 1, pcLift 1 2 0,
       pcLift 2 1 0, pcCenter 4, pcLift 4 1 1, pcLift 1 2 1, pcLift 4 0 1, pcLift 2 2 1, pcLift 3 2 1],
    #v[lcStar 0 0, lcCross 9 0, lcCross 0 0, lcStar 0 1, lcCross 4 1, lcStar 3 1, lcCross 4 0,
       lcStar 4 1, lcCross 1 0, lcStar 1 1, lcStar 1 0, lcCross 8 0, lcStar 4 0, lcStar 2 0,
       lcCross 6 1, lcCross 5 0, lcCross 7 1, lcStar 0 2, lcCross 5 1, lcCross 2 1, lcCross 3 1,
       lcCross 9 1, lcStar 2 1, lcCross 3 0, lcCross 7 0, lcStar 3 0, lcCross 8 1, lcCross 2 0,
       lcCross 6 0, lcStar 4 2, lcCross 1 1, lcStar 1 2, lcCross 0 1, lcStar 2 2, lcStar 3 2], ?_⟩
  unfold ModelTest
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem present_true_20202 : Present (applyRanks true ![2,0,2,0,2]) := by
  refine ⟨2,
    #v[pcLift 0 2 0, pcLift 1 1 0, pcLift 4 0 0, pcCenter 0, pcLift 0 2 1, pcLift 2 1 0, pcLift 3 2 0,
       pcLift 3 1 0, pcLift 2 2 0, pcCenter 1, pcLift 1 2 1, pcLift 2 0 0, pcLift 3 0 0, pcCenter 4,
       pcLift 4 1 1, pcLift 0 0 0, pcLift 0 1 1, pcLift 0 1 0, pcLift 0 0 1, pcLift 3 2 1, pcLift 2 1 1,
       pcLift 1 1 1, pcLift 4 0 1, pcLift 4 2 0, pcLift 1 2 0, pcCenter 2, pcLift 2 0 1, pcLift 1 0 0,
       pcLift 4 1 0, pcCenter 3, pcLift 3 1 1, pcLift 1 0 1, pcLift 3 0 1, pcLift 4 2 1, pcLift 2 2 1],
    #v[lcStar 0 2, lcCross 7 0, lcCross 0 0, lcStar 0 0, lcCross 6 1, lcStar 2 1, lcCross 6 0,
       lcStar 3 1, lcCross 3 0, lcStar 1 2, lcStar 1 1, lcCross 9 0, lcStar 3 0, lcStar 4 0,
       lcCross 5 1, lcCross 4 0, lcCross 8 1, lcStar 0 1, lcCross 4 1, lcCross 1 1, lcCross 2 1,
       lcCross 7 1, lcStar 4 1, lcCross 2 0, lcCross 8 0, lcStar 2 0, lcCross 9 1, lcCross 1 0,
       lcCross 5 0, lcStar 3 2, lcCross 3 1, lcStar 1 0, lcCross 0 1, lcStar 4 2, lcStar 2 2], ?_⟩
  unfold ModelTest
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem present_true_22011 : Present (applyRanks true ![2,2,0,1,1]) := by
  refine ⟨2,
    #v[pcLift 0 2 0, pcLift 1 1 0, pcLift 4 0 0, pcCenter 0, pcLift 0 2 1, pcLift 3 2 0, pcLift 2 1 0,
       pcLift 2 2 0, pcLift 3 1 0, pcCenter 1, pcLift 1 0 1, pcLift 3 0 0, pcLift 2 0 0, pcCenter 4,
       pcLift 4 2 1, pcLift 0 1 0, pcLift 0 0 1, pcLift 0 0 0, pcLift 0 1 1, pcLift 2 1 1, pcLift 3 2 1,
       pcLift 1 1 1, pcLift 4 0 1, pcLift 4 1 0, pcLift 1 0 0, pcCenter 3, pcLift 3 0 1, pcLift 1 2 0,
       pcLift 4 2 0, pcCenter 2, pcLift 2 2 1, pcLift 1 2 1, pcLift 2 0 1, pcLift 4 1 1, pcLift 3 1 1],
    #v[lcStar 0 2, lcCross 7 0, lcCross 0 0, lcStar 0 1, lcCross 6 1, lcStar 3 2, lcCross 6 0,
       lcStar 2 2, lcCross 3 0, lcStar 1 0, lcStar 1 1, lcCross 8 0, lcStar 2 0, lcStar 4 0,
       lcCross 4 1, lcCross 5 0, lcCross 9 1, lcStar 0 0, lcCross 5 1, lcCross 2 1, lcCross 1 1,
       lcCross 7 1, lcStar 4 2, lcCross 1 0, lcCross 9 0, lcStar 3 0, lcCross 8 1, lcCross 2 0,
       lcCross 4 0, lcStar 2 1, lcCross 3 1, lcStar 1 2, lcCross 0 1, lcStar 4 1, lcStar 3 1], ?_⟩
  unfold ModelTest
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem present_true_10110 : Present (applyRanks true ![1,0,1,1,0]) := by
  refine ⟨2,
    #v[pcLift 0 1 0, pcLift 1 2 0, pcLift 3 0 0, pcCenter 0, pcLift 0 1 1, pcLift 2 2 0, pcLift 4 1 0,
       pcLift 4 2 0, pcLift 2 1 0, pcCenter 1, pcLift 1 1 1, pcLift 2 0 0, pcLift 4 0 0, pcCenter 3,
       pcLift 3 2 1, pcLift 0 0 0, pcLift 0 2 1, pcLift 0 2 0, pcLift 0 0 1, pcLift 4 1 1, pcLift 2 2 1,
       pcLift 1 2 1, pcLift 3 0 1, pcLift 3 1 0, pcLift 1 1 0, pcCenter 2, pcLift 2 0 1, pcLift 1 0 0,
       pcLift 3 2 0, pcCenter 4, pcLift 4 2 1, pcLift 1 0 1, pcLift 4 0 1, pcLift 3 1 1, pcLift 2 1 1],
    #v[lcStar 0 1, lcCross 8 0, lcCross 0 0, lcStar 0 0, lcCross 5 1, lcStar 2 2, lcCross 5 0,
       lcStar 4 2, lcCross 2 0, lcStar 1 1, lcStar 1 2, lcCross 9 0, lcStar 4 0, lcStar 3 0,
       lcCross 6 1, lcCross 4 0, lcCross 7 1, lcStar 0 2, lcCross 4 1, lcCross 1 1, lcCross 3 1,
       lcCross 8 1, lcStar 3 2, lcCross 3 0, lcCross 7 0, lcStar 2 0, lcCross 9 1, lcCross 1 0,
       lcCross 6 0, lcStar 4 1, lcCross 2 1, lcStar 1 0, lcCross 0 1, lcStar 3 1, lcStar 2 1], ?_⟩
  unfold ModelTest
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem present_true_11022 : Present (applyRanks true ![1,1,0,2,2]) := by
  refine ⟨2,
    #v[pcLift 0 1 0, pcLift 1 2 0, pcLift 3 0 0, pcCenter 0, pcLift 0 1 1, pcLift 4 1 0, pcLift 2 2 0,
       pcLift 2 1 0, pcLift 4 2 0, pcCenter 1, pcLift 1 0 1, pcLift 4 0 0, pcLift 2 0 0, pcCenter 3,
       pcLift 3 1 1, pcLift 0 2 0, pcLift 0 0 1, pcLift 0 0 0, pcLift 0 2 1, pcLift 2 2 1, pcLift 4 1 1,
       pcLift 1 2 1, pcLift 3 0 1, pcLift 3 2 0, pcLift 1 0 0, pcCenter 4, pcLift 4 0 1, pcLift 1 1 0,
       pcLift 3 1 0, pcCenter 2, pcLift 2 1 1, pcLift 1 1 1, pcLift 2 0 1, pcLift 3 2 1, pcLift 4 2 1],
    #v[lcStar 0 1, lcCross 8 0, lcCross 0 0, lcStar 0 2, lcCross 5 1, lcStar 4 1, lcCross 5 0,
       lcStar 2 1, lcCross 2 0, lcStar 1 0, lcStar 1 2, lcCross 7 0, lcStar 2 0, lcStar 3 0,
       lcCross 4 1, lcCross 6 0, lcCross 9 1, lcStar 0 0, lcCross 6 1, lcCross 3 1, lcCross 1 1,
       lcCross 8 1, lcStar 3 1, lcCross 1 0, lcCross 9 0, lcStar 4 0, lcCross 7 1, lcCross 3 0,
       lcCross 4 0, lcStar 2 2, lcCross 2 1, lcStar 1 1, lcCross 0 1, lcStar 3 2, lcStar 4 2], ?_⟩
  unfold ModelTest
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem present_false_02222 : Present (applyRanks false ![0,2,2,2,2]) := by
  refine ⟨1,
    #v[pcLift 1 1 1, pcLift 2 2 1, pcLift 3 1 1, pcCenter 1, pcLift 1 2 0, pcLift 4 0 1, pcLift 0 2 1,
       pcLift 0 1 1, pcLift 4 1 1, pcCenter 2, pcLift 2 0 0, pcLift 4 2 1, pcLift 0 0 1, pcCenter 3,
       pcLift 3 2 0, pcLift 1 2 1, pcLift 1 0 0, pcLift 1 0 1, pcLift 1 1 0, pcLift 4 2 0, pcLift 2 1 0,
       pcLift 0 1 0, pcLift 3 0 0, pcLift 3 0 1, pcLift 2 0 1, pcLift 4 1 0, pcCenter 4, pcLift 2 1 1,
       pcLift 3 2 1, pcCenter 0, pcLift 0 2 0, pcLift 2 2 0, pcLift 0 0 0, pcLift 3 1 0, pcLift 4 0 0],
    #v[lcStar 1 2, lcCross 3 1, lcStar 3 2, lcStar 1 0, lcCross 2 0, lcCross 0 1, lcCross 7 1,
       lcCross 5 1, lcCross 1 1, lcStar 2 2, lcStar 2 0, lcStar 4 0, lcCross 4 1, lcStar 3 1,
       lcCross 6 0, lcCross 2 1, lcCross 9 0, lcStar 1 1, lcCross 7 0, lcStar 4 2, lcStar 2 1,
       lcCross 5 0, lcCross 8 0, lcCross 8 1, lcCross 9 1, lcCross 1 0, lcStar 4 1, lcCross 6 1,
       lcStar 3 0, lcStar 0 1, lcStar 0 2, lcCross 3 0, lcStar 0 0, lcCross 4 0, lcCross 0 0], ?_⟩
  unfold ModelTest
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem present_false_01111 : Present (applyRanks false ![0,1,1,1,1]) := by
  refine ⟨1,
    #v[pcLift 1 1 0, pcLift 2 2 0, pcLift 3 1 0, pcCenter 1, pcLift 1 2 1, pcLift 4 0 0, pcLift 0 2 0,
       pcLift 0 1 0, pcLift 4 1 0, pcCenter 2, pcLift 2 0 1, pcLift 4 2 0, pcLift 0 0 0, pcCenter 3,
       pcLift 3 2 1, pcLift 1 2 0, pcLift 1 0 1, pcLift 1 0 0, pcLift 1 1 1, pcLift 4 2 1, pcLift 2 1 1,
       pcLift 0 1 1, pcLift 3 0 1, pcLift 3 0 0, pcLift 2 0 0, pcLift 4 1 1, pcCenter 4, pcLift 2 1 0,
       pcLift 3 2 0, pcCenter 0, pcLift 0 2 1, pcLift 2 2 1, pcLift 0 0 1, pcLift 3 1 1, pcLift 4 0 1],
    #v[lcStar 1 1, lcCross 3 0, lcStar 3 1, lcStar 1 2, lcCross 2 1, lcCross 0 0, lcCross 7 0,
       lcCross 5 0, lcCross 1 0, lcStar 2 1, lcStar 2 2, lcStar 4 2, lcCross 4 0, lcStar 3 0,
       lcCross 6 1, lcCross 2 0, lcCross 9 1, lcStar 1 0, lcCross 7 1, lcStar 4 1, lcStar 2 0,
       lcCross 5 1, lcCross 8 1, lcCross 8 0, lcCross 9 0, lcCross 1 1, lcStar 4 0, lcCross 6 0,
       lcStar 3 2, lcStar 0 1, lcStar 0 2, lcCross 3 1, lcStar 0 0, lcCross 4 1, lcCross 0 1], ?_⟩
  unfold ModelTest
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem present_false_10111 : Present (applyRanks false ![1,0,1,1,1]) := by
  refine ⟨1,
    #v[pcLift 0 2 1, pcLift 2 1 1, pcLift 3 2 1, pcCenter 0, pcLift 0 1 0, pcLift 4 0 1, pcLift 1 1 1,
       pcLift 1 2 1, pcLift 4 2 1, pcCenter 2, pcLift 2 0 0, pcLift 4 1 1, pcLift 1 0 1, pcCenter 3,
       pcLift 3 1 0, pcLift 0 1 1, pcLift 0 0 0, pcLift 0 0 1, pcLift 0 2 0, pcLift 4 1 0, pcLift 2 2 0,
       pcLift 1 2 0, pcLift 3 0 0, pcLift 3 0 1, pcLift 2 0 1, pcLift 4 2 0, pcCenter 4, pcLift 2 2 1,
       pcLift 3 1 1, pcCenter 1, pcLift 1 1 0, pcLift 2 1 0, pcLift 1 0 0, pcLift 3 2 0, pcLift 4 0 0],
    #v[lcStar 0 1, lcCross 6 1, lcStar 3 1, lcStar 0 0, lcCross 5 0, lcCross 0 1, lcCross 7 1,
       lcCross 2 1, lcCross 4 1, lcStar 2 1, lcStar 2 0, lcStar 4 0, lcCross 1 1, lcStar 3 2,
       lcCross 3 0, lcCross 5 1, lcCross 9 0, lcStar 0 2, lcCross 7 0, lcStar 4 1, lcStar 2 2,
       lcCross 2 0, lcCross 8 0, lcCross 8 1, lcCross 9 1, lcCross 4 0, lcStar 4 2, lcCross 3 1,
       lcStar 3 0, lcStar 1 2, lcStar 1 1, lcCross 6 0, lcStar 1 0, lcCross 1 0, lcCross 0 0], ?_⟩
  unfold ModelTest
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem present_false_11011 : Present (applyRanks false ![1,1,0,1,1]) := by
  refine ⟨1,
    #v[pcLift 0 1 0, pcLift 1 2 0, pcLift 3 0 0, pcCenter 0, pcLift 0 2 1, pcLift 4 1 0, pcLift 2 2 0,
       pcLift 2 1 0, pcLift 4 2 0, pcCenter 1, pcLift 1 0 1, pcLift 4 0 0, pcLift 2 0 0, pcCenter 3,
       pcLift 3 1 1, pcLift 0 2 0, pcLift 0 0 1, pcLift 0 0 0, pcLift 0 1 1, pcLift 4 0 1, pcLift 1 1 1,
       pcLift 2 1 1, pcLift 3 2 1, pcLift 3 2 0, pcLift 1 0 0, pcLift 4 2 1, pcCenter 4, pcLift 1 1 0,
       pcLift 3 1 0, pcCenter 2, pcLift 2 2 1, pcLift 1 2 1, pcLift 2 0 1, pcLift 3 0 1, pcLift 4 1 1],
    #v[lcStar 0 1, lcCross 8 0, lcStar 3 0, lcStar 0 2, lcCross 7 1, lcCross 1 0, lcCross 5 0,
       lcCross 2 0, lcCross 4 0, lcStar 1 1, lcStar 1 2, lcStar 4 0, lcCross 0 0, lcStar 3 2,
       lcCross 3 1, lcCross 7 0, lcCross 9 1, lcStar 0 0, lcCross 5 1, lcStar 4 2, lcStar 1 0,
       lcCross 2 1, lcCross 6 1, lcCross 6 0, lcCross 9 0, lcCross 4 1, lcStar 4 1, lcCross 3 0,
       lcStar 3 1, lcStar 2 1, lcStar 2 2, lcCross 8 1, lcStar 2 0, lcCross 0 1, lcCross 1 1], ?_⟩
  unfold ModelTest
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem present_false_11101 : Present (applyRanks false ![1,1,1,0,1]) := by
  refine ⟨1,
    #v[pcLift 0 0 1, pcLift 1 0 1, pcLift 2 0 1, pcCenter 0, pcLift 0 2 0, pcLift 4 2 1, pcLift 3 1 1,
       pcLift 3 2 1, pcLift 4 1 1, pcCenter 1, pcLift 1 2 0, pcLift 4 0 1, pcLift 3 0 1, pcCenter 2,
       pcLift 2 2 0, pcLift 0 2 1, pcLift 0 1 0, pcLift 0 1 1, pcLift 0 0 0, pcLift 4 0 0, pcLift 1 1 0,
       pcLift 3 2 0, pcLift 2 1 0, pcLift 2 1 1, pcLift 1 2 1, pcLift 4 1 0, pcCenter 4, pcLift 1 1 1,
       pcLift 2 2 1, pcCenter 3, pcLift 3 1 0, pcLift 1 0 0, pcLift 3 0 0, pcLift 2 0 0, pcLift 4 2 0],
    #v[lcStar 0 2, lcCross 9 1, lcStar 2 2, lcStar 0 1, lcCross 7 0, lcCross 2 1, lcCross 4 1,
       lcCross 1 1, lcCross 5 1, lcStar 1 0, lcStar 1 2, lcStar 4 2, lcCross 0 1, lcStar 2 0,
       lcCross 3 0, lcCross 7 1, lcCross 8 0, lcStar 0 0, lcCross 4 0, lcStar 4 0, lcStar 1 1,
       lcCross 1 0, lcCross 6 0, lcCross 6 1, lcCross 8 1, lcCross 5 0, lcStar 4 1, lcCross 3 1,
       lcStar 2 1, lcStar 3 2, lcStar 3 1, lcCross 9 0, lcStar 3 0, lcCross 0 0, lcCross 2 0], ?_⟩
  unfold ModelTest
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem present_false_11110 : Present (applyRanks false ![1,1,1,1,0]) := by
  refine ⟨1,
    #v[pcLift 0 0 0, pcLift 1 0 0, pcLift 2 0 0, pcCenter 0, pcLift 0 1 1, pcLift 3 1 0, pcLift 4 2 0,
       pcLift 4 1 0, pcLift 3 2 0, pcCenter 1, pcLift 1 1 1, pcLift 3 0 0, pcLift 4 0 0, pcCenter 2,
       pcLift 2 1 1, pcLift 0 1 0, pcLift 0 2 1, pcLift 0 2 0, pcLift 0 0 1, pcLift 3 0 1, pcLift 1 2 1,
       pcLift 4 1 1, pcLift 2 2 1, pcLift 2 2 0, pcLift 1 1 0, pcLift 3 2 1, pcCenter 3, pcLift 1 2 0,
       pcLift 2 1 0, pcCenter 4, pcLift 4 2 1, pcLift 1 0 1, pcLift 4 0 1, pcLift 2 0 1, pcLift 3 1 1],
    #v[lcStar 0 0, lcCross 9 0, lcStar 2 0, lcStar 0 1, lcCross 8 1, lcCross 3 0, lcCross 4 0,
       lcCross 1 0, lcCross 6 0, lcStar 1 2, lcStar 1 0, lcStar 3 0, lcCross 0 0, lcStar 2 2,
       lcCross 2 1, lcCross 8 0, lcCross 7 1, lcStar 0 2, lcCross 4 1, lcStar 3 2, lcStar 1 1,
       lcCross 1 1, lcCross 5 1, lcCross 5 0, lcCross 7 0, lcCross 6 1, lcStar 3 1, lcCross 2 0,
       lcStar 2 1, lcStar 4 1, lcStar 4 2, lcCross 9 1, lcStar 4 0, lcCross 0 1, lcCross 3 1], ?_⟩
  unfold ModelTest
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem present_false_11111 : Present (applyRanks false ![1,1,1,1,1]) := by
  refine ⟨0,
    #v[pcLift 0 0 0, pcLift 1 0 0, pcLift 2 0 0, pcCenter 0, pcLift 0 1 1, pcLift 3 1 0, pcLift 4 2 0,
       pcLift 4 1 0, pcLift 3 2 0, pcCenter 1, pcLift 1 1 1, pcLift 3 0 0, pcLift 4 0 0, pcCenter 2,
       pcLift 2 1 1, pcLift 0 1 0, pcLift 0 2 1, pcLift 0 2 0, pcLift 0 0 1, pcLift 2 2 1, pcLift 4 1 1,
       pcLift 3 0 1, pcLift 1 2 1, pcLift 2 2 0, pcLift 1 1 0, pcLift 3 2 1, pcCenter 3, pcLift 1 2 0,
       pcLift 2 1 0, pcLift 4 0 1, pcCenter 4, pcLift 1 0 1, pcLift 4 2 1, pcLift 3 1 1, pcLift 2 0 1],
    #v[lcCross 9 0, lcCross 1 0, lcCross 0 0, lcStar 0 0, lcCross 5 1, lcCross 4 0, lcStar 4 2,
       lcStar 4 1, lcCross 6 0, lcStar 1 2, lcStar 1 0, lcCross 8 0, lcCross 7 0, lcStar 2 0,
       lcCross 6 1, lcCross 5 0, lcStar 0 1, lcStar 0 2, lcCross 4 1, lcCross 3 1, lcCross 1 1,
       lcCross 0 1, lcCross 8 1, lcCross 3 0, lcStar 1 1, lcStar 3 1, lcStar 3 2, lcCross 2 0,
       lcStar 2 1, lcCross 7 1, lcStar 4 0, lcCross 9 1, lcCross 2 1, lcStar 3 0, lcStar 2 2], ?_⟩
  unfold ModelTest
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem present_false_20222 : Present (applyRanks false ![2,0,2,2,2]) := by
  refine ⟨1,
    #v[pcLift 0 2 0, pcLift 2 1 0, pcLift 3 2 0, pcCenter 0, pcLift 0 1 1, pcLift 4 0 0, pcLift 1 1 0,
       pcLift 1 2 0, pcLift 4 2 0, pcCenter 2, pcLift 2 0 1, pcLift 4 1 0, pcLift 1 0 0, pcCenter 3,
       pcLift 3 1 1, pcLift 0 1 0, pcLift 0 0 1, pcLift 0 0 0, pcLift 0 2 1, pcLift 4 1 1, pcLift 2 2 1,
       pcLift 1 2 1, pcLift 3 0 1, pcLift 3 0 0, pcLift 2 0 0, pcLift 4 2 1, pcCenter 4, pcLift 2 2 0,
       pcLift 3 1 0, pcCenter 1, pcLift 1 1 1, pcLift 2 1 1, pcLift 1 0 1, pcLift 3 2 1, pcLift 4 0 1],
    #v[lcStar 0 2, lcCross 6 0, lcStar 3 2, lcStar 0 1, lcCross 5 1, lcCross 0 0, lcCross 7 0,
       lcCross 2 0, lcCross 4 0, lcStar 2 2, lcStar 2 1, lcStar 4 1, lcCross 1 0, lcStar 3 0,
       lcCross 3 1, lcCross 5 0, lcCross 9 1, lcStar 0 0, lcCross 7 1, lcStar 4 2, lcStar 2 0,
       lcCross 2 1, lcCross 8 1, lcCross 8 0, lcCross 9 0, lcCross 4 1, lcStar 4 0, lcCross 3 0,
       lcStar 3 1, lcStar 1 2, lcStar 1 1, lcCross 6 1, lcStar 1 0, lcCross 1 1, lcCross 0 1], ?_⟩
  unfold ModelTest
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem present_false_22022 : Present (applyRanks false ![2,2,0,2,2]) := by
  refine ⟨1,
    #v[pcLift 0 1 1, pcLift 1 2 1, pcLift 3 0 1, pcCenter 0, pcLift 0 2 0, pcLift 4 1 1, pcLift 2 2 1,
       pcLift 2 1 1, pcLift 4 2 1, pcCenter 1, pcLift 1 0 0, pcLift 4 0 1, pcLift 2 0 1, pcCenter 3,
       pcLift 3 1 0, pcLift 0 2 1, pcLift 0 0 0, pcLift 0 0 1, pcLift 0 1 0, pcLift 4 0 0, pcLift 1 1 0,
       pcLift 2 1 0, pcLift 3 2 0, pcLift 3 2 1, pcLift 1 0 1, pcLift 4 2 0, pcCenter 4, pcLift 1 1 1,
       pcLift 3 1 1, pcCenter 2, pcLift 2 2 0, pcLift 1 2 0, pcLift 2 0 0, pcLift 3 0 0, pcLift 4 1 0],
    #v[lcStar 0 2, lcCross 8 1, lcStar 3 1, lcStar 0 0, lcCross 7 0, lcCross 1 1, lcCross 5 1,
       lcCross 2 1, lcCross 4 1, lcStar 1 2, lcStar 1 0, lcStar 4 1, lcCross 0 1, lcStar 3 0,
       lcCross 3 0, lcCross 7 1, lcCross 9 0, lcStar 0 1, lcCross 5 0, lcStar 4 0, lcStar 1 1,
       lcCross 2 0, lcCross 6 0, lcCross 6 1, lcCross 9 1, lcCross 4 0, lcStar 4 2, lcCross 3 1,
       lcStar 3 2, lcStar 2 1, lcStar 2 2, lcCross 8 0, lcStar 2 0, lcCross 0 0, lcCross 1 0], ?_⟩
  unfold ModelTest
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem present_false_22202 : Present (applyRanks false ![2,2,2,0,2]) := by
  refine ⟨1,
    #v[pcLift 0 0 0, pcLift 1 0 0, pcLift 2 0 0, pcCenter 0, pcLift 0 2 1, pcLift 4 2 0, pcLift 3 1 0,
       pcLift 3 2 0, pcLift 4 1 0, pcCenter 1, pcLift 1 2 1, pcLift 4 0 0, pcLift 3 0 0, pcCenter 2,
       pcLift 2 2 1, pcLift 0 2 0, pcLift 0 1 1, pcLift 0 1 0, pcLift 0 0 1, pcLift 4 0 1, pcLift 1 1 1,
       pcLift 3 2 1, pcLift 2 1 1, pcLift 2 1 0, pcLift 1 2 0, pcLift 4 1 1, pcCenter 4, pcLift 1 1 0,
       pcLift 2 2 0, pcCenter 3, pcLift 3 1 1, pcLift 1 0 1, pcLift 3 0 1, pcLift 2 0 1, pcLift 4 2 1],
    #v[lcStar 0 0, lcCross 9 0, lcStar 2 0, lcStar 0 2, lcCross 7 1, lcCross 2 0, lcCross 4 0,
       lcCross 1 0, lcCross 5 0, lcStar 1 1, lcStar 1 0, lcStar 4 0, lcCross 0 0, lcStar 2 1,
       lcCross 3 1, lcCross 7 0, lcCross 8 1, lcStar 0 1, lcCross 4 1, lcStar 4 1, lcStar 1 2,
       lcCross 1 1, lcCross 6 1, lcCross 6 0, lcCross 8 0, lcCross 5 1, lcStar 4 2, lcCross 3 0,
       lcStar 2 2, lcStar 3 2, lcStar 3 1, lcCross 9 1, lcStar 3 0, lcCross 0 1, lcCross 2 1], ?_⟩
  unfold ModelTest
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem present_false_22220 : Present (applyRanks false ![2,2,2,2,0]) := by
  refine ⟨1,
    #v[pcLift 0 0 1, pcLift 1 0 1, pcLift 2 0 1, pcCenter 0, pcLift 0 1 0, pcLift 3 1 1, pcLift 4 2 1,
       pcLift 4 1 1, pcLift 3 2 1, pcCenter 1, pcLift 1 1 0, pcLift 3 0 1, pcLift 4 0 1, pcCenter 2,
       pcLift 2 1 0, pcLift 0 1 1, pcLift 0 2 0, pcLift 0 2 1, pcLift 0 0 0, pcLift 3 0 0, pcLift 1 2 0,
       pcLift 4 1 0, pcLift 2 2 0, pcLift 2 2 1, pcLift 1 1 1, pcLift 3 2 0, pcCenter 3, pcLift 1 2 1,
       pcLift 2 1 1, pcCenter 4, pcLift 4 2 0, pcLift 1 0 0, pcLift 4 0 0, pcLift 2 0 0, pcLift 3 1 0],
    #v[lcStar 0 1, lcCross 9 1, lcStar 2 1, lcStar 0 2, lcCross 8 0, lcCross 3 1, lcCross 4 1,
       lcCross 1 1, lcCross 6 1, lcStar 1 0, lcStar 1 1, lcStar 3 1, lcCross 0 1, lcStar 2 0,
       lcCross 2 0, lcCross 8 1, lcCross 7 0, lcStar 0 0, lcCross 4 0, lcStar 3 0, lcStar 1 2,
       lcCross 1 0, lcCross 5 0, lcCross 5 1, lcCross 7 1, lcCross 6 0, lcStar 3 2, lcCross 2 1,
       lcStar 2 2, lcStar 4 1, lcStar 4 2, lcCross 9 0, lcStar 4 0, lcCross 0 0, lcCross 3 0], ?_⟩
  unfold ModelTest
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem present_false_22222 : Present (applyRanks false ![2,2,2,2,2]) := by
  refine ⟨0,
    #v[pcLift 0 0 1, pcLift 1 0 1, pcLift 2 0 1, pcCenter 0, pcLift 0 1 0, pcLift 3 1 1, pcLift 4 2 1,
       pcLift 4 1 1, pcLift 3 2 1, pcCenter 1, pcLift 1 1 0, pcLift 3 0 1, pcLift 4 0 1, pcCenter 2,
       pcLift 2 1 0, pcLift 0 1 1, pcLift 0 2 0, pcLift 0 2 1, pcLift 0 0 0, pcLift 2 2 0, pcLift 4 1 0,
       pcLift 3 0 0, pcLift 1 2 0, pcLift 2 2 1, pcLift 1 1 1, pcLift 3 2 0, pcCenter 3, pcLift 1 2 1,
       pcLift 2 1 1, pcLift 4 0 0, pcCenter 4, pcLift 1 0 0, pcLift 4 2 0, pcLift 3 1 0, pcLift 2 0 0],
    #v[lcCross 9 1, lcCross 1 1, lcCross 0 1, lcStar 0 1, lcCross 5 0, lcCross 4 1, lcStar 4 0,
       lcStar 4 2, lcCross 6 1, lcStar 1 0, lcStar 1 1, lcCross 8 1, lcCross 7 1, lcStar 2 1,
       lcCross 6 0, lcCross 5 1, lcStar 0 2, lcStar 0 0, lcCross 4 0, lcCross 3 0, lcCross 1 0,
       lcCross 0 0, lcCross 8 0, lcCross 3 1, lcStar 1 2, lcStar 3 2, lcStar 3 0, lcCross 2 1,
       lcStar 2 2, lcCross 7 0, lcStar 4 1, lcCross 9 0, lcCross 2 0, lcStar 3 1, lcStar 2 0], ?_⟩
  unfold ModelTest
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem all_tables (sign : Bool) (a b c d e : Rank3)
    (h : [a,b,c,d,e] ∈ assignments sign) :
    Present (applyRanks sign ![a,b,c,d,e]) := by
  cases sign
  · simp only [assignments, Bool.false_eq_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    · cases eq
      exact present_false_02222
    · cases eq
      exact present_false_01111
    · cases eq
      exact present_false_10111
    · cases eq
      exact present_false_11011
    · cases eq
      exact present_false_11101
    · cases eq
      exact present_false_11110
    · cases eq
      exact present_false_11111
    · cases eq
      exact present_false_20222
    · cases eq
      exact present_false_22022
    · cases eq
      exact present_false_22202
    · cases eq
      exact present_false_22220
    · cases eq
      exact present_false_22222
  · simp only [assignments, if_true, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with eq | eq | eq | eq | eq | eq
    · cases eq
      exact present_true_01101
    · cases eq
      exact present_true_02220
    · cases eq
      exact present_true_20202
    · cases eq
      exact present_true_22011
    · cases eq
      exact present_true_10110
    · cases eq
      exact present_true_11022

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem table_for (sign : Bool) (u : Color → Rank3)
    (h : [u 0, u 1, u 2, u 3, u 4] ∈ assignments sign) :
    Present (applyRanks sign u) := by
  have eq : ![u 0, u 1, u 2, u 3, u 4] = u := by
    funext a
    fin_cases a <;> rfl
  have test := all_tables sign _ _ _ _ _ h
  rw [eq] at test
  exact test

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem supports_of_table {R : Matrix35} {c : Chart} {p : LiftMap} {l : SectionMap}
    {z : StarMap} {f : RankMap} {v : VoltageMap} (hp : Coordinates R c l v p)
    (hv : SplitAt c v) (hz : Stars R c p f z)
    (pi : Function.Injective (decodePoint c p)) (li : Function.Injective (decodeLine c l z))
    (ht : Present f) : Supports canonicalB canonicalC R := by
  obtain ⟨t, P, L, ip, il, edges⟩ := ht
  let u : Vertex35 → Vertex35 := fun x => decodePoint c p (P.get x)
  let w : Vertex35 → Vertex35 := fun y => decodeLine c l z (L.get y)
  have iu : Function.Injective u := fun x y he => ip x y (pi he)
  have iw : Function.Injective w := fun x y he => il x y (li he)
  refine ⟨t, false, Equiv.ofBijective u (Finite.injective_iff_bijective.mp iu),
    Equiv.ofBijective w (Finite.injective_iff_bijective.mp iw), ?_⟩
  intro x y xy
  change R (decodePoint c p (P.get x)) (decodeLine c l z (L.get y)) = true
  apply code_sound hp hv hz
  rcases xy with rfl | rfl | rfl
  · exact (edges _).1
  · exact (edges _).2.1
  · exact (edges _).2.2

end Cage70.Petersen

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall Cage70.PetersenMates

theorem classify_five {R : Matrix35} {S : GroupLabel}
    (h : ValidInc 35 R) (hs : Five R S) : Supports canonicalB canonicalC R := by
  obtain ⟨c, hc⟩ := chart_exists hs
  obtain ⟨l, v, p, hl, hp, hv⟩ := split_cover h hs hc
  obtain ⟨sign, u, hu, hm⟩ := classify_split h hs hc hl hp hv
  have hf : Mated R p (applyRanks sign u) := hm
  obtain ⟨z, hz⟩ := choose_stars h hs hc hl hp hf
  exact supports_of_table hp hv hz (decodePoint_inj h hs hc hl hp)
    (decodeLine_inj h hs hc hl hp hv hz) (table_for sign u hu)

theorem classify_five_either {R : Matrix35} (h : ValidInc 35 R)
    (hs : (∃ S, Five R S) ∨ (∃ T, Five (fun z x => R x z) T)) :
    Supports canonicalB canonicalC R := by
  rcases hs with ⟨S, hf⟩ | ⟨T, hf⟩
  · exact classify_five h hf
  · exact supports_of_transpose (classify_five h.transpose hf)

end Cage70.Petersen

namespace Cage70.Strip
abbrev Site := Fin 7 × Fin 5

def Step (a b : Site) : Prop :=
  (a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
  (a.2 = b.2 ∧ (a.2 = 0 ∨ a.2 = 4) ∧
    (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))

instance (a b : Site) : Decidable (Step a b) := by unfold Step; infer_instance

variable {α : Type*}

def NoShort (adj : α → α → Prop) : Prop :=
  ∀ (v : ℕ → α) (k : ℕ), 0 < k → k ≤ 9 →
    (∀ i, i < k → adj (v i) (v (i+1))) →
    (∀ i, i+1 < k → v i ≠ v (i+2)) → v 0 ≠ v k

def Immersed (adj : α → α → Prop) (F : Site → α) : Prop :=
  (∀ a b, Step a b → adj (F a) (F b)) ∧
  ∀ a b c, Step a b → Step b c → a ≠ c → F a ≠ F c

theorem endpoints {adj : α → α → Prop} {F : Site → α}
    (g : NoShort adj) (h : Immersed adj F) (v : ℕ → Site) (k : ℕ)
    (pos : 0 < k) (short : k ≤ 9) (walk : ∀ i, i < k → Step (v i) (v (i+1)))
    (nb : ∀ i, i+1 < k → v i ≠ v (i+2)) : F (v 0) ≠ F (v k) := by
  apply g (fun i => F (v i)) k pos short
  · exact fun i hi => h.1 _ _ (walk i hi)
  · exact fun i hi => h.2 _ _ _ (walk i (by omega)) (walk (i+1) hi) (nb i hi)

end Cage70.Strip

namespace Cage70.Excess

open Matrix Finset

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def ones (n : ℕ) : Square n := Matrix.of (fun _ _ => 1)

def incidence {n : ℕ} (R : Fin n → Fin n → Bool) : Square n :=
  Matrix.of fun x l => if R x l = true then 1 else 0

def pointAdjacency {n : ℕ} (B : Square n) : Square n :=
  B * B.transpose - 3

def lineAdjacency {n : ℕ} (B : Square n) : Square n :=
  B.transpose * B - 3

def pointExcess {n : ℕ} (B : Square n) : Square n :=
  ones n + 5 - (pointAdjacency B) ^ 2

def lineExcess {n : ℕ} (B : Square n) : Square n :=
  ones n + 5 - (lineAdjacency B) ^ 2

theorem adjacency_intertwines {n : ℕ} (B : Square n) :
    pointAdjacency B * B = B * lineAdjacency B := by
  unfold pointAdjacency lineAdjacency
  noncomm_ring

theorem excess_intertwines {n : ℕ} (B : Square n) (h : ones n * B = B * ones n) :
    pointExcess B * B = B * lineExcess B := by
  have ab := adjacency_intertwines B
  have ab2 : (pointAdjacency B) ^ 2 * B = B * (lineAdjacency B) ^ 2 := by
    calc
      _ = pointAdjacency B * (pointAdjacency B * B) := by rw [pow_two, mul_assoc]
      _ = pointAdjacency B * (B * lineAdjacency B) := by rw [ab]
      _ = (pointAdjacency B * B) * lineAdjacency B := (mul_assoc _ _ _).symm
      _ = B * (lineAdjacency B) ^ 2 := by rw [ab, mul_assoc, pow_two]
  unfold pointExcess lineExcess
  rw [sub_mul, mul_sub, add_mul, mul_add, ab2, h]
  noncomm_ring

theorem ones_incidence {n d : ℕ} (R : Fin n → Fin n → Bool)
    (rows : ∀ x, (univ.filter (fun l => R x l = true)).card = d)
    (cols : ∀ l, (univ.filter (fun x => R x l = true)).card = d) :
    ones n * incidence R = incidence R * ones n := by
  classical
  ext x l
  simp only [Matrix.mul_apply, ones, incidence, Matrix.of_apply, one_mul, mul_one]
  have sum_indicator (p : Fin n → Bool) :
      (∑ i, if p i = true then (1 : ℤ) else 0) =
      ((univ.filter fun i => p i = true).card : ℤ) := by
    simp only [Finset.sum_boole]
  rw [sum_indicator, sum_indicator, rows, cols]

theorem cubic_incidence_excess {n : ℕ} (R : Fin n → Fin n → Bool)
    (rows : ∀ x, (univ.filter (fun l => R x l = true)).card = 3)
    (cols : ∀ l, (univ.filter (fun x => R x l = true)).card = 3) :
    pointExcess (incidence R) * incidence R = incidence R * lineExcess (incidence R) :=
  excess_intertwines _ (ones_incidence R rows cols)

end Cage70.Excess

namespace Cage70.Geometry
open Matrix Finset Erdos64Cage35 Cage70.Excess

abbrev distant {n : ℕ} (R : Fin n → Fin n → Bool) (x y : Fin n) : Prop :=
  x ≠ y ∧ ¬ linked R x y ∧ ∀ w, ¬ (linked R x w ∧ linked R w y)

def linkedMatrix {n : ℕ} (R : Fin n → Fin n → Bool) : Square n :=
  Matrix.of fun x y => if linked R x y then 1 else 0

def distantMatrix {n : ℕ} (R : Fin n → Fin n → Bool) : Square n :=
  Matrix.of fun x y => if distant R x y then 1 else 0

private lemma linked_symm {n : ℕ} {R : Fin n → Fin n → Bool} {x y : Fin n}
    (h : linked R x y) : linked R y x :=
  ⟨h.1.symm, let ⟨z, hx, hy⟩ := h.2; ⟨z, hy, hx⟩⟩

private lemma exists_third_point {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y a : Fin n} (hxy : x ≠ y) (hxa : R x a = true) (hya : R y a = true) :
    ∃ u : Fin n, u ≠ x ∧ u ≠ y ∧ R u a = true := by
  let s := ((univ.filter (fun p => R p a = true)).erase x).erase y
  have hx : x ∈ univ.filter (fun p => R p a = true) := mem_filter.mpr ⟨mem_univ _, hxa⟩
  have hy : y ∈ (univ.filter (fun p => R p a = true)).erase x :=
    mem_erase.mpr ⟨hxy.symm, mem_filter.mpr ⟨mem_univ _, hya⟩⟩
  have hcard : s.card = 1 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, h.cols a]
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hu1 := mem_erase.mp hu
  have hu2 := mem_erase.mp hu1.2
  exact ⟨u, hu2.1, hu1.1, (mem_filter.mp hu2.2).2⟩

private lemma linked_card {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) (x : Fin n) :
    (univ.filter (fun y => linked R x y)).card = 6 := by
  let ls := univ.filter (fun z => R x z = true)
  let pts : Fin n → Finset (Fin n) := fun z => (univ.filter (fun a => R a z = true)).erase x
  have covers : univ.filter (fun y => linked R x y) = ls.biUnion pts := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, ls, pts, mem_erase]
    constructor
    · rintro ⟨hne, z, hxz, hyz⟩
      exact ⟨z, hxz, hne.symm, hyz⟩
    · rintro ⟨z, hxz, hne, hyz⟩
      exact ⟨hne.symm, z, hxz, hyz⟩
  have disj : (ls : Set (Fin n)).PairwiseDisjoint pts := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro y hya hyb
    have hya' := mem_erase.mp hya
    have hyb' := mem_erase.mp hyb
    exact hab (h.pair x y a b hya'.1.symm (mem_filter.mp ha).2
      (mem_filter.mp hya'.2).2 (mem_filter.mp hb).2 (mem_filter.mp hyb'.2).2)
  rw [covers, Finset.card_biUnion disj]
  calc
    ∑ z ∈ ls, (pts z).card = ∑ _z ∈ ls, 2 := by
      apply Finset.sum_congr rfl
      intro z hz
      dsimp only [pts]
      have hmem : x ∈ univ.filter (fun a => R a z = true) :=
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
      rw [Finset.card_erase_of_mem hmem, h.cols z]
    _ = 6 := by
      rw [Finset.sum_const, smul_eq_mul]
      dsimp only [ls]
      rw [h.rows x]

private lemma common_linked_adj {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y : Fin n} (hxy : linked R x y) :
    ((univ.filter (fun w => linked R x w)).filter (fun w => linked R w y)).card = 1 := by
  rcases hxy with ⟨hne, z, hxz, hyz⟩
  obtain ⟨u, hux, huy, huz⟩ := exists_third_point h hne hxz hyz
  have hxu : linked R x u := ⟨hux.symm, z, hxz, huz⟩
  have huy' : linked R u y := ⟨huy, z, huz, hyz⟩
  have heq : (univ.filter (fun w => linked R x w)).filter (fun w => linked R w y) = {u} := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hxw, hwy⟩
      exact h.sq x y w u hne hxw (linked_symm hwy) hxu (linked_symm huy')
    · rintro rfl
      exact ⟨hxu, huy'⟩
  rw [heq, Finset.card_singleton]

private lemma common_linked_le_one {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y : Fin n} (hne : x ≠ y) :
    ((univ.filter (fun w => linked R x w)).filter (fun w => linked R w y)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact h.sq x y a b hne ha.1 (linked_symm ha.2) hb.1 (linked_symm hb.2)

private lemma natEntry {n : ℕ} (k : ℕ) (x y : Fin n) :
    (k : Square n) x y = if x = y then (k : ℤ) else 0 := by
  change Matrix.diagonal (fun _ : Fin n => (k : ℤ)) x y = _
  simp [Matrix.diagonal_apply]

theorem pointAdjacency_eq {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) :
    pointAdjacency (incidence R) = linkedMatrix R := by
  classical
  ext x y
  have scalar := natEntry 3 x y
  change (3 : Square n) x y = _ at scalar
  simp only [pointAdjacency, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    incidence, linkedMatrix, Matrix.of_apply, scalar]
  have count : (∑ z : Fin n, (if R x z = true then (1 : ℤ) else 0) *
      (if R y z = true then 1 else 0)) =
      ((univ.filter fun z => R x z = true ∧ R y z = true).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hx : R x z = true <;> by_cases hy : R y z = true <;> simp [hx, hy]
  rw [count]
  by_cases hxy : x = y
  · subst y
    simp [h.rows x, linked]
  · rw [if_neg hxy]
    by_cases hl : linked R x y
    · obtain ⟨z, hx, hy⟩ := hl.2
      have eq : (univ.filter fun a => R x a = true ∧ R y a = true) = {z} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hxa, hya⟩
          exact h.pair x y a z hxy hxa hya hx hy
        · rintro rfl
          exact ⟨hx, hy⟩
      simp [eq, hl]
    · have eq : (univ.filter fun a => R x a = true ∧ R y a = true) = ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hx, hy⟩
        exact hl ⟨hxy, a, hx, hy⟩
      simp [eq, hl]

theorem pointExcess_eq {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) :
    pointExcess (incidence R) = distantMatrix R := by
  classical
  unfold pointExcess
  rw [pointAdjacency_eq h]
  have sq : linkedMatrix R ^ 2 = ones n + 5 - distantMatrix R := by
    ext x y
    have scalar := natEntry 5 x y
    change (5 : Square n) x y = _ at scalar
    rw [pow_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply]
    simp only [linkedMatrix, distantMatrix, ones, Matrix.of_apply, scalar]
    have hsum : (∑ w : Fin n, (if linked R x w then (1 : ℤ) else 0) *
        (if linked R w y then 1 else 0)) =
        (((univ.filter (fun w => linked R x w)).filter (fun w => linked R w y)).card : ℤ) := by
      rw [Finset.card_filter, Finset.sum_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h1 : linked R x w
      · by_cases h2 : linked R w y
        · rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2]; simp
        · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]; simp
      · rw [if_neg h1, if_neg h1]; simp
    rw [hsum]
    by_cases hxy : x = y
    · subst hxy
      have hfilt : (univ.filter (fun w => linked R x w)).filter (fun w => linked R w x) =
          univ.filter (fun w => linked R x w) := by
        ext w
        simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
        exact linked_symm
      have hnot : ¬ distant R x x := fun he => he.1 rfl
      rw [hfilt, linked_card h x, if_neg hnot]
      norm_num
    · by_cases hl : linked R x y
      · have hnot : ¬ distant R x y := fun he => he.2.1 hl
        rw [common_linked_adj h hl, if_neg hnot]
        simp [hxy]
      · by_cases hw : ∃ w, linked R x w ∧ linked R w y
        · have hnot : ¬ distant R x y := fun he => let ⟨w, hw'⟩ := hw; he.2.2 w hw'
          have hpos : 1 ≤ ((univ.filter (fun w => linked R x w)).filter (fun w => linked R w y)).card := by
            obtain ⟨w, hxw, hwy⟩ := hw
            exact Finset.card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxw⟩, hwy⟩⟩
          have hle := common_linked_le_one h hxy
          have h1 : ((univ.filter (fun w => linked R x w)).filter (fun w => linked R w y)).card = 1 := by
            omega
          rw [h1, if_neg hnot]
          simp [hxy]
        · have hw' : ∀ w, ¬ (linked R x w ∧ linked R w y) := fun w h' => hw ⟨w, h'⟩
          have he : distant R x y := ⟨hxy, hl, hw'⟩
          have hempty : (univ.filter (fun w => linked R x w)).filter (fun w => linked R w y) = ∅ := by
            ext w
            simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
            exact hw' w
          rw [hempty, Finset.card_empty, if_pos he]
          simp [hxy]
  rw [sq]
  abel

theorem distant_intertwines {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) :
    distantMatrix R * incidence R = incidence R * distantMatrix (fun l x => R x l) := by
  have dual : pointExcess (incidence (fun l x => R x l)) = lineExcess (incidence R) := rfl
  rw [← pointExcess_eq h, ← pointExcess_eq h.transpose, dual]
  exact cubic_incidence_excess R h.rows h.cols

end Cage70.Geometry

namespace Cage70.Geometry
open Finset Matrix Erdos64Cage35 Cage70.Excess

def pointCount {n : ℕ} (R : Fin n → Fin n → Bool) (x z : Fin n) : ℕ :=
  (univ.filter fun u => distant R x u ∧ R u z = true).card

def lineCount {n : ℕ} (R : Fin n → Fin n → Bool) (x z : Fin n) : ℕ :=
  (univ.filter fun l => R x l = true ∧ distant (fun l u => R u l) l z).card

private lemma pairSum {n : ℕ} (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ i, (if P i then (1 : ℤ) else 0) * (if Q i then 1 else 0)) =
      ((univ.filter (fun i => P i ∧ Q i)).card : ℤ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : P i <;> by_cases hq : Q i <;> simp [hp, hq]

theorem counts_equal {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) (x z : Fin n) :
    pointCount R x z = lineCount R x z := by
  have eq := congrArg (fun M : Square n => M x z) (distant_intertwines h)
  simp only [Matrix.mul_apply, distantMatrix, incidence, Matrix.of_apply] at eq
  rw [pairSum, pairSum] at eq
  exact_mod_cast eq

theorem root_with_distant_line {n : ℕ} {R : Fin n → Fin n → Bool}
    (h : ValidInc n R) {x z u : Fin n} (hu : distant R x u) (hz : R u z = true) :
    ∃ l, R x l = true ∧ distant (fun l v => R v l) l z := by
  have hp : 0 < pointCount R x z :=
    card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ u, hu, hz⟩⟩
  rw [counts_equal h] at hp
  rcases card_pos.mp hp with ⟨l, hl⟩
  exact ⟨l, (mem_filter.mp hl).2⟩

theorem nonmatching_root_of_collision {n : ℕ} {R : Fin n → Fin n → Bool}
    (h : ValidInc n R) {x z u v : Fin n} (huv : u ≠ v)
    (hu : distant R x u) (hv : distant R x v) (huz : R u z = true) (hvz : R v z = true) :
    ∃ l, R x l = true ∧ distant (fun l w => R w l) l z ∧ 2 ≤ pointCount R x z := by
  obtain ⟨l, hx, hl⟩ := root_with_distant_line h hu huz
  refine ⟨l, hx, hl, ?_⟩
  let s := univ.filter fun w => distant R x w ∧ R w z = true
  have sub : ({u,v} : Finset (Fin n)) ⊆ s := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | h'
    · exact mem_filter.mpr ⟨mem_univ _, hu, huz⟩
    · have hwv := Finset.mem_singleton.mp h'
      subst w
      exact mem_filter.mpr ⟨mem_univ _, hv, hvz⟩
  simpa [Finset.card_insert_of_notMem,huv,s,pointCount] using Finset.card_le_card sub

end Cage70.Geometry

namespace Cage70.Geometry.RootDistance
open Erdos64Cage35 Cage70.Excess Finset Matrix

abbrev V := Fin 35
abbrev Inc := V → V → Bool

theorem distant_card {R : Inc} (h : ValidInc 35 R) (x : V) :
    (univ.filter fun u => distant R x u).card = 4 := by
  have rows (y : V) : (∑ z, linkedMatrix R y z) = 6 := by
    simp only [linkedMatrix, Matrix.of_apply, Finset.sum_boole, linked_card h]
    norm_num
  have twice : (∑ z, (linkedMatrix R ^ 2) x z) = 36 := by
    simp only [pow_two, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, rows, ← Finset.sum_mul]
    norm_num [rows]
  have diag : (∑ z : V, (5 : Square 35) x z) = 5 := by
    have entry (z : V) : (5 : Square 35) x z = if x = z then 5 else 0 :=
      natEntry 5 x z
    simp [entry]
  have mass : (∑ z, distantMatrix R x z) = 4 := by
    rw [← pointExcess_eq h]
    simp only [pointExcess, pointAdjacency_eq h, Matrix.sub_apply, Matrix.add_apply,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, twice, diag]
    norm_num [ones]
  simp only [distantMatrix, Matrix.of_apply, Finset.sum_boole] at mass
  exact_mod_cast mass

private theorem near_of_walk {R : Inc} {x a y b u : V}
    (xa : R x a = true) (ya : R y a = true)
    (yb : R y b = true) (ub : R u b = true) : ¬ distant R x u := by
  intro hd
  by_cases e : x = y
  · subst y
    exact hd.2.1 ⟨hd.1, b, yb, ub⟩
  by_cases f : y = u
  · subst y
    exact hd.2.1 ⟨hd.1, a, xa, ya⟩
  exact hd.2.2 y ⟨⟨e, a, xa, ya⟩, ⟨f, b, yb, ub⟩⟩

end Cage70.Geometry.RootDistance

namespace Cage70.Geometry.Balance
open Finset Erdos64Cage35

variable {n : ℕ} {R : Fin n → Fin n → Bool}

def P (R : Fin n → Fin n → Bool) (x z : Fin n) : Finset (Fin n) :=
  univ.filter fun u => distant R x u ∧ R u z = true

def L (R : Fin n → Fin n → Bool) (x z : Fin n) : Finset (Fin n) :=
  univ.filter fun w => R x w = true ∧ distant (fun l u => R u l) w z

theorem balance (h : ValidInc n R) (x z : Fin n) :
    (P R x z).card = (L R x z).card := counts_equal h x z

end Cage70.Geometry.Balance

namespace Cage70.MaxRoot
open Finset Erdos64Cage35

abbrev Label := Fin 35
abbrev Rel := Label → Label → Bool

def relabel (R : Rel) (p l : Equiv.Perm Label) : Rel :=
  fun x z => R (p x) (l z)

end Cage70.MaxRoot

namespace Cage70.Geometry.GlobalRoot
open Erdos64Cage35 Finset Cage70.MaxRoot Cage70.Geometry.RootDistance

theorem linked_relabel {n : ℕ} (R : Fin n → Fin n → Bool) (p l : Equiv.Perm (Fin n)) (x y : Fin n) :
    linked (fun a b => R (p a) (l b)) x y ↔ linked R (p x) (p y) := by
  constructor
  · rintro ⟨ne,z,hx,hy⟩
    exact ⟨fun h => ne (p.injective h), l z, hx, hy⟩
  · rintro ⟨ne,z,hx,hy⟩
    refine ⟨fun h => ne (congrArg p h), l.symm z, ?_, ?_⟩
    · simpa using hx
    · simpa using hy

theorem distant_relabel {n : ℕ} (R : Fin n → Fin n → Bool) (p l : Equiv.Perm (Fin n)) (x y : Fin n) :
    distant (fun a b => R (p a) (l b)) x y ↔ distant R (p x) (p y) := by
  constructor
  · rintro ⟨hne,hn,hnw⟩
    refine ⟨fun h => hne (p.injective h), fun h => hn ((linked_relabel _ _ _ _ _).mpr h), ?_⟩
    intro w hw
    apply hnw (p.symm w)
    exact ⟨(linked_relabel _ _ _ _ _).mpr (by simpa using hw.1),
      (linked_relabel _ _ _ _ _).mpr (by simpa using hw.2)⟩
  · rintro ⟨hne,hn,hnw⟩
    exact ⟨fun h => hne (congrArg p h), fun h => hn ((linked_relabel _ _ _ _ _).mp h),
      fun w hw => hnw (p w) ⟨(linked_relabel _ _ _ _ _).mp hw.1, (linked_relabel _ _ _ _ _).mp hw.2⟩⟩

private theorem filter_map_perm (p : Equiv.Perm V) {P Q : V → Prop}
    [DecidablePred P] [DecidablePred Q] (f : ∀ u, P u ↔ Q (p u)) :
    (univ.filter P).map p.toEmbedding = univ.filter Q := by
  ext u
  constructor
  · intro hu
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hu
    exact mem_filter.mpr ⟨mem_univ _, (f v).mp (mem_filter.mp hv).2⟩
  · intro hu
    refine mem_map.mpr ⟨p.symm u, mem_filter.mpr ⟨mem_univ _, (f _).mpr ?_⟩,
      p.apply_symm_apply u⟩
    rw [p.apply_symm_apply]
    exact (mem_filter.mp hu).2

theorem pointCount_relabel (R : Inc) (p q : Equiv.Perm V) (x z : V) :
    pointCount (relabel R p q) x z = pointCount R (p x) (q z) := by
  have eq := filter_map_perm p
    (P := fun u => distant (relabel R p q) x u ∧ relabel R p q u z = true)
    (Q := fun u => distant R (p x) u ∧ R u (q z) = true)
    (fun u => and_congr (distant_relabel R p q x u) Iff.rfl)
  have he := congrArg Finset.card eq
  rw [Finset.card_map] at he
  exact he

end Cage70.Geometry.GlobalRoot

namespace Cage70.PerfectStrip
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance

abbrev Node := Bool × Fin 35

def side (R : Inc) : Bool → Inc
  | false => R
  | true => fun x l => R l x

def Adj (R : Inc) (p q : Node) : Prop :=
  p.1 ≠ q.1 ∧ side R p.1 p.2 q.2 = true

def Far (R : Inc) (p q : Node) : Prop :=
  p.1 = q.1 ∧ distant (side R p.1) p.2 q.2

variable {R : Inc} {p q : Node}

theorem side_valid (h : ValidInc 35 R) (s : Bool) : ValidInc 35 (side R s) := by
  cases s
  · exact h
  · exact h.transpose

theorem side_flip (R : Inc) (s : Bool) :
    side R (!s) = fun x l => side R s l x := by
  cases s <;> rfl

theorem adj_symm (e : Adj R p q) : Adj R q p := by
  obtain ⟨s,i⟩ := p
  obtain ⟨t,j⟩ := q
  cases s <;> cases t <;> simp_all [Adj,side]

theorem far_symm (e : Far R p q) : Far R q p := by
  obtain ⟨eq, ne, no, no2⟩ := e
  have rev {u v : V} (ha : linked (side R p.1) u v) : linked (side R p.1) v u := by
    obtain ⟨hne,l,a,b⟩ := ha
    exact ⟨hne.symm,l,b,a⟩
  unfold Far
  rw [← eq]
  exact ⟨rfl, ne.symm, fun a => no (rev a), fun u h => no2 u ⟨rev h.2,rev h.1⟩⟩

end Cage70.PerfectStrip

namespace Cage70.PerfectStrip
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance

variable {R : Inc} {x a y b z : Node}

lemma two_color (p : Adj R x a) (q : Adj R a y) : x.1 = y.1 := by
  have e : ∀ i j k : Bool, i ≠ j → j ≠ k → i = k := by decide
  exact e _ _ _ p.1 q.1

lemma two_link (p : Adj R x a) (q : Adj R a y) (ne : x ≠ y) :
    linked (side R x.1) x.2 y.2 := by
  have col := two_color p q
  exact ⟨fun e => ne (Prod.ext col e),a.2,p.2,by rw [col]; exact (adj_symm q).2⟩

lemma four_leg (h : ValidInc 35 R) (p : Adj R x a) (q : Adj R a y)
    (r : Adj R y b) (s : Adj R b z) (xy : x ≠ y) (ab : a ≠ b) (yz : y ≠ z) :
    x.2 ≠ z.2 ∧ ¬ linked (side R x.1) x.2 z.2 := by
  have hR := side_valid h x.1
  have cxy := two_color p q
  have cyz := two_color r s
  have nz : a.2 ≠ b.2 := fun e => ab (Prod.ext (two_color q r) e)
  have hx := two_link p q xy
  have hy := two_link r s yz
  rw [← cxy] at hy
  have ya : side R x.1 y.2 a.2 = true := by rw [cxy]; exact (adj_symm q).2
  have yb : side R x.1 y.2 b.2 = true := by rw [cxy]; exact r.2
  have zb : side R x.1 z.2 b.2 = true := by rw [cxy,cyz]; exact (adj_symm s).2
  have ne : x.2 ≠ z.2 := by
    intro e
    rw [← e] at zb
    exact nz (hR.pair _ _ _ _ hx.1 p.2 ya zb yb)
  refine ⟨ne,?_⟩
  rintro ⟨_,l,xl,zl⟩
  obtain ⟨w,wx,wz,wl⟩ := exists_third_point hR ne xl zl
  have yw : y.2 = w := hR.sq _ _ _ _ ne hx ⟨hy.1.symm,b.2,zb,yb⟩
    ⟨wx.symm,l,xl,wl⟩ ⟨wz.symm,l,zl,wl⟩
  rw [← yw] at wl
  exact nz ((hR.pair _ _ _ _ hx.1 p.2 ya xl wl).trans
    (hR.pair _ _ _ _ hy.1 yb zb wl zl).symm)

lemma eight_leg (h : ValidInc 35 R) {u v w : Node} (p : Adj R x a) (q : Adj R a y)
    (r : Adj R y b) (s : Adj R b z) (t : Adj R z u) (f : Adj R u v)
    (g : Adj R v w) (k : Adj R w x)
    (xy : x ≠ y) (ab : a ≠ b) (yz : y ≠ z) (bu : b ≠ u)
    (zv : z ≠ v) (_uw : u ≠ w) (vx : v ≠ x) : False := by
  have xz := (four_leg h p q r s xy ab yz).1
  have yv := (four_leg h r s t f yz bu zv).1
  have e := two_link p q xy
  have a1 := two_link (adj_symm s) (adj_symm r) yz.symm
  have a2 := two_link (adj_symm k) (adj_symm g) vx.symm
  have a3 := two_link t f zv
  have col := (two_color p q).trans (two_color r s)
  rw [← col] at a1 a3
  exact yv ((side_valid h x.1).sq _ _ _ _ xz e a1 a2 a3)

theorem girth (h : ValidInc 35 R) : Strip.NoShort (Adj R) := by
  intro v k pos le edge nb eq
  have step (i : ℕ) (hi : i + 1 < k) : (v i).1 = (v (i+2)).1 :=
    two_color (edge i (by omega)) (edge (i+1) hi)
  have odd (i : ℕ) (hi : i < k) (last : i+1 = k) (c : (v 0).1 = (v i).1) : False :=
    (edge i hi).1 (c.symm.trans (congrArg Prod.fst (eq.trans (congrArg v last.symm))))
  interval_cases k
  · exact odd 0 (by decide) rfl rfl
  · exact nb 0 (by decide) eq
  · exact odd 2 (by decide) rfl (step 0 (by decide))
  · exact (four_leg h (edge 0 (by decide)) (edge 1 (by decide)) (edge 2 (by decide)) (edge 3 (by decide))
      (nb 0 (by decide)) (nb 1 (by decide)) (nb 2 (by decide))).1 (congrArg Prod.snd eq)
  · exact odd 4 (by decide) rfl ((step 0 (by decide)).trans (step 2 (by decide)))
  · have q := (four_leg h (edge 0 (by decide)) (edge 1 (by decide)) (edge 2 (by decide)) (edge 3 (by decide))
      (nb 0 (by decide)) (nb 1 (by decide)) (nb 2 (by decide))).2
    have p := two_link (adj_symm (edge 5 (by decide))) (adj_symm (edge 4 (by decide))) (nb 4 (by decide)).symm
    rw [← eq] at p
    exact q p
  · exact odd 6 (by decide) rfl (((step 0 (by decide)).trans (step 2 (by decide))).trans (step 4 (by decide)))
  · have last := edge 7 (by decide)
    change Adj R (v 7) (v 8) at last
    rw [← eq] at last
    have ending := nb 6 (by decide)
    change v 6 ≠ v 8 at ending
    rw [← eq] at ending
    exact eight_leg h (edge 0 (by decide)) (edge 1 (by decide)) (edge 2 (by decide)) (edge 3 (by decide))
      (edge 4 (by decide)) (edge 5 (by decide)) (edge 6 (by decide)) last (nb 0 (by decide)) (nb 1 (by decide)) (nb 2 (by decide))
      (nb 3 (by decide)) (nb 4 (by decide)) (nb 5 (by decide)) ending
  · exact odd 8 (by decide) rfl ((((step 0 (by decide)).trans (step 2 (by decide))).trans (step 4 (by decide))).trans (step 6 (by decide)))

end Cage70.PerfectStrip

namespace Cage70.Strip
open Finset

variable {α : Type*}

lemma neighbors_intersect (N : Finset α) (card : N.card ≤ 3)
    {a b c d : α} (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N) (hd : d ∈ N)
    (ab : a ≠ b) (cd : c ≠ d) : a = c ∨ a = d ∨ b = c ∨ b = d := by
  classical
  by_contra! q
  obtain ⟨ac,ad,bc,bd⟩ := q
  have sub : ({a,b,c,d} : Finset α) ⊆ N := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have four : ({a,b,c,d} : Finset α).card = 4 := by
    rw [card_insert_of_notMem (by simp [ab,ac,ad]),
      card_insert_of_notMem (by simp [bc,bd]),
      card_insert_of_notMem (by simp [cd]),card_singleton]
  have := card_le_card sub
  omega

def fit (left right : Bool) (p q : Fin 5) : Prop :=
  (left = true ∧ p = 1 ∧ q = 3) ∨
  ((left = true ∨ right = true) ∧ p = 2 ∧ q = 2) ∨
  (right = true ∧ p = 3 ∧ q = 1)

def Interior (N : α → Finset α) (P : Fin 5 → α) : Prop :=
  ∀ i j k : Fin 5, i.val + 1 = j.val → j.val + 1 = k.val →
    P i ∈ N (P j) ∧ P k ∈ N (P j) ∧ P i ≠ P k

lemma intersection_forces_next (N : α → Finset α) (degree : ∀ x, (N x).card ≤ 3)
    {P Q : Fin 5 → α} (hp : Interior N P) (hq : Interior N Q)
    {a b c d e f : Fin 5}
    (ab : a.val + 1 = b.val) (bc : b.val + 1 = c.val)
    (de : d.val + 1 = e.val) (ef : e.val + 1 = f.val)
    (mid : P b = Q e) :
    P a = Q d ∨ P a = Q f ∨ P c = Q d ∨ P c = Q f := by
  obtain ⟨pa,pc,ne⟩ := hp a b c ab bc
  obtain ⟨qd,qf,ne'⟩ := hq d e f de ef
  rw [mid] at pa pc
  exact neighbors_intersect _ (degree _) pa pc qd qf ne ne'

theorem seven_overlap (N : α → Finset α) (degree : ∀ x, (N x).card ≤ 3)
    {P Q : Fin 5 → α} (hp : Interior N P) (hq : Interior N Q)
    (height : ∀ i j, P i = Q j → i.val + j.val = 4)
    (sep : P 0 ≠ Q 4) (sep' : P 4 ≠ Q 0) :
    ∃ left right : Bool, ∀ i j, P i = Q j ↔ fit left right i j := by
  classical
  have avoid (i j : Fin 5) (bad : i.val + j.val ≠ 4) : P i ≠ Q j :=
    fun e => bad (height i j e)
  have mid : P 2 = Q 2 ↔ P 1 = Q 3 ∨ P 3 = Q 1 := by
    constructor
    · intro h
      have z := intersection_forces_next N degree hp hq
        (a:=1) (c:=3) (d:=1) (f:=3) rfl rfl rfl rfl h
      exact Or.imp_right (fun u => u.resolve_right (avoid 3 3 (by decide)))
        (z.resolve_left (avoid 1 1 (by decide)))
    · rintro (h|h)
      · have z := intersection_forces_next N degree hp hq
          (a:=0) (c:=2) (d:=2) (f:=4) rfl rfl rfl rfl h
        exact (((z.resolve_left (avoid 0 2 (by decide))).resolve_left sep).resolve_right
          (avoid 2 4 (by decide)))
      · have z := intersection_forces_next N degree hp hq
          (a:=2) (c:=4) (d:=0) (f:=2) rfl rfl rfl rfl h
        exact (z.resolve_left (avoid 2 0 (by decide))).resolve_right
          (not_or.mpr ⟨sep',avoid 4 2 (by decide)⟩)
  refine ⟨decide (P 1 = Q 3),decide (P 3 = Q 1),?_⟩
  intro i j
  simp only [fit,decide_eq_true_eq]
  constructor
  · intro e
    have h := height i j e
    have cases : (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 2) ∨
        (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 0) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (sep e).elim
    · exact Or.inl ⟨e,rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨mid.mp e,rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨e,rfl,rfl⟩)
    · exact (sep' e).elim
  · rintro (⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩)
    · exact e
    · exact mid.mpr e
    · exact e

end Cage70.Strip

namespace Cage70.Strip
open Finset

def color (a : Site) := decide ((a.1.val+a.2.val) % 2 = 1)

def tagNum (l r : Bool) (a : Site) : ℕ :=
  if a.1.val < 6 then (5 * a.1.val + a.2.val) / 2
  else match a.2.val with
    | 0 => 15
    | 1 => if l then 1 else 15
    | 2 => if l || r then 1 else 17
    | 3 => if r then 0 else if l then 15 else 16
    | _ => 16

def tag (l r : Bool) (a : Site) : Bool × Fin 35 :=
  (color a, Fin.ofNat 35 (tagNum l r a))

def Coincide (l r : Bool) (a b : Site) : Prop :=
  a = b ∨ (a.1 = 6 ∧ b.1 = 0 ∧ fit l r a.2 b.2) ∨
    (a.1 = 0 ∧ b.1 = 6 ∧ fit l r b.2 a.2)

instance (l r : Bool) (a b : Site) : Decidable (Coincide l r a b) := by
  unfold Coincide fit
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tag_eq (l r : Bool) (i j : Fin 7) (p q : Fin 5) :
    tag l r (i,p) = tag l r (j,q) ↔ Coincide l r (i,p) (j,q) := by
  revert l r i j p q
  decide +kernel

lemma extend_partial {ι β : Type*} (f g : ι → β) (S : Finset ι)
    (h : ∀ i ∈ S, ∀ j ∈ S, f i = f j ↔ g i = g j) :
    ∃ p : Equiv.Perm β, ∀ i ∈ S, p (f i) = g i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨p,hp⟩ := ih (fun i hi j hj =>
      h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    refine ⟨p.trans (Equiv.swap (p (f x)) (g x)),?_⟩
    intro i hi
    change Equiv.swap _ _ (p (f i)) = g i
    by_cases e : f i = f x
    · have k := (h i hi x (mem_insert_self _ _)).mp e
      rw [e,k,Equiv.swap_apply_left]
    · have ne : i ≠ x := fun q => e (congrArg f q)
      have fi := hp i ((mem_insert.mp hi).resolve_left ne)
      have ng : g i ≠ g x := fun u => e ((h i hi x (mem_insert_self _ _)).mpr u)
      rw [Equiv.swap_apply_of_ne_of_ne (p.injective.ne e) (by rw [fi]; exact ng), fi]

theorem relabel_tags {l r : Bool} {F : Site → Bool × Fin 35}
    (c : ∀ i, (F i).1 = color i)
    (eq : ∀ a b, F a = F b ↔ Coincide l r a b) :
    ∃ p : Bool → Equiv.Perm (Fin 35), ∀ i,
      (color i, p (color i) (tag l r i).2) = F i := by
  have side (s : Bool) : ∃ p : Equiv.Perm (Fin 35),
      ∀ i ∈ univ.filter (fun i => color i = s), p (tag l r i).2 = (F i).2 := by
    apply extend_partial (fun a => (tag l r a).2) (fun a => (F a).2)
    intro i hi j hj
    have col := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have tagcol : (tag l r i).1 = (tag l r j).1 := col
    have fc : (F i).1 = (F j).1 := by rw [c,c,col]
    have te : tag l r i = tag l r j ↔ Coincide l r i j := tag_eq l r i.1 j.1 i.2 j.2
    exact ⟨fun h => congrArg Prod.snd ((eq i j).mpr (te.mp (Prod.ext tagcol h))),
      fun h => congrArg Prod.snd (te.mpr ((eq i j).mp (Prod.ext fc h)))⟩
  choose p hp using side
  exact ⟨p,fun i => Prod.ext (c i).symm (hp _ i (mem_filter.mpr ⟨mem_univ _,rfl⟩))⟩

end Cage70.Strip

namespace Cage70.Strip

def apart (a b : Site) : Prop :=
  (a.1.val < b.1.val ∧
    (a.1.val + 6 ≠ b.1.val ∨ a.2.val + b.2.val ≠ 4)) ∨
    (a.1 = b.1 ∧ a.2.val < b.2.val)

instance (a b : Site) : Decidable (apart a b) := by unfold apart; infer_instance

def bottom (a b : Site) := decide (a.2.val + b.2.val ≤ 4)
def dropLen (a b : Site) : ℕ := if bottom a b then a.2.val else 4 - a.2.val

def walkLen (a b : Site) : ℕ :=
  if a.1 = b.1 then b.2.val - a.2.val
  else dropLen a b + (b.1.val - a.1.val) +
    (if bottom a b then b.2.val else 4 - b.2.val)

def route (a b : Site) (t : ℕ) : Site :=
  let bit := bottom a b
  let p := dropLen a b
  let span := b.1.val - a.1.val
  if a.1 = b.1 then (a.1,Fin.ofNat 5 (a.2.val+t))
  else if t ≤ p then (a.1,Fin.ofNat 5 (if bit then a.2.val-t else a.2.val+t))
  else if t ≤ p + span then
    (Fin.ofNat 7 (a.1.val + (t-p)),if bit then 0 else 4)
  else (b.1,Fin.ofNat 5 (if bit then t-(p+span) else 4-(t-(p+span))))

def checkRoute (a b : Site) : Bool :=
  if apart a b then
    let k := walkLen a b
    let v := route a b
    decide (0 < k ∧ k ≤ 9 ∧ v 0 = a ∧ v k = b) &&
      (List.range k).all (fun t => decide (Step (v t) (v (t+1)))) &&
      (List.range (k-1)).all (fun t => decide (v t ≠ v (t+2)))
  else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem routes_valid (i j : Fin 7) (p q : Fin 5) :
    checkRoute (i,p) (j,q) = true := by
  revert i j p q
  decide +kernel

theorem sites_distinct {α : Type*} {adj : α → α → Prop} {F : Site → α}
    (g : NoShort adj) (h : Immersed adj F) {a b : Site} (hab : apart a b) :
    F a ≠ F b := by
  have ok : checkRoute a b = true := routes_valid a.1 b.1 a.2 b.2
  simp only [checkRoute, if_pos hab, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at ok
  obtain ⟨⟨⟨pos,short,first,last⟩,walk⟩,nb⟩ := ok
  have e := endpoints g h (route a b) (walkLen a b) pos short walk
    (fun i hi => nb i (by omega))
  rwa [first,last] at e

theorem height_sum {α : Type*} {adj : α → α → Prop} {F : Site → α}
    (g : NoShort adj) (h : Immersed adj F) (p q : Fin 5) (e : F (6,p) = F (0,q)) :
    p.val + q.val = 4 := by
  by_contra bad
  exact sites_distinct g h (a:=(0,q)) (b:=(6,p))
    (Or.inl ⟨show (0:ℕ) < 6 by decide,Or.inr (show q.val + p.val ≠ 4 by omega)⟩) e.symm

theorem first_six {α : Type*} {adj : α → α → Prop} {F : Site → α}
    (g : NoShort adj) (h : Immersed adj F) {a b : Site}
    (ha : a.1.val < 6) (hb : b.1.val < 6) (e : F a = F b) : a = b := by
  by_contra ne
  have sep : apart a b ∨ apart b a := by
    unfold apart
    have dis : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
      by_contra! eq
      exact ne (Prod.ext eq.1 eq.2)
    omega
  exact sep.elim (fun s => sites_distinct g h s e) (fun s => sites_distinct g h s e.symm)

end Cage70.Strip

/-! ## The case of binary counts
Assume both colors lack a distant five-clique. When every count is at most
one, six shifts of a five-vertex rail window give a strip with seven rungs.
The strip labels reduce the possible completions to four initial tables. -/
namespace Cage70.PerfectStrip
open Erdos64Cage35 Finset Cage70.Geometry Cage70.Geometry.RootDistance
open Cage70.Geometry.GlobalRoot Cage70.MaxRoot

structure Projection {α : Type*} (adj farRel : α → α → Prop)
    (F : Fin 7 → Fin 5 → α) : Prop where
  edge : ∀ i p j q, Strip.Step (i,p) (j,q) → adj (F i p) (F j q)
  distinct : ∀ i p j q k r, Strip.Step (i,p) (j,q) → Strip.Step (j,q) (k,r) →
    ((i,p) : Strip.Site) ≠ (k,r) → F i p ≠ F k r
  far : ∀ i j : Fin 7, (i.val + 2 = j.val ∨ j.val + 2 = i.val) → farRel (F i 0) (F j 4)

theorem Projection.immersed {α : Type*} {A D : α → α → Prop}
    {F : Fin 7 → Fin 5 → α} (pr : Projection A D F) :
    Strip.Immersed A (fun p => F p.1 p.2) :=
  ⟨fun i j => pr.edge i.1 i.2 j.1 j.2,
   fun i j k => pr.distinct i.1 i.2 j.1 j.2 k.1 k.2⟩

def Perfect (R : Inc) : Prop := ∀ s x z, pointCount (side R s) x z ≤ 1

def NoFive (R : Inc) : Prop :=
  ¬ ∃ S : Finset V, S.card = 5 ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → distant R i j

variable {R : Inc} {x y z a b : Node}

private theorem opp {s t : Bool} (ne : s ≠ t) : t = !s := by
  cases s <;> cases t <;> simp_all

private theorem same (xa : Adj R x a) (ya : Adj R y a) : x.1 = y.1 :=
  (opp xa.1.symm).trans (opp ya.1.symm).symm

private theorem not_far (xa : Adj R x a) (ya : Adj R y a)
    (yb : Adj R y b) (zb : Adj R z b) : ¬ Far R x z := by
  have ex := same xa ya
  have ez := same zb yb
  intro d
  refine near_of_walk (R := side R x.1) (x := x.2) (a := a.2)
    (y := y.2) (b := b.2) (u := z.2) xa.2 ?_ ?_ ?_ d.2
  · rw [ex]
    exact ya.2
  · rw [ex]
    exact yb.2
  · rw [ex, ← ez]
    exact zb.2

private theorem lift_edge (h : ValidInc 35 R) (d : Far R x z) (za : Adj R z a) :
    ∃ l, Adj R x l ∧ Far R l a := by
  have e : side R x.1 z.2 a.2 = true := by
    rw [d.1]
    exact za.2
  obtain ⟨i, hi, far⟩ := root_with_distant_line (side_valid h x.1) d.2 e
  refine ⟨(!x.1, i), ⟨by simp, hi⟩, ?_, ?_⟩
  · change (!x.1) = a.1
    rw [d.1]
    exact (opp za.1).symm
  · change distant (side R (!x.1)) i a.2
    rw [side_flip]
    exact far

theorem independent (h : ValidInc 35 R) (perfect : Perfect R)
    (d : Far R x y) (e : Far R x z) (ya : Adj R y a) (za : Adj R z a) : y = z := by
  refine Prod.ext (d.1.symm.trans e.1) ?_
  by_contra ne
  have ey : side R x.1 y.2 a.2 = true := by rw [d.1]; exact ya.2
  have ez : side R x.1 z.2 a.2 = true := by rw [e.1]; exact za.2
  obtain ⟨_,_,_,low⟩ := nonmatching_root_of_collision
    (side_valid h x.1) ne d.2 e.2 ey ez
  have high := perfect x.1 x.2 a.2
  omega

structure Window (R : Inc) where
  x : Node
  z : Node
  a : Node
  y : Node
  b : Node
  w : Node
  za : Adj R z a
  ya : Adj R y a
  yb : Adj R y b
  wb : Adj R w b
  zy : z ≠ y
  ab : a ≠ b
  yw : y ≠ w
  zw : z ≠ w
  left : Far R x z
  right : Far R x w

structure Shift (s t : Window R) : Prop where
  edge : Adj R s.x t.x
  z : t.z = s.a
  a : t.a = s.y
  y : t.y = s.b
  b : t.b = s.w

theorem shift_exists (h : ValidInc 35 R) (perfect : Perfect R) (s : Window R) :
    ∃ t, Shift s t := by
  obtain ⟨l, xl, la⟩ := lift_edge h s.left s.za
  obtain ⟨c, wc, cl⟩ := lift_edge h (far_symm s.right) xl
  have lc := far_symm cl
  have bc : s.b ≠ c := by
    intro eq
    have lb : Far R l s.b := eq.symm ▸ lc
    exact s.ab (independent h perfect la lb (adj_symm s.ya) (adj_symm s.yb))
  have ac : s.a ≠ c := by
    intro eq
    have wa : Adj R s.w s.a := eq.symm ▸ wc
    exact s.zw (independent h perfect s.left s.right s.za wa)
  exact ⟨⟨l,s.a,s.y,s.b,s.w,c,adj_symm s.ya,adj_symm s.yb,adj_symm s.wb,adj_symm wc,
    s.ab,s.yw,bc,ac,la,lc⟩, xl,rfl,rfl,rfl,rfl⟩

private theorem split_link_witness (eq : x.1 = y.1) (l : linked (side R x.1) x.2 y.2) :
    x ≠ y ∧ ∃ a, Adj R x a ∧ Adj R y a := by
  obtain ⟨ne,i,ha,hb⟩ := l
  refine ⟨fun he => ne (congrArg Prod.snd he), (!x.1,i), ⟨by simp, ha⟩, ?_, ?_⟩
  · change y.1 ≠ !x.1
    rw [eq]
    simp
  · change side R y.1 y.2 i = true
    rw [← eq]
    exact hb

private theorem four_path (eq : x.1 = z.1) (ne : x ≠ z) (nf : ¬ Far R x z)
    (not_two : ∀ a, Adj R x a → Adj R z a → False) :
    ∃ a y b, Adj R x a ∧ Adj R y a ∧ Adj R y b ∧ Adj R z b ∧
      x ≠ y ∧ a ≠ b ∧ y ≠ z := by
  have via : ∃ m, linked (side R x.1) x.2 m ∧ linked (side R x.1) m z.2 := by
    by_contra none
    apply nf
    refine ⟨eq, fun e => ne (Prod.ext eq e), ?_, fun m hm => none ⟨m,hm⟩⟩
    intro link
    obtain ⟨_,a,xa,za⟩ := split_link_witness eq link
    exact not_two a xa za
  obtain ⟨m,first,second⟩ := via
  obtain ⟨xy,a,xa,ya⟩ := split_link_witness (x := x) (y := (x.1,m)) rfl first
  obtain ⟨yz,b,yb,zb⟩ := split_link_witness (x := (x.1,m)) (y := z) eq second
  exact ⟨a,(x.1,m),b,xa,ya,yb,zb,xy,fun he => not_two b (he ▸ xa) zb,yz⟩

private theorem initial_gap (h : ValidInc 35 R) (noFive : NoFive R) :
    ∃ i j : V, distant R 0 i ∧ distant R 0 j ∧ i ≠ j ∧ ¬ distant R i j := by
  by_contra none
  let D := univ.filter (fun i => distant R 0 i)
  have zero : (0 : V) ∉ D := fun e => (mem_filter.mp e).2.1 rfl
  apply noFive
  refine ⟨insert 0 D, ?_, ?_⟩
  · rw [card_insert_of_notMem zero, show D.card = 4 from distant_card h 0]
  intro i hi j hj ne
  rcases mem_insert.mp hi with rfl | inD
  · exact (mem_filter.mp ((mem_insert.mp hj).resolve_left ne.symm)).2
  have di := (mem_filter.mp inD).2
  rcases mem_insert.mp hj with rfl | jD
  · exact (far_symm (R := R) (p := (false,0)) (q := (false,i)) ⟨rfl,di⟩).2
  by_contra nf
  exact none ⟨i,j,di,(mem_filter.mp jD).2,ne,nf⟩

theorem window_exists (h : ValidInc 35 R) (perfect : Perfect R) (noFive : NoFive R) :
    ∃ s : Window R, s.x.1 = false := by
  obtain ⟨i,j,di,dj,ne,miss⟩ := initial_gap h noFive
  let root : Node := (false,0)
  let u : Node := (false,i)
  let v : Node := (false,j)
  have du : Far R root u := ⟨rfl,di⟩
  have dv : Far R root v := ⟨rfl,dj⟩
  have diff : u ≠ v := fun he => ne (congrArg Prod.snd he)
  obtain ⟨a,y,b,ua,ya,yb,vb,uy,ab,yv⟩ :=
    four_path (R := R) (x := u) (z := v) rfl diff (fun e => miss e.2)
      (fun _ ha hb => diff (independent h perfect du dv ha hb))
  exact ⟨⟨root,u,a,y,b,v,ua,ya,yb,vb,uy,ab,yv,diff,du,dv⟩,rfl⟩

structure Rung (s : Window R) where
  l : Node
  u : Node
  r : Node
  xl : Adj R s.x l
  ul : Adj R u l
  ur : Adj R u r
  yr : Adj R s.y r
  xu : s.x ≠ u
  lr : l ≠ r
  uy : u ≠ s.y

theorem rung_exists (h : ValidInc 35 R) (perfect : Perfect R) (s : Window R) :
    Nonempty (Rung s) := by
  have eq := s.left.1.trans (same s.za s.ya)
  have diff : s.x ≠ s.y := fun he =>
    not_far (he.symm ▸ s.ya : Adj R s.x s.a) s.ya s.ya s.za s.left
  have near : ¬ Far R s.x s.y := fun d =>
    s.zy (independent h perfect s.left d s.za s.ya)
  obtain ⟨l,u,r,xl,ul,ur,yr,xu,lr,uy⟩ := four_path eq diff near
    (fun _ ha hb => not_far ha hb s.ya s.za s.left)
  exact ⟨⟨l,u,r,xl,ul,ur,yr,xu,lr,uy⟩⟩

def draw {s : Window R} (d : Rung s) : Fin 5 → Node :=
  ![s.x,d.l,d.u,d.r,s.y]

variable {s t u : Window R}

private theorem vertical (d : Rung s) {p q : Fin 5} (e : p.val + 1 = q.val) :
    Adj R (draw d p) (draw d q) := by
  have cases : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨
      (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 4) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact d.xl
  · exact adj_symm d.ul
  · exact d.ur
  · exact adj_symm d.yr

private theorem vertical_ne (d : Rung s) {p q : Fin 5} (e : p.val + 2 = q.val) :
    draw d p ≠ draw d q := by
  have cases : (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 3) ∨ (p = 2 ∧ q = 4) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact d.xu
  · exact d.lr
  · exact d.uy

private theorem horizontal (d : Rung s) (e : Rung t) (f : Shift s t)
    {p : Fin 5} (ep : p = 0 ∨ p = 4) :
    Adj R (draw d p) (draw e p) := by
  rcases ep with rfl | rfl
  · exact f.edge
  · change Adj R s.y t.y
    rw [f.y]
    exact s.yb

private theorem horizontal_ne (h : ValidInc 35 R) (perfect : Perfect R)
    (d : Rung s) (e : Rung u) (f : Shift s t) (g : Shift t u)
    {p : Fin 5} (ep : p = 0 ∨ p = 4) : draw d p ≠ draw e p := by
  rcases ep with rfl | rfl
  · change s.x ≠ u.x
    intro sameX
    have left : Far R s.x t.a := by rw [sameX, ← g.z]; exact u.left
    have right : Far R s.x t.b := by rw [f.b]; exact s.right
    exact t.ab (independent h perfect left right (adj_symm t.ya) (adj_symm t.yb))
  · change s.y ≠ u.y
    rw [← f.a, g.y]
    exact t.ab

private theorem avoid_first (d : Rung s) {l v : Node} (lv : Far R l v)
    (yv : Adj R s.y v) : d.l ≠ l := by
  intro eq
  have far : Far R d.l v := eq.symm ▸ lv
  exact not_far (adj_symm d.ul) (adj_symm d.ur)
    (adj_symm d.yr) (adj_symm yv) far

private theorem avoid_last (d : Rung s) {l v : Node} (xv : Far R s.x v)
    (vl : Adj R v l) : d.r ≠ l := by
  intro eq
  exact not_far d.xl d.ul d.ur (eq.symm ▸ vl : Adj R v d.r) xv

private theorem corner_ne (d : Rung s) (e : Rung t) (f : Shift s t ∨ Shift t s)
    {p q : Fin 5} (vert : p.val + 1 = q.val ∨ q.val + 1 = p.val)
    (ep : q = 0 ∨ q = 4) : draw d p ≠ draw e q := by
  rcases ep with rfl | rfl
  · have one : p = 1 := by omega
    subst p
    change d.l ≠ t.x
    rcases f with f | f
    · exact avoid_first d t.left (by rw [f.z]; exact s.ya)
    · exact avoid_first d t.right (by rw [← f.b]; exact s.yb)
  · have three : p = 3 := by omega
    subst p
    change d.r ≠ t.y
    rcases f with f | f
    · exact avoid_last d s.right (by rw [f.y]; exact s.wb)
    · exact avoid_last d s.left (by rw [← f.a]; exact s.za)

theorem shift_marks (f : Shift s t) (g : Shift t u) :
    Far R s.x u.y ∧ Far R u.x s.y := by
  constructor
  · rw [g.y, f.b]
    exact s.right
  · rw [← f.a, ← g.z]
    exact u.left

private theorem step_cases {i j : Fin 7} {p q : Fin 5} (e : Strip.Step (i,p) (j,q)) :
    (i = j ∧ (p.val + 1 = q.val ∨ q.val + 1 = p.val)) ∨
    (p = q ∧ (p = 0 ∨ p = 4) ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := e

theorem project (h : ValidInc 35 R) (perfect : Perfect R)
    (S : Fin 7 → Window R) (D : ∀ i, Rung (S i))
    (step : ∀ i j : Fin 7, i.val + 1 = j.val → Shift (S i) (S j)) :
    Projection (Adj R) (Far R) (fun i => draw (D i)) := by
  have rail (i j : Fin 7) (e : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
      Shift (S i) (S j) ∨ Shift (S j) (S i) :=
    e.imp (step i j) (step j i)
  have marks (i j : Fin 7) (e : i.val + 2 = j.val) :
      Far R (S i).x (S j).y ∧ Far R (S j).x (S i).y := by
    let m : Fin 7 := ⟨i.val + 1, by omega⟩
    exact shift_marks (step i m rfl) (step m j e)
  constructor
  · intro i p j q edge
    rcases step_cases edge with ⟨rfl,v⟩ | ⟨rfl,ep,r⟩
    · rcases v with v | v
      · exact vertical (D i) v
      · exact adj_symm (vertical (D i) v)
    · rcases rail i j r with f | f
      · exact horizontal (D i) (D j) f ep
      · exact adj_symm (horizontal (D j) (D i) f ep)
  · intro i p j q k r first second ne
    rcases step_cases first with ⟨rfl,v⟩ | ⟨rfl,ep,horiz⟩
    · rcases step_cases second with ⟨rfl,w⟩ | ⟨rfl,eq,horiz⟩
      · have diff : p ≠ r := fun he => ne (congrArg (fun n => (i,n)) he)
        have jump : p.val + 2 = r.val ∨ r.val + 2 = p.val := by omega
        rcases jump with a | a
        · exact vertical_ne (D i) a
        · exact (vertical_ne (D i) a).symm
      · exact corner_ne (D i) (D k) (rail i k horiz) v eq
    · rcases step_cases second with ⟨rfl,v⟩ | ⟨rfl,_,horiz'⟩
      · exact (corner_ne (D j) (D i) (rail i j horiz).symm v.symm ep).symm
      · have diff : i ≠ k := fun he => ne (congrArg (fun n => (n,p)) he)
        have jump : (i.val + 1 = j.val ∧ j.val + 1 = k.val) ∨
            (k.val + 1 = j.val ∧ j.val + 1 = i.val) := by omega
        rcases jump with ⟨a,b⟩ | ⟨a,b⟩
        · exact horizontal_ne h perfect (D i) (D k) (step i j a) (step j k b) ep
        · exact (horizontal_ne h perfect (D k) (D i) (step k j a) (step j i b) ep).symm
  · intro i j e
    rcases e with e | e
    · exact (marks i j e).1
    · exact (marks j i e).2

theorem seven (h : ValidInc 35 R) (perfect : Perfect R) (noFive : NoFive R) :
    ∃ F : Fin 7 → Fin 5 → Node, Projection (Adj R) (Far R) F ∧ (F 0 0).1 = false := by
  obtain ⟨seed, color⟩ := window_exists h perfect noFive
  let advance (v : Window R) := Classical.choose (shift_exists h perfect v)
  let chain (n : ℕ) := Nat.rec (motive := fun _ => Window R) seed
    (fun _ v => advance v) n
  let S (i : Fin 7) := chain i.val
  let D (i : Fin 7) := Classical.choice (rung_exists h perfect (S i))
  have step (i j : Fin 7) (e : i.val + 1 = j.val) : Shift (S i) (S j) := by
    change Shift (chain i.val) (chain j.val)
    rw [← e]
    exact Classical.choose_spec (shift_exists h perfect (chain i.val))
  exact ⟨fun i => draw (D i), project h perfect S D step, color⟩

end Cage70.PerfectStrip

namespace Cage70.PerfectStrip
open Erdos64Cage35 Finset Cage70.Geometry Cage70.Geometry.RootDistance Cage70.Strip

variable {R : Inc} {F : Fin 7 → Fin 5 → Node}

def neighbors (R : Inc) (x : Node) : Finset Node :=
  (univ.filter (fun y => side R x.1 x.2 y = true)).map
    ⟨fun y => (!x.1, y), fun _ _ e => congrArg Prod.snd e⟩

lemma degree (h : ValidInc 35 R) (x : Node) : (neighbors R x).card ≤ 3 := by
  rw [neighbors,card_map]
  exact ((side_valid h x.1).rows x.2).le

lemma mem_neighbors {x y : Node} (e : Adj R x y) : y ∈ neighbors R x := by
  have opp : ∀ s t : Bool, s ≠ t → (!s) = t := by decide
  exact mem_map.mpr ⟨y.2,mem_filter.mpr ⟨mem_univ _,e.2⟩,Prod.ext (opp _ _ e.1) rfl⟩

lemma inner (pr : Projection (Adj R) (Far R) F) (u : Fin 7) :
    Interior (neighbors R) (F u) := by
  intro i j k a b
  have p : Step (u,j) (u,i) := Or.inl ⟨rfl,Or.inr a⟩
  have q : Step (u,j) (u,k) := Or.inl ⟨rfl,Or.inl b⟩
  exact ⟨mem_neighbors (pr.edge _ _ _ _ p),mem_neighbors (pr.edge _ _ _ _ q),
    pr.distinct u i u j u k (Or.inl ⟨rfl,Or.inl a⟩) q
      (fun e => (show i ≠ k by omega) (congrArg Prod.snd e))⟩

lemma rails (pr : Projection (Adj R) (Far R) F) (p : Fin 5) (hp : p = 0 ∨ p = 4) :
    ¬ Far R (F 2 p) (F 6 p) := by
  have leg (i j : Fin 7) (e : i.val + 1 = j.val) : Adj R (F i p) (F j p) :=
    pr.edge _ _ _ _ (Or.inr ⟨rfl,hp,Or.inl e⟩)
  exact not_far (leg 2 3 rfl) (adj_symm (leg 3 4 rfl))
    (leg 4 5 rfl) (adj_symm (leg 5 6 rfl))

theorem shape (h : ValidInc 35 R) (pr : Projection (Adj R) (Far R) F) :
    ∃ l r : Bool, ∀ a b : Site, F a.1 a.2 = F b.1 b.2 ↔ Coincide l r a b := by
  have sep : F 6 0 ≠ F 0 4 := by
    intro e
    apply rails pr 0 (Or.inl rfl)
    rw [e]
    exact pr.far 2 0 (Or.inr rfl)
  have sep' : F 6 4 ≠ F 0 0 := by
    intro e
    apply rails pr 4 (Or.inr rfl)
    rw [e]
    exact far_symm (pr.far 0 2 (Or.inl rfl))
  obtain ⟨l,r,k⟩ := seven_overlap _ (degree h) (inner pr 6) (inner pr 0)
    (height_sum (girth h) pr.immersed) sep sep'
  refine ⟨l,r,?_⟩
  rintro ⟨i,p⟩ ⟨j,q⟩
  change F i p = F j q ↔ (i,p) = (j,q) ∨ (i = 6 ∧ j = 0 ∧ fit l r p q) ∨
    (i = 0 ∧ j = 6 ∧ fit l r q p)
  constructor
  · intro e
    by_cases eq : (i,p) = (j,q)
    · exact Or.inl eq
    right
    by_cases first : i = 6 ∧ j = 0
    · obtain ⟨rfl,rfl⟩ := first
      exact Or.inl ⟨rfl,rfl,(k _ _).mp e⟩
    by_cases last : i = 0 ∧ j = 6
    · obtain ⟨rfl,rfl⟩ := last
      exact Or.inr ⟨rfl,rfl,(k _ _).mp e.symm⟩
    have ne : i ≠ j ∨ p ≠ q := by
      by_contra! bad
      exact eq (Prod.ext bad.1 bad.2)
    have sep2 : apart (i,p) (j,q) ∨ apart (j,q) (i,p) := by
      change ((i.val < j.val ∧ (i.val + 6 ≠ j.val ∨ p.val + q.val ≠ 4)) ∨
        (i = j ∧ p.val < q.val)) ∨ ((j.val < i.val ∧
        (j.val + 6 ≠ i.val ∨ q.val + p.val ≠ 4)) ∨ (j = i ∧ q.val < p.val))
      omega
    exact (sep2.elim (fun a => sites_distinct (girth h) pr.immersed a e)
      (fun a => sites_distinct (girth h) pr.immersed a e.symm)).elim
  · rintro (e|⟨rfl,rfl,e⟩|⟨rfl,rfl,e⟩)
    · exact congrArg (fun a : Site => F a.1 a.2) e
    · exact (k _ _).mpr e
    · exact ((k _ _).mpr e).symm

lemma projected_color (pr : Projection (Adj R) (Far R) F) (root : (F 0 0).1 = false)
    (a : Site) : (F a.1 a.2).1 = color a := by
  have next (i j : Fin 7) (p q : Fin 5) (e : Step (i,p) (j,q))
      (u : (F i p).1 = color (i,p)) : (F j q).1 = color (j,q) := by
    have t := (pr.edge i p j q e).1
    rw [u] at t
    have v : color (i,p) ≠ color (j,q) := by
      simp only [Step] at e
      by_cases t1 : (i.val+p.val)%2 = 1
      · have t2 : (j.val+q.val)%2 ≠ 1 := by omega
        simp [color,t1,t2]
      · have t2 : (j.val+q.val)%2 = 1 := by omega
        simp [color,t1,t2]
    have bit : ∀ x y z : Bool, x ≠ y → x ≠ z → y = z := by decide
    exact bit _ _ _ t v
  have low (i : Fin 7) : (F i 0).1 = color (i,0) := by
    induction i using Fin.induction with
    | zero => exact root
    | succ i ih => exact next i.castSucc i.succ 0 0 (Or.inr ⟨rfl,Or.inl rfl,Or.inl rfl⟩) ih
  rcases a with ⟨i,p⟩
  change (F i p).1 = color (i,p)
  induction p using Fin.induction with
  | zero => exact low i
  | succ p ih => exact next i i p.castSucc p.succ (Or.inl ⟨rfl,Or.inl rfl⟩) ih

end Cage70.PerfectStrip

namespace Cage70.PerfectStrip
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance
open Cage70.Geometry.GlobalRoot Cage70.MaxRoot

abbrev Perms := Bool → Equiv.Perm V
def renamed (R : Inc) (p : Perms) := relabel R (p false) (p true)
def renamedNode (p : Perms) (x : Node) : Node := (x.1, p x.1 x.2)

theorem renamed_side (R : Inc) (p : Perms) (s : Bool) :
    side (renamed R p) s = relabel (side R s) (p s) (p (!s)) := by
  cases s <;> rfl

theorem renamed_distant (R : Inc) (p : Perms) (s : Bool) (x y : V) :
    distant (side (renamed R p) s) x y ↔ distant (side R s) (p s x) (p s y) := by
  rw [renamed_side]
  exact distant_relabel _ _ _ _ _

theorem renamed_binary {R : Inc} (p : Perms)
    (h : ∀ s (x z : V), (Balance.P (side R s) x z).card ≤ 1)
    (s : Bool) (x z : V) : (Balance.P (side (renamed R p) s) x z).card ≤ 1 := by
  change pointCount (side (renamed R p) s) x z ≤ 1
  rw [renamed_side,pointCount_relabel]
  exact h _ _ _

theorem renamed_adj {R : Inc} {p : Perms} {x y : Node}
    (e : Adj R (renamedNode p x) (renamedNode p y)) : Adj (renamed R p) x y := by
  have flip : ∀ i j : Bool, i ≠ j → (!i) = j := by decide
  refine ⟨e.1,?_⟩
  rw [renamed_side]
  change side R x.1 (p x.1 x.2) (p (!x.1) y.2) = true
  rw [flip _ _ (show x.1 ≠ y.1 from e.1)]
  exact e.2

theorem renamed_far {R : Inc} {p : Perms} {x y : Node}
    (e : Far R (renamedNode p x) (renamedNode p y)) : Far (renamed R p) x y := by
  refine ⟨e.1,(renamed_distant _ _ _ _ _).mpr ?_⟩
  have e' := e.2
  change distant (side R x.1) (p x.1 x.2) (p y.1 y.2) at e'
  rw [← (show x.1 = y.1 from e.1)] at e'
  exact e'

end Cage70.PerfectStrip

namespace Cage70.PerfectStrip
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance
open Cage70.Geometry.GlobalRoot Cage70.MaxRoot Cage70.Strip

def Start (R : Inc) (a b : Bool) : Prop :=
  (∀ i j, Step i j → Adj R (tag a b i) (tag a b j)) ∧
  (∀ i j : Site, i.1.val + 2 = j.1.val →
    (i.2 = 0 ∧ j.2 = 4 ∨ i.2 = 4 ∧ j.2 = 0) → Far R (tag a b i) (tag a b j))

theorem seed_of_projection {R : Inc} {F : Fin 7 → Fin 5 → Node}
    (h : ValidInc 35 R) (perfect : Perfect R)
    (pr : Projection (Adj R) (Far R) F) (root : (F 0 0).1 = false) :
    ∃ (R' : Inc) (a b : Bool), ValidInc 35 R' ∧ Perfect R' ∧ Start R' a b := by
  obtain ⟨a,b,eq⟩ := shape h pr
  obtain ⟨p,hp⟩ := relabel_tags (F := fun i => F i.1 i.2) (projected_color pr root) eq
  have spec (i : Site) : renamedNode p (tag a b i) = F i.1 i.2 := hp i
  refine ⟨renamed R p,a,b,h.perm _ _,renamed_binary p perfect,?_,?_⟩
  · intro i j e
    apply renamed_adj
    rw [spec,spec]
    exact pr.edge _ _ _ _ e
  · intro i j e pos
    apply renamed_far
    rw [spec,spec]
    rcases pos with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v]
    · exact pr.far _ _ (Or.inl e)
    · exact far_symm (pr.far _ _ (Or.inr e))

end Cage70.PerfectStrip

/-! ## Replay for the strip
Packed natural numbers represent finite neighborhoods. Justify the pruning
rules on sets before running the four finite refutations in the kernel. -/
namespace Cage70.Strip.Search
open Finset Erdos64Cage35 Cage70.Geometry.RootDistance

def rowMask (n mat u : ℕ) : ℕ := (mat >>> (n * u)) % (2 ^ n)
def setBit2 (n mat u v : ℕ) : ℕ := mat ||| (1 <<< (n * u + v))
def bitDiff (a b : ℕ) : ℕ := a &&& (a ^^^ b)

def ctzTable37 : ℕ :=
  0x124c850524e56218c29d3df5998d11c43612dc79840381b5c2681000

def ctz34 (bits : ℕ) : ℕ :=
  let p := bits - (bits &&& (bits - 1))
  (ctzTable37 >>> (6 * (p % 37))) % 64

def popLe3 (b : ℕ) : ℕ :=
  if b = 0 then 0 else
    let b1 := b &&& (b - 1)
    if b1 = 0 then 1 else
      let b2 := b1 &&& (b1 - 1)
      if b2 = 0 then 2 else 3

def stepMask (n mat : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, bits =>
    if bits = 0 then 0
    else
      let u := ctz34 bits
      let rest := stepMask n mat fuel (bits &&& (bits - 1))
      if u < n then
        if bits.testBit u then rowMask n mat u ||| rest
        else rest
      else rest

def distForb (n mat1 mat2 v : ℕ) : ℕ :=
  let s1 := rowMask n mat1 v
  let v0 := 1 <<< v
  let s2 := bitDiff (stepMask n mat2 n s1) v0
  let s3 := bitDiff (stepMask n mat1 n s2) s1
  let s4 := bitDiff (stepMask n mat2 n s3) (s2 ||| v0)
  let s5 := bitDiff (stepMask n mat1 n s4) (s1 ||| s3)
  let s6 := bitDiff (stepMask n mat2 n s5) (s2 ||| s4 ||| v0)
  let s7 := stepMask n mat1 n s6
  s1 ||| s3 ||| s5 ||| s7

lemma singleBit (i j : ℕ) : ((1 : ℕ) <<< i).testBit j = (i == j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero, beq_iff_eq]
  omega

lemma rowMask_lt (n mat u : ℕ) : rowMask n mat u < 2 ^ n :=
  Nat.mod_lt _ (Nat.two_pow_pos n)

lemma rowMask_testBit (n mat u v : ℕ) (hv : v < n) :
    (rowMask n mat u).testBit v = mat.testBit (n * u + v) := by
  rw [rowMask, Nat.testBit_mod_two_pow, decide_eq_true hv, Bool.true_and, Nat.testBit_shiftRight]

lemma pos_inj {n u1 v1 u2 v2 : ℕ} (hv1 : v1 < n) (hv2 : v2 < n)
    (h : n * u1 + v1 = n * u2 + v2) : u1 = u2 ∧ v1 = v2 := by
  have hpos : 0 < n := by omega
  have hmod := congrArg (fun x => x % n) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt hv2] at hmod
  have hdiv := congrArg (fun x => x / n) h
  simp only [Nat.mul_add_div hpos, Nat.div_eq_of_lt hv1, Nat.div_eq_of_lt hv2, Nat.add_zero] at hdiv
  exact ⟨hdiv, hmod⟩

lemma setBit2_rowMask {n mat u v x y : ℕ} (hv : v < n) (hy : y < n) :
    (rowMask n (setBit2 n mat u v) x).testBit y =
      ((rowMask n mat x).testBit y || decide (x = u ∧ y = v)) := by
  rw [rowMask_testBit n _ x y hy, setBit2, Nat.testBit_or, singleBit, rowMask_testBit n _ x y hy]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := pos_inj hv hy h
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma bitDiff_testBit_imp {a b i : ℕ} (h : (bitDiff a b).testBit i = true) :
    a.testBit i = true := by
  rw [bitDiff, Nat.testBit_and, Bool.and_eq_true] at h
  exact h.1

lemma testBit_and_sub_one {b n : ℕ} (hb : b ≠ 0) (hlt : b < 2 ^ n) :
    ∃ k < n, b.testBit k = true ∧
      ∀ j : ℕ, (b &&& (b - 1)).testBit j = if j = k then false else b.testBit j := by
  classical
  have hex : ∃ i, b.testBit i = true := by
    by_contra hall
    apply hb
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    cases hi : b.testBit i
    · rfl
    · exact (hall ⟨i, hi⟩).elim
  let k := Nat.find hex
  have hk : b.testBit k = true := Nat.find_spec hex
  have hk_lt : k < n := by
    by_contra hge
    have h1 : b < 2 ^ k := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : b.testBit k = false := Nat.testBit_lt_two_pow h1
    rw [hk] at h2
    cases h2
  have hmod0 : b % 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hj : j < k
    · have hfalse : b.testBit j = false := by
        cases hbj : b.testBit j
        · rfl
        · exact (Nat.find_min hex hj hbj).elim
      simp [hj, hfalse]
    · simp [hj]
  set q := b / 2 ^ k with hq_def
  have hbq : b = 2 ^ k * q := by
    have := Nat.div_add_mod b (2 ^ k)
    rw [← hq_def, hmod0] at this
    omega
  have hqodd : q % 2 = 1 := by
    have h1 := hk
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← hq_def] at h1
    exact h1
  have hpos2k : 0 < 2 ^ k := Nat.two_pow_pos k
  have hbsub : b - 1 = 2 ^ k * (q - 1) + (2 ^ k - 1) := by
    have hq1 : 1 ≤ q := by
      rw [← Nat.div_add_mod q 2, hqodd]
      exact Nat.le_add_left 1 _
    have h1 : 2 ^ k * q = 2 ^ k * (q - 1) + 2 ^ k := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hq1]
    omega
  have hdiv_sub : (b - 1) / 2 ^ k = q - 1 := by
    rw [hbsub, Nat.mul_add_div hpos2k, Nat.div_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k),
      Nat.add_zero]
  refine ⟨k, hk_lt, hk, fun j => ?_⟩
  rw [Nat.testBit_and]
  by_cases hjlt : j < k
  · have hbj : b.testBit j = false := by
      cases h1 : b.testBit j
      · rfl
      · exact (Nat.find_min hex hjlt h1).elim
    simp [hbj, show j ≠ k by omega]
  · by_cases hjeq : j = k
    · subst hjeq
      have hsubk : (b - 1).testBit k = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_sub]
        simp [show (q - 1) % 2 ≠ 1 by omega]
      rw [hsubk, Bool.and_false, if_pos rfl]
    · have hgt : k < j := by omega
      let d := j - k - 1
      have hdiv1 : (b - 1) / 2 ^ j = (q - 1) / 2 ^ (d + 1) := by
        rw [show j = k + (d + 1) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv_sub]
      have hdiv2 : b / 2 ^ j = q / 2 ^ (d + 1) := by
        rw [show j = k + (d + 1) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← hq_def]
      have hqdiv2 : (q - 1) / 2 = q / 2 := by
        have hq_eq : q - 1 = 2 * (q / 2) := by
          conv_lhs => rw [← Nat.div_add_mod q 2, hqodd]
          exact Nat.add_sub_cancel (2 * (q / 2)) 1
        rw [hq_eq, Nat.mul_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      have hdiv_eq : (q - 1) / 2 ^ (d + 1) = q / 2 ^ (d + 1) := by
        rw [show d + 1 = 1 + d by omega, Nat.pow_add, Nat.pow_one,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hqdiv2]
      have htest : (b - 1).testBit j = b.testBit j := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          hdiv1, hdiv2, hdiv_eq]
      simp [htest, hjeq]

lemma card_bits_and_sub_one {b n : ℕ} (hb : b ≠ 0) (hlt : b < 2 ^ n) :
    ((univ : Finset (Fin n)).filter (fun i => (b &&& (b - 1)).testBit i.val = true)).card + 1 =
      ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).card := by
  obtain ⟨k, hk_lt, hk, hbits⟩ := testBit_and_sub_one hb hlt
  let kf : Fin n := ⟨k, hk_lt⟩
  have heq : (univ : Finset (Fin n)).filter (fun i => (b &&& (b - 1)).testBit i.val = true) =
      ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).erase kf := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_erase, hbits i.val]
    by_cases hi : i = kf
    · subst hi; simp [kf]
    · have hne : i.val ≠ k := fun e => hi (Fin.ext e)
      simp [hi, hne]
  have hmem : kf ∈ (univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true) :=
    mem_filter.mpr ⟨mem_univ _, hk⟩
  rw [heq, Finset.card_erase_of_mem hmem]
  have hpos : 0 < ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).card :=
    Finset.card_pos.mpr ⟨kf, hmem⟩
  omega

lemma card_bits_zero (n : ℕ) :
    ((univ : Finset (Fin n)).filter (fun i => (0 : ℕ).testBit i.val = true)).card = 0 := by
  simp

lemma popLe3_eq_min {b n : ℕ} (hlt : b < 2 ^ n) :
    popLe3 b = min 3 ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).card := by
  let c := ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).card
  change popLe3 b = min 3 c
  unfold popLe3
  by_cases h0 : b = 0
  · subst h0; simp [c, card_bits_zero]
  · simp only [h0, ↓reduceIte]
    have hlt1 : b &&& (b - 1) < 2 ^ n := lt_of_le_of_lt Nat.and_le_left hlt
    have hc1 := card_bits_and_sub_one h0 hlt
    by_cases h1 : b &&& (b - 1) = 0
    · simp only [h1, ↓reduceIte]
      rw [h1, card_bits_zero] at hc1
      change 1 = min 3 c; omega
    · simp only [h1, ↓reduceIte]
      have hc2 := card_bits_and_sub_one h1 hlt1
      by_cases h2 : (b &&& (b - 1)) &&& ((b &&& (b - 1)) - 1) = 0
      · simp only [h2, ↓reduceIte]
        rw [h2, card_bits_zero] at hc2
        change 2 = min 3 c; omega
      · simp only [h2, ↓reduceIte]
        have hlt2 : (b &&& (b - 1)) &&& ((b &&& (b - 1)) - 1) < 2 ^ n :=
          lt_of_le_of_lt Nat.and_le_left hlt1
        have hc3 := card_bits_and_sub_one h2 hlt2
        change 3 = min 3 c; omega

lemma stepMask_sound (n mat fuel bits v : ℕ)
    (hv : (stepMask n mat fuel bits).testBit v = true) :
    ∃ u < n, bits.testBit u = true ∧ (rowMask n mat u).testBit v = true := by
  induction fuel generalizing bits with
  | zero => simp [stepMask] at hv
  | succ fuel ih =>
    unfold stepMask at hv
    by_cases hb : bits = 0
    · simp [hb] at hv
    · simp only [hb, ↓reduceIte] at hv
      by_cases hu : ctz34 bits < n
      · simp only [hu, ↓reduceIte] at hv
        by_cases hbit : bits.testBit (ctz34 bits) = true
        · rw [if_pos hbit, Nat.testBit_or, Bool.or_eq_true] at hv
          rcases hv with hrow | hrest
          · exact ⟨ctz34 bits, hu, hbit, hrow⟩
          · obtain ⟨w, hw_lt, hw_bit, hw_row⟩ := ih _ hrest
            rw [Nat.testBit_and, Bool.and_eq_true] at hw_bit
            exact ⟨w, hw_lt, hw_bit.1, hw_row⟩
        · rw [if_neg hbit] at hv
          obtain ⟨w, hw_lt, hw_bit, hw_row⟩ := ih _ hv
          rw [Nat.testBit_and, Bool.and_eq_true] at hw_bit
          exact ⟨w, hw_lt, hw_bit.1, hw_row⟩
      · simp only [hu, ↓reduceIte] at hv
        obtain ⟨w, hw_lt, hw_bit, hw_row⟩ := ih _ hv
        rw [Nat.testBit_and, Bool.and_eq_true] at hw_bit
        exact ⟨w, hw_lt, hw_bit.1, hw_row⟩

lemma no_walk3 {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {A : Fin n → Fin n → Bool} (hsub : ∀ x z, A x z = true → R x z = true)
    {p p1 l1 l : Fin n} (hR : R p l = true) (hno : A p l = false)
    (e1 : A p l1 = true) (e2 : A p1 l1 = true) (e3 : A p1 l = true) : False := by
  have hl : l1 ≠ l := fun e => by subst e; rw [hno] at e1; cases e1
  have hp : p ≠ p1 := fun e => by subst e; rw [hno] at e3; cases e3
  exact h.no_4cycle hp hl (hsub _ _ e1) (hsub _ _ e2) hR (hsub _ _ e3)

lemma no_walk5 {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {A : Fin n → Fin n → Bool} (hsub : ∀ x z, A x z = true → R x z = true)
    {p p1 p2 l1 l2 l : Fin n} (hR : R p l = true) (hno : A p l = false)
    (e1 : A p l1 = true) (e2 : A p1 l1 = true) (e3 : A p1 l2 = true)
    (e4 : A p2 l2 = true) (e5 : A p2 l = true) : False := by
  have hp2 : p ≠ p2 := fun e => by subst e; rw [hno] at e5; cases e5
  by_cases hp1 : p = p1
  · subst hp1; exact no_walk3 h hsub hR hno e3 e4 e5
  · by_cases hl2 : l2 = l
    · subst hl2; exact no_walk3 h hsub hR hno e1 e2 e3
    · by_cases hp12 : p1 = p2
      · subst hp12; exact no_walk3 h hsub hR hno e1 e2 e5
      · by_cases hl12 : l1 = l2
        · subst hl12; exact no_walk3 h hsub hR hno e1 e4 e5
        · exact h.no_6cycle hp1 hp2 hp12 hl12
            (hsub _ _ e1) (hsub _ _ e2) (hsub _ _ e3) (hsub _ _ e4) (hsub _ _ e5) hR

lemma no_walk7 {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {A : Fin n → Fin n → Bool} (hsub : ∀ x z, A x z = true → R x z = true)
    {p p1 p2 p3 l1 l2 l3 l : Fin n} (hR : R p l = true) (hno : A p l = false)
    (e1 : A p l1 = true) (e2 : A p1 l1 = true) (e3 : A p1 l2 = true) (e4 : A p2 l2 = true)
    (e5 : A p2 l3 = true) (e6 : A p3 l3 = true) (e7 : A p3 l = true) : False := by
  by_cases hp1 : p = p1
  · subst hp1; exact no_walk5 h hsub hR hno e3 e4 e5 e6 e7
  · by_cases hp2 : p = p2
    · subst hp2; exact no_walk3 h hsub hR hno e5 e6 e7
    · by_cases hp3 : p = p3
      · subst hp3; rw [hno] at e7; cases e7
      · by_cases hp12 : p1 = p2
        · subst hp12; exact no_walk5 h hsub hR hno e1 e2 e5 e6 e7
        · by_cases hp13 : p1 = p3
          · subst hp13; exact no_walk3 h hsub hR hno e1 e2 e7
          · by_cases hp23 : p2 = p3
            · subst hp23; exact no_walk5 h hsub hR hno e1 e2 e3 e4 e7
            · exact h.no_8cycle hp2 hp1 (Ne.symm hp12) hp3 hp23 hp13
                (hsub _ _ e1) (hsub _ _ e2) (hsub _ _ e3) (hsub _ _ e4)
                (hsub _ _ e5) (hsub _ _ e6) (hsub _ _ e7) hR

lemma distForb_sound {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {mat1 mat2 : ℕ}
    (hsub : ∀ x z : Fin n, (rowMask n mat1 x.val).testBit z.val = true → R x z = true)
    (hsym : ∀ x z : Fin n, (rowMask n mat1 x.val).testBit z.val = (rowMask n mat2 z.val).testBit x.val)
    {p l : Fin n} (hR : R p l = true) (hno : (rowMask n mat1 p.val).testBit l.val = false)
    (hdf : (distForb n mat1 mat2 p.val).testBit l.val = true) : False := by
  let A : Fin n → Fin n → Bool := fun x z => (rowMask n mat1 x.val).testBit z.val
  have hA1 : ∀ x z : Fin n, (rowMask n mat1 x.val).testBit z.val = true → A x z = true :=
    fun _ _ hx => hx
  have hA2 : ∀ z x : Fin n, (rowMask n mat2 z.val).testBit x.val = true → A x z = true :=
    fun z x hx => (hsym x z).trans hx
  unfold distForb at hdf
  simp only [Nat.testBit_or, Bool.or_eq_true] at hdf
  rcases hdf with ((h1 | h3) | h5) | h7
  · rw [hno] at h1; cases h1
  · have h3' := bitDiff_testBit_imp h3
    obtain ⟨p1, hp1, h2, e3⟩ := stepMask_sound n mat1 n _ l.val h3'
    have h2' := bitDiff_testBit_imp h2
    obtain ⟨l1, hl1, e1, e2⟩ := stepMask_sound n mat2 n _ p1 h2'
    exact no_walk3 h hsub hR hno
      (hA1 p ⟨l1, hl1⟩ e1) (hA2 ⟨l1, hl1⟩ ⟨p1, hp1⟩ e2) (hA1 ⟨p1, hp1⟩ l e3)
  · have h5' := bitDiff_testBit_imp h5
    obtain ⟨p2, hp2, h4, e5⟩ := stepMask_sound n mat1 n _ l.val h5'
    have h4' := bitDiff_testBit_imp h4
    obtain ⟨l2, hl2, h3, e4⟩ := stepMask_sound n mat2 n _ p2 h4'
    have h3' := bitDiff_testBit_imp h3
    obtain ⟨p1, hp1, h2, e3⟩ := stepMask_sound n mat1 n _ l2 h3'
    have h2' := bitDiff_testBit_imp h2
    obtain ⟨l1, hl1, e1, e2⟩ := stepMask_sound n mat2 n _ p1 h2'
    exact no_walk5 h hsub hR hno
      (hA1 p ⟨l1, hl1⟩ e1) (hA2 ⟨l1, hl1⟩ ⟨p1, hp1⟩ e2) (hA1 ⟨p1, hp1⟩ ⟨l2, hl2⟩ e3)
      (hA2 ⟨l2, hl2⟩ ⟨p2, hp2⟩ e4) (hA1 ⟨p2, hp2⟩ l e5)
  · obtain ⟨p3, hp3, h6, e7⟩ := stepMask_sound n mat1 n _ l.val h7
    have h6' := bitDiff_testBit_imp h6
    obtain ⟨l3, hl3, h5, e6⟩ := stepMask_sound n mat2 n _ p3 h6'
    have h5' := bitDiff_testBit_imp h5
    obtain ⟨p2, hp2, h4, e5⟩ := stepMask_sound n mat1 n _ l3 h5'
    have h4' := bitDiff_testBit_imp h4
    obtain ⟨l2, hl2, h3, e4⟩ := stepMask_sound n mat2 n _ p2 h4'
    have h3' := bitDiff_testBit_imp h3
    obtain ⟨p1, hp1, h2, e3⟩ := stepMask_sound n mat1 n _ l2 h3'
    have h2' := bitDiff_testBit_imp h2
    obtain ⟨l1, hl1, e1, e2⟩ := stepMask_sound n mat2 n _ p1 h2'
    exact no_walk7 h hsub hR hno
      (hA1 p ⟨l1, hl1⟩ e1) (hA2 ⟨l1, hl1⟩ ⟨p1, hp1⟩ e2) (hA1 ⟨p1, hp1⟩ ⟨l2, hl2⟩ e3)
      (hA2 ⟨l2, hl2⟩ ⟨p2, hp2⟩ e4) (hA1 ⟨p2, hp2⟩ ⟨l3, hl3⟩ e5)
      (hA2 ⟨l3, hl3⟩ ⟨p3, hp3⟩ e6) (hA1 ⟨p3, hp3⟩ l e7)

def mask (x : V) := (1 : ℕ) <<< x.val

def bits (b : ℕ) : Finset V := univ.filter (fun i => b.testBit i.val = true)

@[simp] theorem mem_bits {x : V} {b : ℕ} :
    x ∈ bits b ↔ b.testBit x.val = true := by simp [bits]

@[simp] theorem mem_mask {x y : V} : y ∈ bits (mask x) ↔ y = x := by
  rw [mem_bits, mask, singleBit, beq_iff_eq, Fin.val_inj]
  exact eq_comm

theorem hit {x : V} {a b : ℕ} (p : x ∈ bits a) (q : x ∈ bits b) :
    a &&& b ≠ 0 := by
  have bit : (a &&& b).testBit x.val = true := by
    rw [Nat.testBit_and, mem_bits.mp p, mem_bits.mp q]
    rfl
  intro h
  simp [h] at bit

theorem hit_and {x : V} {a b : ℕ} (p : x ∈ bits a) (q : x ∈ bits b) :
    x ∈ bits (a &&& b) := by
  rw [mem_bits, Nat.testBit_and, mem_bits.mp p, mem_bits.mp q]
  rfl

theorem hit_or {x : V} {a b : ℕ} :
    x ∈ bits (a ||| b) ↔ x ∈ bits a ∨ x ∈ bits b := by
  simp only [mem_bits, Nat.testBit_or, Bool.or_eq_true]

theorem hit_diff {x : V} {a b : ℕ} :
    x ∈ bits (bitDiff a b) ↔ x ∈ bits a ∧ x ∉ bits b := by
  simp only [mem_bits, bitDiff, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit x.val <;> cases b.testBit x.val <;> decide

theorem subset_bits {a b : ℕ} (h : bitDiff a b = 0) :
    bits a ⊆ bits b := by
  intro x hx
  by_contra hy
  have m := hit_diff.mpr ⟨hx,hy⟩
  simp [h] at m

def cap : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, b => if b = 0 then 0 else 1 + cap n (b &&& (b-1))

theorem cap_eq (n : ℕ) {b : ℕ} (h : b < 2^35) :
    cap n b = min n (bits b).card := by
  induction n generalizing b with
  | zero => simp [cap]
  | succ n ih =>
    rw [cap]
    by_cases hb : b = 0
    · subst b
      simp [bits]
    · rw [if_neg hb, ih (lt_of_le_of_lt Nat.and_le_left h)]
      have eq := card_bits_and_sub_one hb h
      change (bits (b &&& (b-1))).card + 1 = (bits b).card at eq
      omega

end Cage70.Strip.Search

namespace Cage70.Strip.Search
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip Finset

structure Table where
  pt : ℕ := 0
  ln : ℕ := 0

def Table.get (a : Table) (s : Bool) : ℕ := if s then a.ln else a.pt

def Table.row (a : Table) (s : Bool) (x : V) := rowMask 35 (a.get s) x.val

def Table.put (a : Table) (s : Bool) (x y : V) : Table :=
  if s then ⟨a.pt, setBit2 35 a.ln x.val y.val⟩
  else ⟨setBit2 35 a.pt x.val y.val, a.ln⟩

theorem Table.put_iff (a : Table) (s : Bool) (x y : V) (t : Bool) (i j : V) :
    j ∈ bits ((a.put s x y).row t i) ↔
    j ∈ bits (a.row t i) ∨ t = s ∧ i = x ∧ j = y := by
  by_cases e : t = s
  · subst t
    have eq : (a.put s x y).get s = setBit2 35 (a.get s) x.val y.val := by
      cases s <;> rfl
    simp only [Table.row, eq, mem_bits, setBit2_rowMask y.isLt j.isLt,
      Bool.or_eq_true, decide_eq_true_eq, Fin.val_inj, true_and]
  · have eq : (a.put s x y).get t = a.get t := by
      cases s <;> cases t <;> first | rfl | exact (e rfl).elim
    simp only [Table.row,eq,e,false_and,or_false]

def Table.addI (a : Table) (s : Bool) (x y : V) : Table :=
  (a.put s x y).put (!s) y x

def Table.addD (a : Table) (s : Bool) (x y : V) : Table :=
  (a.put s x y).put s y x

def Admissible (a : Table) (P : Bool → V → V → Prop) :=
  ∀ s x y, y ∈ bits (a.row s x) → P s x y

theorem Admissible.put {a : Table} {P : Bool → V → V → Prop} (h : Admissible a P)
    {s : Bool} {x y : V} (hxy : P s x y) : Admissible (a.put s x y) P := by
  intro t i j hbit
  rcases (Table.put_iff _ _ _ _ _ _ _).mp hbit with old | ⟨rfl,rfl,rfl⟩
  · exact h _ _ _ old
  · exact hxy

def SymmI (a : Table) := ∀ s x y,
  y ∈ bits (a.row s x) ↔ x ∈ bits (a.row (!s) y)

theorem SymmI.add {a : Table} (h : SymmI a) (s : Bool) (x y : V) :
    SymmI (a.addI s x y) := by
  intro t i j
  simp only [Table.addI, Table.put_iff]
  rw [h t i j]
  cases t <;> cases s <;> simp [and_comm]

structure Data where
  g : Table := {}
  ban : Table := {}
  req : Table := {}
  cut : Table := {}

def Binary (R : Inc) := ∀ s (x z : V), (Balance.P (side R s) x z).card ≤ 1

structure Ok (R : Inc) (q : Data) : Prop where
  valid : ValidInc 35 R
  binary : Binary R
  edges : Admissible q.g (fun s x y => side R s x y = true)
  banned : Admissible q.ban (fun s x y => side R s x y ≠ true)
  far : Admissible q.req (fun s x y => distant (side R s) x y)
  near : Admissible q.cut (fun s x y => ¬ distant (side R s) x y)
  symm : SymmI q.g

variable {R : Inc} {q : Data} {s : Bool} {x y : V}

theorem rev_distant (e : distant (side R s) x y) : distant (side R s) y x :=
  (far_symm (R := R) (p := (s,x)) (q := (s,y)) ⟨rfl,e⟩).2

theorem Ok.addI (h : Ok R q) (e : side R s x y = true) :
    Ok R {q with g := q.g.addI s x y} := by
  have rev : side R (!s) y x = true := by rw [side_flip]; exact e
  exact {h with edges := (h.edges.put e).put rev, symm := h.symm.add s x y}

theorem Ok.addBan (h : Ok R q) (e : side R s x y ≠ true) :
    Ok R {q with ban := q.ban.addI s x y} := by
  have rev : side R (!s) y x ≠ true := by rw [side_flip]; exact e
  exact {h with banned := (h.banned.put e).put rev}

theorem Ok.addD (h : Ok R q) (e : distant (side R s) x y) :
    Ok R {q with req := q.req.addD s x y} :=
  {h with far := (h.far.put e).put (rev_distant e)}

theorem Ok.addCut (h : Ok R q) (e : ¬ distant (side R s) x y) :
    Ok R {q with cut := q.cut.addD s x y} :=
  {h with near := (h.near.put e).put (fun d => e (rev_distant d))}

end Cage70.Strip.Search

namespace Cage70.Strip.Search
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip Finset

variable {R : Inc} {q : Data} {s : Bool} {x y : V}

def support (f : V → Bool) : List V → ℕ
  | [] => 0
  | x::xs => if f x then mask x ||| support f xs else support f xs

theorem support_iff {f : V → Bool} {xs : List V} :
    x ∈ bits (support f xs) ↔ x ∈ xs ∧ f x = true := by
  induction xs with
  | nil => simp [support]
  | cons y ys ih =>
    rw [support]
    split
    · rw [hit_or, mem_mask, ih, List.mem_cons]
      grind
    · rw [ih, List.mem_cons]
      grind

def neighbors (R : Inc) (s : Bool) (x : V) : Finset V :=
  univ.filter (fun y => side R s x y = true)

def outside (R : Inc) (s : Bool) (x : V) : Finset V :=
  univ.filter (fun y => distant (side R s) x y)

theorem Ok.neighbors_card (h : Ok R q) (s : Bool) (x : V) :
    (neighbors R s x).card = 3 := (side_valid h.valid s).rows x

theorem Ok.outside_card (h : Ok R q) (s : Bool) (x : V) :
    (outside R s x).card = 4 := distant_card (side_valid h.valid s) x

theorem Ok.subG (h : Ok R q) (s : Bool) (x : V) :
    bits (q.g.row s x) ⊆ neighbors R s x :=
  fun y hy => mem_filter.mpr ⟨mem_univ _, h.edges s x y hy⟩

theorem Ok.subA (h : Ok R q) (s : Bool) (x : V) :
    bits (q.req.row s x) ⊆ outside R s x :=
  fun y hy => mem_filter.mpr ⟨mem_univ _, h.far s x y hy⟩

def Table.full (t : Table) (s : Bool) (x : V) : Bool :=
  decide (popLe3 (t.row s x) = 3)

def Table.room (t : Table) (s : Bool) : ℕ :=
  support (fun x => !(t.full s x)) (List.finRange 35)

theorem Ok.space (h : Ok R q) (e : side R s x y = true)
    (miss : y ∉ bits (q.g.row s x)) : q.g.full s x = false := by
  have strict : bits (q.g.row s x) ⊂ neighbors R s x :=
    ⟨h.subG s x,fun bad => miss (bad (mem_filter.mpr ⟨mem_univ _,e⟩))⟩
  have lt := card_lt_card strict
  rw [h.neighbors_card s x] at lt
  have hlt : q.g.row s x < 2^35 := rowMask_lt _ _ _
  rw [Table.full, popLe3_eq_min hlt]
  change decide (min 3 (bits (q.g.row s x)).card = 3) = false
  exact decide_eq_false (by omega)

def Data.upper (q : Data) (s : Bool) (x : V) : ℕ :=
  let old := q.g.row s x
  if q.g.full s x then old else
    (old ||| bitDiff (q.g.room (!s))
      (q.ban.row s x ||| distForb 35 (q.g.get s) (q.g.get (!s)) x.val)) % 2^35

theorem upper_lt (q : Data) (s : Bool) (x : V) : q.upper s x < 2^35 := by
  unfold Data.upper
  dsimp only
  split
  · exact rowMask_lt _ _ _
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem bits_mod {a : ℕ} : x ∈ bits (a % 2^35) ↔ x ∈ bits a := by
  rw [mem_bits, Nat.testBit_mod_two_pow, decide_eq_true x.isLt, Bool.true_and, mem_bits]

theorem Ok.subU (h : Ok R q) (s : Bool) (x : V) :
    neighbors R s x ⊆ bits (q.upper s x) := by
  intro y hy
  have edge := (mem_filter.mp hy).2
  by_cases old : y ∈ bits (q.g.row s x)
  · unfold Data.upper
    dsimp only
    split
    · exact old
    · exact bits_mod.mpr (hit_or.mpr (Or.inl old))
  have rev : side R (!s) y x = true := by rw [side_flip]; exact edge
  have miss : x ∉ bits (q.g.row (!s) y) := mt (h.symm s x y).mpr old
  have room : y ∈ bits (q.g.room (!s)) := by
    apply support_iff.mpr
    exact ⟨List.mem_finRange _, by rw [h.space rev miss]; rfl⟩
  have absent : y ∉ bits (distForb 35 (q.g.get s) (q.g.get (!s)) x.val) := by
    intro hr
    have sub : ∀ i j : V, (rowMask 35 (q.g.get s) i.val).testBit j.val = true →
        side R s i j = true := fun i j v => h.edges s i j (mem_bits.mpr v)
    have sym : ∀ i j : V, (rowMask 35 (q.g.get s) i.val).testBit j.val =
        (rowMask 35 (q.g.get (!s)) j.val).testBit i.val := by
      intro i j
      exact Bool.eq_iff_iff.mpr (mem_bits.symm.trans ((h.symm s i j).trans mem_bits))
    have no : (rowMask 35 (q.g.get s) x.val).testBit y.val = false := by
      apply Bool.eq_false_iff.mpr
      exact fun eq => old (mem_bits.mpr eq)
    exact distForb_sound (side_valid h.valid s) sub sym edge no (mem_bits.mp hr)
  simp only [Data.upper, h.space edge old, Bool.false_eq_true, ↓reduceIte]
  apply bits_mod.mpr
  apply hit_or.mpr
  right
  refine hit_diff.mpr ⟨room,?_⟩
  intro z
  exact (hit_or.mp z).elim (fun hz => h.banned s x y hz edge) absent

def Table.two (g : Table) (s : Bool) (x : V) : ℕ :=
  stepMask 35 (g.get (!s)) 35 (g.row s x)

theorem Ok.two (h : Ok R q) (b : y ∈ bits (q.g.two s x)) :
    x = y ∨ linked (side R s) x y := by
  by_cases eq : x = y
  · exact Or.inl eq
  obtain ⟨k, hk, hx, hy⟩ := stepMask_sound 35 (q.g.get (!s)) 35 (q.g.row s x)
    y.val (mem_bits.mp b)
  let l : V := ⟨k,hk⟩
  have rev : side R (!s) l y = true := h.edges (!s) l y (mem_bits.mpr hy)
  rw [side_flip] at rev
  exact Or.inr ⟨eq,l,h.edges s x l (mem_bits.mpr hx),rev⟩

def Data.possible (q : Data) (s : Bool) (x : V) : ℕ :=
  let same := q.g.two s x
  let four := stepMask 35 (q.g.get (!s)) 35 (stepMask 35 (q.g.get s) 35 same)
  bitDiff (2^35-1) (mask x ||| same ||| four ||| q.cut.row s x)

theorem possible_lt (q : Data) (s : Bool) (x : V) : q.possible s x < 2^35 := by
  unfold Data.possible bitDiff
  exact lt_of_le_of_lt Nat.and_le_left (by omega)

theorem Ok.subP (h : Ok R q) (s : Bool) (x : V) :
    outside R s x ⊆ bits (q.possible s x) := by
  intro y hy
  have hd := (mem_filter.mp hy).2
  have noTwo : y ∉ bits (q.g.two s x) := fun b => (h.two b).elim hd.1 hd.2.1
  have room : y ∈ bits (2^35-1) := by
    rw [mem_bits]
    exact (by decide +kernel : ∀ y : V, (2^35-1 : ℕ).testBit y.val = true) y
  refine hit_diff.mpr ⟨room, ?_⟩
  intro bad
  rcases hit_or.mp bad with bad | blocked
  · rcases hit_or.mp bad with bad | four
    · exact (hit_or.mp bad).elim (fun b => hd.1 (mem_mask.mp b).symm) noTwo
    · obtain ⟨l,hl,mid,last⟩ := stepMask_sound 35 (q.g.get (!s)) 35
        (stepMask 35 (q.g.get s) 35 (q.g.two s x)) y.val (mem_bits.mp four)
      obtain ⟨k,hk,early,next⟩ := stepMask_sound 35 (q.g.get s) 35 (q.g.two s x) l mid
      let m : V := ⟨k,hk⟩
      let z : V := ⟨l,hl⟩
      have left := h.two (s := s) (x := x) (y := m) (mem_bits.mpr early)
      have rev : side R (!s) z y = true := h.edges (!s) z y (mem_bits.mpr last)
      rw [side_flip] at rev
      by_cases eq : m = y
      · exact noTwo (eq ▸ (mem_bits.mpr early : m ∈ bits (q.g.two s x)))
      have right : linked (side R s) m y := ⟨eq,z,h.edges s m z (mem_bits.mpr next),rev⟩
      exact left.elim (fun e => hd.2.1 (e.symm ▸ right)) (fun a => hd.2.2 m ⟨a,right⟩)
  · exact h.near s x y blocked hd

end Cage70.Strip.Search

namespace Cage70.Strip.Search
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip Finset

variable {R : Inc} {q : Data} {s : Bool} {x y z b : V}

def Data.low (q : Data) (s : Bool) (x z : V) : ℕ :=
  q.req.row s x &&& q.g.row (!s) z

def Data.high (q : Data) (s : Bool) (x z : V) : ℕ :=
  q.upper s x &&& q.possible (!s) z

theorem Ok.low (h : Ok R q) (s : Bool) (x z : V) :
    bits (q.low s x z) ⊆ Balance.P (side R s) x z := by
  intro y hy
  rw [Data.low, mem_bits, Nat.testBit_and, Bool.and_eq_true] at hy
  have rev := h.edges (!s) z y (mem_bits.mpr hy.2)
  change side R (!s) z y = true at rev
  rw [side_flip] at rev
  exact mem_filter.mpr ⟨mem_univ _, h.far s x y (mem_bits.mpr hy.1), rev⟩

theorem Ok.high (h : Ok R q) (s : Bool) (x z : V) :
    Balance.L (side R s) x z ⊆ bits (q.high s x z) := by
  intro b hb
  obtain ⟨edge,far⟩ := (mem_filter.mp hb).2
  have d : distant (side R (!s)) b z := by rw [side_flip]; exact far
  exact hit_and (h.subU s x (mem_filter.mpr ⟨mem_univ _,edge⟩))
    (h.subP (!s) z (mem_filter.mpr ⟨mem_univ _,rev_distant d⟩))

theorem bits_nonempty {a : ℕ} (lt : a < 2^35) (ne : a ≠ 0) : (bits a).Nonempty := by
  have eq := card_bits_and_sub_one ne lt
  apply card_pos.mp
  change (bits (a &&& (a-1))).card + 1 = (bits a).card at eq
  omega

theorem low_lt (q : Data) (s : Bool) (x z : V) : q.low s x z < 2^35 :=
  lt_of_le_of_lt Nat.and_le_left (rowMask_lt _ _ _)

theorem Ok.noExtra (h : Ok R q)
    (blocked : q.high s x z = 0 ∨ bitDiff (q.low s x z) (mask y) ≠ 0) :
    ¬ (distant (side R s) x y ∧ side R s y z = true) := by
  intro both
  have mem : y ∈ Balance.P (side R s) x z := mem_filter.mpr ⟨mem_univ _,both⟩
  rcases blocked with none | another
  · have sub := h.high s x z
    rw [none] at sub
    have p := card_pos.mpr (show (Balance.P (side R s) x z).Nonempty from ⟨y,mem⟩)
    rw [Balance.balance (side_valid h.valid s)] at p
    obtain ⟨l,hl⟩ := card_pos.mp p
    have zero := sub hl
    simp [bits] at zero
  · have lt : bitDiff (q.low s x z) (mask y) < 2^35 :=
      lt_of_le_of_lt Nat.and_le_left (low_lt _ _ _ _)
    obtain ⟨u,hu⟩ := bits_nonempty lt another
    obtain ⟨low,miss⟩ := hit_diff.mp hu
    exact miss (mem_mask.mpr (card_le_one.mp (h.binary s x z) u (h.low s x z low) y mem))

theorem Ok.forceWitness (h : Ok R q)
    (lower : q.low s x z ≠ 0) (single : bitDiff (q.high s x z) (mask b) = 0) :
    side R s x b = true ∧ distant (side R (!s)) z b := by
  obtain ⟨u,hu⟩ := bits_nonempty (low_lt _ _ _ _) lower
  have pos := card_pos.mpr (show (Balance.P (side R s) x z).Nonempty from
    ⟨u,h.low s x z hu⟩)
  rw [Balance.balance (side_valid h.valid s)] at pos
  obtain ⟨w,hw⟩ := card_pos.mp pos
  have eq : w = b := mem_mask.mp (subset_bits single (h.high s x z hw))
  subst w
  obtain ⟨edge,d⟩ := (mem_filter.mp hw).2
  have far : distant (side R (!s)) b z := by rw [side_flip]; exact d
  exact ⟨edge,rev_distant far⟩

def Data.followUpper (q : Data) (s : Bool) (row : ℕ) : List V → ℕ
  | [] => 0
  | x::xs =>
    let rest := q.followUpper s row xs
    if row.testBit x.val then q.upper (!s) x ||| rest else rest

theorem follow_mem {l : List V} {r : ℕ} (inl : z ∈ l) (first : z ∈ bits r)
    (second : y ∈ bits (q.upper (!s) z)) : y ∈ bits (q.followUpper s r l) := by
  induction l with
  | nil => simp at inl
  | cons u us ih =>
    rw [List.mem_cons] at inl
    rw [Data.followUpper]
    rcases inl with eq | tail
    · subst u
      rw [if_pos (mem_bits.mp first)]
      exact hit_or.mpr (Or.inl second)
    · split
      · exact hit_or.mpr (Or.inr (ih tail))
      · exact ih tail

def Data.ball (q : Data) (s : Bool) (x : V) : ℕ :=
  mask x ||| q.followUpper s (q.upper s x) (List.finRange 35)

theorem Ok.inBall (h : Ok R q) (a : linked (side R s) x y) : y ∈ bits (q.ball s x) := by
  obtain ⟨_,l,first,second⟩ := a
  have rev : side R (!s) l y = true := by rw [side_flip]; exact second
  have u := h.subU s x (show l ∈ neighbors R s x from mem_filter.mpr ⟨mem_univ _,first⟩)
  have v := h.subU (!s) l (show y ∈ neighbors R (!s) l from mem_filter.mpr ⟨mem_univ _,rev⟩)
  exact hit_or.mpr (Or.inr (follow_mem (List.mem_finRange _) u v))

def Data.missing (q : Data) (s : Bool) (x y : V) : Bool :=
  q.ball s x &&& q.ball s y == 0

theorem Ok.missing (h : Ok R q) (test : q.missing s x y = true) :
    distant (side R s) x y := by
  rw [Data.missing, beq_iff_eq] at test
  have center (u : V) : u ∈ bits (q.ball s u) := hit_or.mpr (Or.inl (mem_mask.mpr rfl))
  refine ⟨?_,fun e => hit (h.inBall e) (center y) test,?_⟩
  · intro eq
    subst y
    exact hit (center x) (center x) test
  · rintro m ⟨a,ne,l,ml,yl⟩
    have rev : linked (side R s) y m := ⟨ne.symm,l,yl,ml⟩
    exact hit (h.inBall a) (h.inBall rev) test

end Cage70.Strip.Search

namespace Cage70.Strip.Search
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip Finset

variable {R : Inc} {q : Data} {s : Bool} {x y z : V}

theorem Ok.fill (h : Ok R q) (size : cap 5 (q.possible s x) ≤ 4)
    (inset : y ∈ bits (q.possible s x)) : distant (side R s) x y := by
  rw [cap_eq _ (possible_lt _ _ _)] at size
  have eq : outside R s x = bits (q.possible s x) :=
    eq_of_subset_of_card_le (h.subP s x) (by rw [h.outside_card s x]; omega)
  rw [← eq] at inset
  exact (mem_filter.mp inset).2

theorem Table.row_lt (a : Table) (s : Bool) (x : V) :
    a.row s x < 2^35 := rowMask_lt _ _ _

theorem Ok.saturate (h : Ok R q) (size : 4 ≤ cap 4 (q.req.row s x))
    (miss : y ∉ bits (q.req.row s x)) : ¬ distant (side R s) x y := by
  rw [cap_eq _ (Table.row_lt _ _ _)] at size
  have eq : bits (q.req.row s x) = outside R s x :=
    eq_of_subset_of_card_le (h.subA s x) (by rw [h.outside_card s x]; omega)
  rw [eq] at miss
  exact fun e => miss (mem_filter.mpr ⟨mem_univ _,e⟩)

structure Hint where
  op : ℕ
  s : Bool
  x : V
  y : V
  z : V

def Hint.decode (v : ℕ) : Hint :=
  ⟨v / 85750, (v / 42875) % 2 == 1,
    Fin.ofNat 35 (v / 1225), Fin.ofNat 35 (v / 35), Fin.ofNat 35 v⟩

def blocked (q : Data) (s : Bool) (x y z : V) : Bool :=
  (q.high s x z == 0) || (bitDiff (q.low s x z) (mask y) != 0)

theorem blocked_sound (h : Ok R q) (test : blocked q s x y z = true) :
    ¬ (distant (side R s) x y ∧ side R s y z = true) := by
  apply h.noExtra
  simpa [blocked] using test

def Hint.apply (q : Data) : Hint → Data
  | ⟨0,s,x,y,_⟩ =>
    if q.missing s x y then {q with req := q.req.addD s x y} else q
  | ⟨1,s,x,y,_⟩ =>
    if cap 5 (q.possible s x) ≤ 4 ∧ (q.possible s x).testBit y.val = true
    then {q with req := q.req.addD s x y} else q
  | ⟨2,s,x,y,_⟩ =>
    if 4 ≤ cap 4 (q.req.row s x) ∧ (q.req.row s x).testBit y.val ≠ true
    then {q with cut := q.cut.addD s x y} else q
  | ⟨3,s,x,y,z⟩ =>
    if (q.g.row s y).testBit z.val = true ∧ blocked q s x y z = true
    then {q with cut := q.cut.addD s x y} else q
  | ⟨4,s,x,y,z⟩ =>
    if (q.req.row s x).testBit y.val = true ∧ blocked q s x y z = true
    then {q with ban := q.ban.addI s y z} else q
  | ⟨5,s,x,y,z⟩ =>
    if q.low s x z ≠ 0 ∧ bitDiff (q.high s x z) (mask y) = 0 then
      {q with g := q.g.addI s x y, req := q.req.addD (!s) z y}
    else q
  | _ => q

theorem Ok.apply (h : Ok R q) (a : Hint) : Ok R (a.apply q) := by
  unfold Hint.apply
  split
  · split
    · rename_i test
      exact h.addD (h.missing test)
    · exact h
  · split
    · rename_i test
      exact h.addD (h.fill test.1 (mem_bits.mpr test.2))
    · exact h
  · split
    · rename_i test
      exact h.addCut (h.saturate test.1 (fun b => test.2 (mem_bits.mp b)))
    · exact h
  · split
    · rename_i test
      exact h.addCut (fun d => blocked_sound h test.2 ⟨d,h.edges _ _ _ (mem_bits.mpr test.1)⟩)
    · exact h
  · split
    · rename_i test
      exact h.addBan (fun e => blocked_sound h test.2 ⟨h.far _ _ _ (mem_bits.mpr test.1),e⟩)
    · exact h
  · split
    · rename_i test
      have fg := h.forceWitness test.1 test.2
      exact (h.addI fg.1).addD fg.2
    · exact h
  · exact h

def deadAt (q : Data) (s : Bool) (x z : V) : ℕ → Bool
  | 0 => decide (3 < cap 4 (q.g.row s x))
  | 1 => decide (cap 3 (q.upper s x) < 3)
  | 2 => decide (4 < cap 5 (q.req.row s x))
  | 3 => decide (cap 4 (q.possible s x) < 4)
  | 4 => bitDiff (q.req.row s x) (q.possible s x) != 0
  | 5 => decide (1 < cap 2 (q.low s x z))
  | 6 => (q.low s x z != 0) && (q.high s x z == 0)
  | _ => false

def Hint.dead (q : Data) (a : Hint) : Bool := deadAt q a.s a.x a.z a.op

theorem Ok.no_dead (h : Ok R q) (a : Hint) (bad : a.dead q = true) : False := by
  obtain ⟨op,s,x,y,z⟩ := a
  change deadAt q s x z op = true at bad
  unfold deadAt at bad
  split at bad
  · have c := (card_le_card (h.subG s x)).trans_eq (h.neighbors_card s x)
    rw [decide_eq_true_eq, cap_eq _ (Table.row_lt _ _ _)] at bad
    omega
  · have c := (h.neighbors_card s x).symm.le.trans (card_le_card (h.subU s x))
    rw [decide_eq_true_eq, cap_eq _ (upper_lt _ _ _)] at bad
    omega
  · have c := (card_le_card (h.subA s x)).trans_eq (h.outside_card s x)
    rw [decide_eq_true_eq, cap_eq _ (Table.row_lt _ _ _)] at bad
    omega
  · have c := (h.outside_card s x).symm.le.trans (card_le_card (h.subP s x))
    rw [decide_eq_true_eq, cap_eq _ (possible_lt _ _ _)] at bad
    omega
  · have lt : bitDiff (q.req.row s x) (q.possible s x) < 2^35 :=
      lt_of_le_of_lt Nat.and_le_left (Table.row_lt _ _ _)
    obtain ⟨y,hy⟩ := bits_nonempty lt (by simpa using bad)
    obtain ⟨m,n⟩ := hit_diff.mp hy
    exact n (h.subP s x (h.subA s x m))
  · have c := (card_le_card (h.low s x z)).trans (h.binary s x z)
    rw [decide_eq_true_eq, cap_eq _ (low_lt _ _ _ _)] at bad
    omega
  · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at bad
    obtain ⟨y,hy⟩ := bits_nonempty (low_lt q s x z) bad.1
    exact h.noExtra (y := y) (Or.inl bad.2) (mem_filter.mp (h.low s x z hy)).2
  · contradiction

end Cage70.Strip.Search

namespace Cage70.Strip.Search
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip Finset

theorem empty_row (s : Bool) (x : V) : ({} : Table).row s x = 0 := by
  cases s <;> simp [Table.row,Table.get,rowMask]

theorem empty_ok (P : Bool → V → V → Prop) : Admissible {} P := by
  intro s x y e
  simp [empty_row] at e

theorem base_ok {R : Inc} (h : ValidInc 35 R) (b : Binary R) : Ok R {} := by
  refine ⟨h,b,empty_ok _,empty_ok _,empty_ok _,empty_ok _,?_⟩
  change SymmI {}
  intro s x y
  simp [empty_row]

theorem addFresh {R : Inc} {q : Data} (h : Ok R q) (s : Bool) (x y f : V)
    (fy : f ≤ y) (e : side R s x y = true)
    (emptyB : q.ban = {}) (emptyC : q.cut = {})
    (unusedG : ∀ u v : V, v ∈ bits (q.g.row (!s) u) → u < f)
    (unusedD : ∀ u v : V, v ∈ bits (q.req.row (!s) u) → u < f ∧ v < f) :
    ∃ R', Ok R' {q with g := q.g.addI s x f} := by
  let p : Perms := fun t => if t = s then Equiv.refl V else Equiv.swap f y
  have fixed (u : V) : p s u = u := by simp [p]
  have swap (u : V) (lt : u < f) : p (!s) u = u := by
    have ne : (!s) ≠ s := by cases s <;> decide
    simp only [p,if_neg ne]
    exact Equiv.swap_apply_of_ne_of_ne lt.ne (lt.trans_le fy).ne
  have dirs (t : Bool) : t = s ∨ t = !s := by
    cases t <;> cases s <;> decide
  have old : Ok (renamed R p) q := by
    refine ⟨h.valid.perm _ _,renamed_binary p h.binary,?_,?_,?_,?_,h.symm⟩
    · intro t u v hit
      have inc : side R t u v = true := h.edges _ _ _ hit
      rw [renamed_side]
      change side R t (p t u) (p (!t) v) = true
      rcases dirs t with st|et
      · subst t
        rw [fixed,swap v (unusedG v u ((h.symm _ _ _).mp hit))]
        exact inc
      · subst t
        rw [Bool.not_not,swap u (unusedG u v hit),fixed]
        exact inc
    · rw [emptyB]
      exact empty_ok _
    · intro t u v hit
      have far := h.far _ _ _ hit
      apply (renamed_distant R p t u v).mpr
      rcases dirs t with st|et
      · subst t
        rw [fixed,fixed]
        exact far
      · subst t
        obtain ⟨a,b⟩ := unusedD u v hit
        rw [swap _ a,swap _ b]
        exact far
    · rw [emptyC]
      exact empty_ok _
  refine ⟨renamed R p,old.addI ?_⟩
  have ne : (!s) ≠ s := by cases s <;> decide
  rw [renamed_side]
  change side R s (p s x) (p (!s) f) = true
  have fresh : p (!s) f = y := by simp [p,ne]
  rw [fixed,fresh]
  exact e

end Cage70.Strip.Search

namespace Cage70.Strip.Search
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip Finset

def initial (g a : Table) : Data := {g := g, req := a}

def Table.below (g : Table) (s : Bool) (f : V) : Bool :=
  g.get s >>> (35 * f.val) == 0

def freshTest (g a : Table) (s : Bool) (f : V) : Bool :=
  g.below (!s) f && a.below (!s) f &&
    (List.finRange 35).all (fun i => a.row (!s) i >>> f.val == 0)

theorem shiftBound {m k v : ℕ} (test : m >>> k = 0) (hit : m.testBit v = true) :
    v < k := by
  by_contra bad
  have eq : (m >>> k).testBit (v-k) = true := by
    rw [Nat.testBit_shiftRight, show k + (v-k) = v by omega]
    exact hit
  simp [test] at eq

theorem Table.below_bound {g : Table} {s : Bool} {f u v : V}
    (test : g.below s f = true) (hit : v ∈ bits (g.row s u)) : u < f := by
  rw [Table.below, beq_iff_eq] at test
  rw [mem_bits, Table.row, rowMask_testBit _ _ _ _ v.isLt] at hit
  have less := shiftBound test hit
  change u.val < f.val
  omega

inductive Goal where
  | query (g a : Table) (q : Data)
  | choices (g a : Table) (s : Bool) (x : V) (left : ℕ)

def Goal.has : Goal → Prop
  | .query g a q => ∃ R, Ok R (initial g a) ∧ Ok R q
  | .choices g a s x left =>
    ∃ y ∈ bits left, ∃ R, Ok R (initial (g.addI s x y) a)

def branchMask (g : Table) (q : Data) (s : Bool) (x : V) : ℕ :=
  bitDiff (q.upper s x) (g.row s x)

def reduceFresh (m : ℕ) : Option V → ℕ
  | none => m
  | some f => (m % 2^f.val) ||| mask f

def ready (g a : Table) (s : Bool) (x : V) (fresh : Option V) : Bool :=
  (!g.full s x) && match fresh with
    | none => true
    | some f => freshTest g a s f

theorem choose_new {g a : Table} {q : Data} {s : Bool} {x : V} {f : Option V}
    (h : (Goal.query g a q).has) (ok : ready g a s x f = true) :
    (Goal.choices g a s x (reduceFresh (branchMask g q s x) f)).has := by
  obtain ⟨R,base,hq⟩ := h
  unfold ready at ok
  rw [Bool.and_eq_true] at ok
  have short : (bits (g.row s x)).card < 3 := by
    have lt : g.row s x < 2^35 := rowMask_lt _ _ _
    by_contra! big
    have full : g.full s x = true := by
      rw [Table.full,popLe3_eq_min lt]
      change decide (min 3 (bits (g.row s x)).card = 3) = true
      exact decide_eq_true (by omega)
    have no := ok.1
    simp [full] at no
  have existsEdge : ∃ y ∈ neighbors R s x, y ∉ bits (g.row s x) := by
    by_contra! allEdges
    have sub : neighbors R s x ⊆ bits (g.row s x) := fun y hy => allEdges y hy
    have le := card_le_card sub
    rw [hq.neighbors_card] at le
    omega
  obtain ⟨y,inc,miss⟩ := existsEdge
  have edge := (mem_filter.mp inc).2
  have cand : y ∈ bits (branchMask g q s x) := hit_diff.mpr ⟨hq.subU _ _ inc,miss⟩
  cases f with
  | none => exact ⟨y,cand,R,base.addI edge⟩
  | some f =>
    by_cases lt : y < f
    · have m : y ∈ bits (branchMask g q s x % 2^f.val) := by
        rw [mem_bits,Nat.testBit_mod_two_pow,decide_eq_true (show y.val < f.val from lt),
          Bool.true_and]
        exact mem_bits.mp cand
      exact ⟨y,hit_or.mpr (Or.inl m),R,base.addI edge⟩
    · have test : freshTest g a s f = true := ok.2
      rw [freshTest, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at test
      refine ⟨f,hit_or.mpr (Or.inr (mem_mask.mpr rfl)),?_⟩
      exact addFresh base s x y f (le_of_not_gt lt) edge rfl rfl
        (fun _ _ hit => Table.below_bound test.1.1 hit)
        (fun u v hit => ⟨Table.below_bound test.1.2 hit,
          shiftBound (beq_iff_eq.mp (test.2 u (List.mem_finRange u))) (mem_bits.mp hit)⟩)

inductive Script where
  | done
  | close (why : ℕ)
  | derive (why : ℕ) (tail : Script)
  | fork (s : Bool) (x : V) (f : Option V) (children : Script)
  | takeChoice (y : V) (branch rest : Script)

def Script.check : Script → Goal → Bool
  | .done, .choices _ _ _ _ left => left == 0
  | .close why, .query _ _ q => (Hint.decode why).dead q
  | .derive why tail, .query g a q => tail.check (.query g a ((Hint.decode why).apply q))
  | .fork s x f children, .query g a q =>
    ready g a s x f && children.check (.choices g a s x (reduceFresh (branchMask g q s x) f))
  | .takeChoice y branch rest, .choices g a s x left =>
    let new := g.addI s x y
    branch.check (.query new a (initial new a)) &&
      rest.check (.choices g a s x (bitDiff left (mask y)))
  | _, _ => false

theorem Script.reject (p : Script) {goal : Goal} (good : p.check goal = true)
    (has : goal.has) : False := by
  induction p generalizing goal with
  | done =>
    cases goal with
    | query => simp [Script.check] at good
    | choices g a s x left =>
      obtain ⟨y,hit,_⟩ := has
      have eq : left = 0 := by simpa [Script.check] using good
      simp [eq] at hit
  | close why =>
    cases goal with
    | choices => simp [Script.check] at good
    | query g a q =>
      obtain ⟨R,_,hq⟩ := has
      exact hq.no_dead (Hint.decode why) good
  | derive why tail ih =>
    cases goal with
    | choices => simp [Script.check] at good
    | query g a q =>
      obtain ⟨R,hg,hq⟩ := has
      exact ih (goal := .query g a ((Hint.decode why).apply q)) good ⟨R,hg,hq.apply _⟩
  | fork s x f children ih =>
    cases goal with
    | choices => simp [Script.check] at good
    | query g a q =>
      rw [Script.check,Bool.and_eq_true] at good
      exact ih good.2 (choose_new has good.1)
  | takeChoice y branch rest leftIH rightIH =>
    cases goal with
    | query => simp [Script.check] at good
    | choices g a s x left =>
      obtain ⟨u,hit,R,branchOK⟩ := has
      simp only [Script.check,Bool.and_eq_true] at good
      by_cases eq : u = y
      · subst u
        exact leftIH good.1 ⟨R,branchOK,branchOK⟩
      · exact rightIH good.2 ⟨u,hit_diff.mpr ⟨hit,fun h => eq (mem_mask.mp h)⟩,R,branchOK⟩

def rejects (p : Script) (q : Data) : Bool := p.check (.query q.g q.req q)

theorem rejects_sound {p : Script} {g a : Table} {R : Inc}
    (good : rejects p (initial g a) = true) (h : Ok R (initial g a)) : False :=
  p.reject (goal := .query g a (initial g a)) good ⟨R,h,h⟩

end Cage70.Strip.Search

namespace Cage70.Strip.Search

def unpack : ℕ → ℕ → Script
  | 0, _ => .done
  | d+1, n =>
    if n = 0 then .done else
    match n % 4 with
    | 0 => .close ((n >>> 2) - 1)
    | 1 => .derive ((n >>> 2) % 524288) (unpack d (n >>> 21))
    | 2 =>
      let v := (n >>> 2) % 128
      let f := (n >>> 9) % 64
      .fork (decide (35 ≤ v)) (Fin.ofNat 35 v)
        (if h : f < 35 then some ⟨f,h⟩ else none) (unpack d (n >>> 15))
    | _ =>
      let width := (n >>> 8) % 262144
      .takeChoice (Fin.ofNat 35 ((n >>> 2) % 64))
        (unpack d ((n >>> 26) % (1 <<< width)))
        (unpack d (n >>> (26 + width)))

end Cage70.Strip.Search

namespace Cage70.Strip.Search
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

def edgeList : List (Site × Site) :=
  [((0,0),(0,1)),((0,1),(0,2)),((0,2),(0,3)),((0,3),(0,4)),
   ((0,0),(1,0)),((0,4),(1,4)),((1,0),(1,1)),((1,1),(1,2)),
   ((1,2),(1,3)),((1,3),(1,4)),((1,0),(2,0)),((1,4),(2,4)),
   ((2,0),(2,1)),((2,1),(2,2)),((2,2),(2,3)),((2,3),(2,4)),
   ((2,0),(3,0)),((2,4),(3,4)),((3,0),(3,1)),((3,1),(3,2)),
   ((3,2),(3,3)),((3,3),(3,4)),((3,0),(4,0)),((3,4),(4,4)),
   ((4,0),(4,1)),((4,1),(4,2)),((4,2),(4,3)),((4,3),(4,4)),
   ((4,0),(5,0)),((4,4),(5,4)),((5,0),(5,1)),((5,1),(5,2)),
   ((5,2),(5,3)),((5,3),(5,4)),((5,0),(6,0)),((5,4),(6,4)),
   ((6,0),(6,1)),((6,1),(6,2)),((6,2),(6,3)),((6,3),(6,4))]

def crossList : List (Site × Site) :=
  [((0,0),(2,4)),((0,4),(2,0)),((1,0),(3,4)),((1,4),(3,0)),
   ((2,0),(4,4)),((2,4),(4,0)),((3,0),(5,4)),((3,4),(5,0)),
   ((4,0),(6,4)),((4,4),(6,0))]

def marked (w : Site × Site) : Prop :=
  w.1.1.val + 2 = w.2.1.val ∧
    (w.1.2 = 0 ∧ w.2.2 = 4 ∨ w.1.2 = 4 ∧ w.2.2 = 0)

instance (w : Site × Site) : Decidable (marked w) := by unfold marked; infer_instance

lemma steps_ok : ∀ w ∈ edgeList, Step w.1 w.2 := by decide +kernel
lemma crosses_ok : ∀ w ∈ crossList, marked w := by decide +kernel

def place (dist : Bool) (a b : Bool) (q : Data) (w : Site × Site) : Data :=
  let x := tag a b w.1
  let y := tag a b w.2
  if dist then {q with req := q.req.addD x.1 x.2 y.2}
  else {q with g := q.g.addI x.1 x.2 y.2}

def seed (a b : Bool) : Data :=
  crossList.foldl (place true a b) (edgeList.foldl (place false a b) {})

theorem Ok.fold {R : Inc} {q : Data} {α : Type} (f : Data → α → Data)
    {l : List α} (h : Ok R q)
    (step : ∀ w ∈ l, ∀ t, Ok R t → Ok R (f t w)) : Ok R (l.foldl f q) := by
  induction l generalizing q with
  | nil => exact h
  | cons x xs ih =>
    exact ih (step x (by simp) q h) (fun w hw => step w (List.mem_cons_of_mem _ hw))

theorem seed_ok {R : Inc} (h : ValidInc 35 R) (binary : Binary R) (a b : Bool)
    (edges : ∀ i j, Step i j → Adj R (tag a b i) (tag a b j))
    (cross : ∀ i j : Site, i.1.val + 2 = j.1.val →
      (i.2 = 0 ∧ j.2 = 4 ∨ i.2 = 4 ∧ j.2 = 0) → Far R (tag a b i) (tag a b j)) :
    Ok R (seed a b) := by
  have first : Ok R (edgeList.foldl (place false a b) {}) := by
    apply Ok.fold _ (base_ok h binary)
    intro w hw q hq
    exact hq.addI (edges _ _ (steps_ok w hw)).2
  apply Ok.fold (place true a b) (l := crossList) first
  intro w hw q hq
  obtain ⟨dist,ends⟩ := crosses_ok w hw
  exact hq.addD (cross _ _ dist ends).2

end Cage70.Strip.Search

namespace Cage70.Strip.Search
open Cage70.Geometry.RootDistance


def proof10 : Script := unpack 44 0x1a3e80e6e7cf373d61af6afde4d15ab8800fcd6d37800a76765bc006831b0da003e57d76d00244b6b328014b57551c00ba31b036006757d7090038cb6b03801ef575484010c29a83e009053d305004d4969008029347444c015e21a02200b954d45d0061c9e9ad803374b494c01b023a2a2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem replay10 : rejects proof10 (seed true false) = true := by
  decide +kernel

theorem reject10 {R : Inc} (h : Ok R (seed true false)) : False :=
  rejects_sound (p := proof10) (g := (seed true false).g)
    (a := (seed true false).req) replay10 h

end Cage70.Strip.Search

namespace Cage70.Strip.Search
open Cage70.Geometry.RootDistance


def proof01 : Script := unpack 44 0x1a3e80e64eaf327461d48afb89915126800fcd6d38800a76765c4006831b0d6003e57d76b00244b6b328014b57552400ba31b03a006757d7090038cb6b03801ef575484010c29a83e009053d305004d4969008029347444c015e21a02200b954d45d0061c9e9ad803374b494c01b023a2a2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem replay01 : rejects proof01 (seed false true) = true := by
  decide +kernel

theorem reject01 {R : Inc} (h : Ok R (seed false true)) : False :=
  rejects_sound (p := proof01) (g := (seed false true).g)
    (a := (seed false true).req) replay01 h

end Cage70.Strip.Search

namespace Cage70.Strip.Search
open Cage70.Geometry.RootDistance


def proof11 : Script := unpack 91 0x75893056ae22a24d000fe1f516500675d000a9ef45683700f3b30a1d41e8f414079df43cdd198f3cac3714767caaff4459e53cf77347a253b271fd84d72bf8cc4768922df01159e68a8d945426a00e6b1bc46008e9dea77e805209bccd0ea0f47a0a031e795e894ec26b960ea622df01151b2801cec6e91803647370f401c6bdc2f20103e0f516500675d000a9ef45683700f3b30a1d41e8f414079df43cdd198f3cac3714767caaff4459e53cf77347a253b271fd84d72bf8cc4768922df01159e68a8d945426a00e6b1bc46008e9dea77e805209bccd0ea0f47a0a031e795e894ec26b960ea622df01151b2801cec6e91803647370f401c6c1c0f200ed9ee07901010ffd624c15ab88a8934003f83eb15e0cf8a45b772001fbbf7a2e359983acc99ea9dcf460160363afde4d0024dcdd3d0022af703c801977feb15e0cf8a45b772001fbbf7a2e359983acc99ea9dcf460160363afde4d0024dcdd3d0022afefbc8013e7b7de4018c39b87600d05ddf6101718ded8b80bb56b683405ef33b2060301dede5701860eeea680c597371bc064137b6de032adada6d019a8cecb680cfd6361ac06932faed60353d6d66901af0aeab480da163607406e52fae36037cd6d60901c38aea8380e45535084073727a63e03a5d2d20501d808e88080ee943404c07891f9e2203ced4d45d01ec89e9ad80f8d4b494c07db23a2a2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem replay11 : rejects proof11 (seed true true) = true := by
  decide +kernel

theorem reject11 {R : Inc} (h : Ok R (seed true true)) : False :=
  rejects_sound (p := proof11) (g := (seed true true).g)
    (a := (seed true true).req) replay11 h

end Cage70.Strip.Search

namespace Cage70.Strip.Search
open Cage70.Geometry.RootDistance


def proof00 : Script := unpack 142 0x7457805e21a00153bf3be80597ba00153be8ad80009da001541ea79200f502079f5000fe0f64860104dd059b08007f0f53bf402c4cdf06b74596b25f79e3242cf2c97ba47b25e2185d6eead1f6018823a0991a0b882cd840a1e200c0900595aea77e805899be11ce8b2e64c00bc63f99e5d8f748f64bc430baddd5a3ec031047413234171059b08143c40181200b2b3c27600d99df64860104dd059b08007f0f53bf402c4cdf06b74596b25f79e28b0cf2c97ba36325e2185d6eead1f6018823a0991a0b882cd840a1e200c0900595aea77e805899be11ce8b2e64c00bc50d59e5d8f746c64bc430baddd5a3ec031047413234171059b08143c40181200b2b3c27200d99ce06100ed10701ead4a936a545eb762ecc0d65e3d30708d82eb48d05c4166c2050f10218dfdf3d5a9526d4a8bd6ec5d981acbc7a60e11b05d691a0b882cd840a1e204af3dd4efd00b1336a545f3f7eda8e8750873d11ad94cb8e9e6365eda32acb9d9f36c2e21601882ff91d17a7082cd841419205d850287880f96401b96ba9dfa016266d4a93e7efdb51d2ea10d7a235b298e5d3cc6cbdb465585bb3e6d85c42c03105ff23a2f4e1059b08283240bb0a050f101f2c80372cef1f80d2d77a9dfa016266d4a8be7efdb51d0ea10e7a235b29971d3cc6f917565eda32acb9d9f36c2e21601882ff91d17a7082cd8414192050f101f2c80372d753bf402c4cda9527cfdfb6a3a5d421af446b6531cba798df22eacbdb465585bb3e6d85c42c03105ff23a2f4e1059b08283240a1e203e59006e59dd3f021f8d7a9e4803d4081e7d4003f83d9218041374166c2001fc3d4efd00b1337c1add165ac97de78c90b3cb25ee91cc97886174a3ab47d806208e8264682e20b3610287880302401656ba9dfa016266f8473a2cb993002f18fe679763dd23992f10c2e947568fb00c411d04c8d05c4166c2050f100604802cacf09d8036677d9218041374166c2001fc3d4efd00b1337c1add165ac97de78a2c33cb25ee8d6c97886174a3ab47d806208e8264682e20b3610287880302401656ba9dfa016266f8473a2cb993002f1435679763dd1ad92f10c2e947568fb00c411d04c8d05c4166c2050f100604802cacf09c8036673818403b441c07ab52a4da9517add8bb3035978f4c1c2360bad234171059b08143c408637f7cf56a549b52a2f5bb176606b2f1e983846c175a4682e20b36102878812bcf753bf402c4cda9517cfdfb6a3a1d421cf446b6532e3a798d97b68cab2e767cdb0b88580620bfe4745e9c20b361050648176140a1e203e59006e5aea77e805899b52a4f9fbf6d474ba8435e88d6ca63974f31b2f6d195616ecf9b61710b00c417fc8e8bd384166c20a0c902ec28143c407cb200dcb3bc7e034b5dea77e805899b52a2f9fbf6d4743a8439e88d6ca65c74f31be45d597b68cab2e767cdb0b88580620bfe4745e9c20b361050648143c407cb200dcb5d4efd00b1336a549f3f7eda8e975086bd11ad94c72e9e637c8bab2f6d195616ecf9b61710b00c417fc8e8bd384166c20a0c90287880f96401b96774fc087e33c08e089fdfdf6d045509fa2b60002768005507a64cc01ffe80f964003f7bfd9ee01554652572b6c25adefe83da970abc37e779e88beec2bd75e0b3a799597038ca8e945e9c20f6190294a802caaef15801e77788fa716d84a2df01f22fad6f7f746b9200605c2af0df9de7a22fbb0af5d782ce9e657cfdab2e071951d2ea0ff45e9c205295006415dd2b00774d7a64cc01ffe80f964003f7bfd9ee01554652572b6c25adefe83da970abc37e779e88beec2bd75e0b3a799597038ca8e945e9c20f6190294a802caaef15801e77788fa716d84a2df01f22fad6f7f746b9200605c2af0df9de7a22fbb0af5d782ce9e657cfdab2e071951d2ea0ff45e9c205295006415dd2b00774cf036807fb7fd326600fff407cb2001fbdfecf700aaa3292b95b612d6f7f41ed4b855e1bf3bcf445f7615ebaf059d3ccacb81c65474a2f4e107b0c814a5401655778ac00f3bbc47d38b6c2516f80f917d6b7bfba35c900302e15786fcef3d117dd857aebc1674f32be7ed597038ca8e97507fa2f4e10294a80320aee95803ba7f7db401f1b5e9933007ffa03e59000fdeff67b8055519495cadb096b7bfa0f6a5c2af0df9de7a22fbb0af5d782ce9e6565c0e32a3a517a7083d8640a52a00b2abbc560079dde23e9c5b6128b7c07c8beb5bdfdd1ae48018170abc37e779e88beec2bd75e0b3a7995f3f6acb81c65474ba83fd17a70814a5401905774ac01dd3fbeda00f8d9df6d0203c06e8e8334d7b79cc19bb2de946800555200153ff3be80597ba00153bea79200f502079f5000fe0f64860104dd059b08007f0f528d0022badf9fd74a82b2729de3244cf7927ba46b2714586672ea36b5ff23a3a00d1a0fe82832407cb20325100595aea51a004575bf440e950664e653c63fd9ef6af748d64e28b0cce5d46d6bfe4747401a341fd0506480f964064a200b2b3c27600d99df64860104dd059b08007f0f528d0022badf9fd74a82b2729de28b2cf7927ba3532714586672ea36b5ff23a3a00d1a0fe82832407cb20325100595aea51a004575bf440e950664e653c50d99ef6af746a64e28b0cce5d46d6bfe4747401a341fd0506480f964064a200b2b3c27200d99ce06100ed10701fad4bab6a5d1eb764ed0b365e3cb0711582ef88d07f41419203e590218dfdf3f5a9756d4ba3d6ec9da166cbc7960e22b05df11a0fe82832407cb204af3dd4a34008aeb6a5d1f3632da8e874e113d11ad94cb8e999a65ec932866d865d4ecad2601882ff91d1679282cd8414192050f1024ea80f96401b96ba94680115d6d4babe6c65b51d2e9c217a235b298e5d3334cbd92650bc30cba9d95a4c03105ff23a2cf25059b08283240a1e2049d501f2c80372cef1e80d2d77a94680115d6d4ba3e6c65b51d0e9c227a235b29971d3334f961a65ec932866d865d4ecad2601882ff91d1679282cd8414192050f101f2c80372d7528d0022bada9757cd8cb6a3a5d3842f446b6531cba6669f2c34cbd92650bc30cba9d95a4c03105ff23a2cf25059b08283240a1e203e59006e59dd3d021f8fefb88112557d4f2401ea040f3ea001fc1ecdde0232320a0c9000fe1e000689a9facbc79631e42341fd0506481ffe40094738001a26a7eb2f1e58c7908d07f41419207ff9002510e13100388efb377808c8c828324003f878001a26a7eb2f1e58c74a8d07f41419207ff900251ce000689a9facbc79631d2a341fd0506481ffe400944384c400e239c0c2010920e03f549c16a4e03e45cd17a7080c94404b67f7cfd52705a9380f917345e9c20325101521ede3d5400c6a005bd6e4dd6482cf1b3642413e585df22e6c33395f71322f4e11679282832406827774f550031a8016f5b9375920b3c6cd90904f96177c8b9b0cce57dc4c8bd38459e4a0a0c901ef1fdf6d00fca9ee8e8199163e77d00b2f74002a77d4f2401ea040f3ea001fc1ec90c0209ba0b361000fe1ea51a004575bf3fae950564e53bc64899ef24f748c64e28b0cc59d46d6bfe4747401a341fd0506480f964064a200b2b5d4a34008aeb7e881d2a0cc9cca78c7fb3ded5ee918c9c516198b3a8dad7fc8e8e8034683fa0a0c901f2c80c94401656784ec01b33bec90c0209ba0b361000fe1ea51a004575bf3fae950564e53bc51659ef24f746964e28b0cc59d46d6bfe4747401a341fd0506480f964064a200b2b5d4a34008aeb7e881d2a0cc9cca78a1b33ded5ee8d2c9c516198b3a8dad7fc8e8e8034683fa0a0c901f2c80c94401656784e401b339c0c201da20e03f5a9756d4ba3d6ec9da166cbc7960e22b05df11a0fe82832407cb20431bfbe7eb52eada9747add93b42cd978f2c1c4560bbe2341fd0506480f964095e7ba94680115d6d4ba3e6c65b51d0e9c227a235b29971d3334cbd92650cdb0cba9d95a4c03105ff23a2cf25059b08283240a1e2049d501f2c80372d7528d0022bada9757cd8cb6a3a5d3842f446b6531cba666997b24ca178619753b2b4980620bfe47459e4a0b361050648143c4093aa03e59006e59de3d01a5aef528d0022bada9747cd8cb6a3a1d3844f446b6532e3a6669f2c34cbd92650cdb0cba9d95a4c03105ff23a2cf25059b08283240a1e203e59006e5aea51a004575b52eaf9b196d474ba7085e88d6ca63974ccd3e586997b24ca178619753b2b4980620bfe47459e4a0b361050648143c407cb200dcb3ba7a043f1fdf710224aafa9e4803d4081e7d4003f83d9bbc04623414192001fc3c000d1353f1978f2c5eff4683fa0a0c903fb680128e7000344d4fc65e3cb17bfd1a0fe8283240feda004a21c25e00711df66ef01188d050648007f0f000344d4fc65e3cb17b711a0fe8283240feda004a39c000d1353f1978f2c5edc4683fa0a0c903fb68012887097801c4738184021241c07ea9382d49c07c8b9a2f4e1019288096cfef9faa4e0b52701f22e68bd384064a202a43dbc7aa8018d400b7adc9bac9059e364c845f7cb0bbe45cd8662cbee2645e9c22cf250506480d04eee9eaa00635002deb726eb241678d932117df2c2ef91736198b2fb89917a708b3c941419203de3fbeda01f953dd1d03322befa4833a97b79bc19e929f3be80597ba00153be9468005552001541e9dfa00a412050f1000fdeff4160041a1948ccd7910568bba0d05dc343cf44616f8263b1729d8576e999d660c5327df116792833f4407ee200b2adbc520079dde23e945a2ee8b77a7cb2235e441d2e4c80b1370d0f3d1185be098ec5ca7615dba6675f35d4cc18a64fbe3a70491679280fdc401905b74a401dd31e9dfa00a412050f1000fdeff4160041a1948ccd7910568bba0d05dc343cf44616f8263b1729d8576e999d660c5327df116792833f4407ee200b2adbc520079dde23e945a2ee8b77a7cb2235e441d2e4c80b1370d0f3d1185be098ec5ca7615dba6675f35d4cc18a64fbe3a70491679280fdc401905b74a401dd2fc0de01fedff4efd005209028788007ef7fa0b0020d0ca4666bc882b45dd0682ee1a1e7a230b7c131d8b94ec2bb74cceb3062993ef88b3c9419fa203f71005956de29003ceef11f4a2d17745bbd3e5911af220e972640589b86879e88c2df04c762e53b0aedd333af9aea660c5327df1d38248b3c9407ee200c82dba5200ee9fdf6f007c6c7a77e8029048143c4003f7bfd058010686523335e4415a2ee8341770d0f3d1185be098ec5ca7615dba667598314c9f7c459e4a0cfd101fb8802cab6f14801e77788fa5168bba2dde9f2c88d791074b93202c4dc343cf44616f8263b1729d8576e999d7cd7533062993ef8e9c12459e4a03f71006416dd2900774fefb7803e35f7dbc080f3dbce20411d5dd1d021680ee8d8789d77d459401a1d4002a4775d43c8539ea2ca00d0ea001523b8ea1e5ddbf4c99803ffd01f2c8007ee7a77e8029048143c4003f77d28d000af04002a7f8bac121bc9b0b82d1c78c810224006a53d15b0001a44002a077c6c008dbdbc5600511ddd29002daf711f3843e7645c8f20dbd9001541de770040aef11f3843e767615e3d8ed5d782ccb81c4007f0775dc0163a9bae6c6f8ce37c575082bd1805953b8ca5135fbc9a2dbb900fc5cf4a34002bc1000a9fe2eb0486f26c2e0b471e3204089001a94f456c000691000a81df1b00236f6f15801447774a400b6bdc47ce10f9d91723c836f6400550779dc0102bbc47ce10f9d9d8578f63b575e0b32e071001fc1dd770058ee6e39802f05371cd8df19c6f8aea1057a300b2a77194a26bf79345b77203e62bb8e2c78dce3c6d74e0d3294dde789aca06e5f71322dbb9023d9bf4efd005209028788007eefa51a0015e080054ff175824379361705a38f1902044800d4a7a2b6000348800540ef8d8011b7b78ac00a23bba52005b5ee23e7087cec8b91e41b7b2002a83bcee00815de23e7087cecec2bc7b1dabaf05997038800fe0eebb802c75375cd8df19c6f8aea1057a300b2a77194a26bf79345b77201f8b9e946800578200153fc5d6090de4d85c168e3c6408112003529e8ad8000d22001503be360046dede2b00288eee948016d7b88f9c21f3b22e47906dec800aa0ef3b802057788f9c21f3b3b0af1ec76aebc1665c0e2003f83baee00b1dcdc73005e0a6e39b1be338df15d420af4601654ee32944d7ef268b6ee407cc6f6dc403faabb6e2c78dce3c6d74e0d3294dde789aca06e5f71322dbb9047591db4d11720e7b5d98050f080054efa8b28033ae80054f7515ac016f8dfb80606ce30234d6c7c8c9fc4756982fbb69c9000e292b7149538a469715fcb88656fdc0bd19e9db2b8ead2975435b00d7dd2930e94887456a34156da0882cf6f367a62b3c0859c756f4601654ee32a3a5db492e971e5fce62fe1b17ef26e8d6b4771523b6791799e81ee6405e1201ce3fea79500fff207b99000fd4df315fb7b74a4433d315d2e3c8c198404877b788d558b1aac3281a40404ef83d58b40238c4002a4781d402ae3feac5a011c62001523beea01725ede7f00be4e6f128065f77a8ad600b7c6fdc0303671811a6b63e464fe23ab4c17ddb4e480071495b8a4a9c5234b8afe5c432b7ee05e8cf4ed95c75694baa1ad806bee949874a443a2b51a0ab6d044167b79b3d3159e042ce3ab7a300b2a771951d2eda4974b8f2fe7317f0d8bf793746b5a3b8a91db3c8bccf40f73202f0900e71ff53ca807ff903dcc8007ea6f98afdbdba52219e98ae971e460cc20243bdbc46aac58d561940d2020277c1eac5a011c62001523c0ea01571ff562d008e31000a91df7500b92eee92805f27b79fc030db9ba4a032f5dfa2bc02f10d000a81dd6101a54c7a8b28033ae80054f7515ac016f8dfb80606ce30234d6c7c8c9fc4756982fbb69c9000e292b7149538a469715fcb88656fdc0bd19e5db2b8ead2975435b00cf1d2930e94887456a34156da0882cf6f367a62b3c0859c756f4601654ee32a3a5db492e971e5fcd4afe1b17ef26e8d6b4771523b6791799e81ee6405e1201ce3fea79500feda07b99000fd4df2f5fb7a74a4433d315d2e3c8c198404877b788d558b1aac3281a40404ef83d58b40238c4002a4781d402ae3feac5a011c62001523beea01725ede7f00be4e6f128065f77a8ad600b7c6fdc0303671811a6b63e464fe23ab4c17ddb4e480071495b8a4a9c5234b8afe5c432b7ee05e8cf2ed95c75694baa1ad80678e949874a443a2b51a0ab6d044167b79b3d3159e042ce3ab7a300b2a771951d2eda4974b8f2fe6a57f0d8bf793746b5a3b8a91db3c8bccf40f73202f0900e71ff53ca807f6d03dcc8007ea6f97afdbd3a52219e98ae971e460cc20243bdbc46aac58d561940d2020277c1eac5a011c62001523c0ea01571ff562d008e31000a91df7500b92eee92805f27b79fc030db9ba4a032f5dfa2bc02f10d000a81dd6101a54beeb381adb7371340d8237b6e206cb5cdc1d036acafa2b600027680054efb5d98050f080054efa8b28033ae80054ffd15e01788680054ff5888805295e6bb6d79307457233c939e8908bfcea45e9c22df0102b348155440a1e203e590038e80274f6f39801635b7c6d4f681e77d0defae767cab5a3357fa22f77347af513040d17f9d4e971e45be0203e5900b85cdf250069cf7d15e01788680054f75888805295e6bb6d79307457233c939e9960f4484766052ff3a917a708b7c040f3ea055510287880f96400e3a00b23dbce6006356de1b53da079df437beb9d9f2ad68cd5fe88bddcd1ebd44c10345fe753a5c7916f8080f964030b737894034e3bf457805e21a001539bac201c25dfa2bc02f10d000a9de264c4d9814ab38640f3ea05295af260d57f67ba4eb34d19e8908c06c75fe7522df01165a8816b240aaa2050f101f2c802f6fefb9801a47b798400e6adfd9cf000c0b25719d8b76d757f7bb76331b8186006ebc1674a48a11a3101784801f8a6e8d803507775f401bcb7ba6a02b158f516500675d000a9ffa2bc02f10d000a9feb11100a52bcd76daf260e8ae4679273d12117f9d48bd3845be020566902aa88143c407cb20071d004e9ede73002c6b6f8da9ed03cefa1bdf5cecf956b466aff445eee68f5ea26081a2ff3a9d2e3c8b7c0407cb20170b9be4a00d39efa2bc02f10d000a9eeb11100a52bcd76daf260e8ae4679273d32c1e8908ecc0a5fe7522f4e116f8081e7d40aaa2050f101f2c801c7401647b79cc00c6adbc36a7b40f3be86f7d73b3e55ad19abfd117bb9a3d7a8982068bfcea74b8f22df0101f2c80616e6f128069c77e8af00bc434002a7375840384bbf457805e21a00153bc4c989b30295670c81e7d40a52b5e4c1aafecf749d669a33d121180d8ebfcea45be022cb5102d648155440a1e203e59005edfdf7300348f6f30801cd5bfb39e0018164ae33b16edaeafef76ec6637030c00dd782ce949142346202f09003f14dd1b006a0eeebe803796f74d40562afbace05845af6bb300a1e1000a9df516500675d000a9ffa2bc02f10d000a9feb11100a52bcd6e1af260e8ae4679273d12117f9d48bd3845be020566902aa88143c407cb20071d004e9ede73002c6b6f8da9ed03cefa1bdf5cecf956b466aff445eee68f5ea26081a2ff3a9d2e3c8b7c0407cb20170b9be4a00d39efa2bc02f10d000a9eeb11100a52bcd6e1af260e8ae4679273d32c1e8908ecc0a5fe7522f4e116f8081e7d40aaa2050f101f2c801c7401647b79cc00c6adbc36a7b40f3be86f7d73b3e55ad19abfd117bb9a3d7a8982068bfcea74b8f22df0101f2c80616e6f128069c77e8af00bc434002a7375840384bbf457805e21a00153bc4c989b30295670c81e7d40a52b5e4c1aafecf749d669a33d121180d8ebfcea45be022cb5102d1e8155440a1e203e59005edfdf7300348f6f30801cd5bfb39e0018164ae33b16edaeafef76ec6637030c00dd782ce949142334a02f09003f14dd1b006a0eeebe803796f74cc0562b1ea2ca00ceba00153ff457805e21a00153fd6222014a579adc35e4c1d15c8cf24e7a2422ff3a917a708b7c040acd2055510287880f96400e3a009d3dbce60058d6df1b53da079df437beb9d9f2ad68cd5fe88bddcd1ebd44c10345fe753a5c7916f8080f96402e1737c9401a73df457805e21a00153dd6222014a579adc35e4c1d15c8cf24e7a6583d1211d9814bfcea45e9c22df0103cfa8155440a1e203e590038e802c8f6f398018d5b786d4f681e77d0defae767cab5a3357fa22f77347af513040d17f9d4e971e45be0203e5900c2dcde2500d38efd15e01788680054e6eb08070977e8af00bc434002a7789931366052ace1903cfa814a56bc98355fd9ee93acd3467a242301b1d7f9d48b7c04596a205a3d02aa88143c407cb200bdbfbee600691ede610039ab7f673c00302c95c6762ddb5d5fdeedd8cc6e061801baf059d292284669405e12007e29ba3600d41ddd7d006f2dee9980ac55f759c0b08b3ba8e0b2a5cdc4d059a4e6e0e82cfb6f6db4169227f457805e21a00153bfece93bbbdb25db116f808a91f400695bd15b00013b4002a7fd28d000aaa4002a7fdaecc028784002a63daecc028784002a5f7d24006db5e946800555200153fed7660143c2001531ed7660143c200152fbe920036d9df6d0047af7a51a00155480054ffb5d98050f080054c7b5d98050f080054befa4800db7b79b4008235e946800555200153fed7660143c2001531ed7660143c200152fbe920036dede6d00208cef36804a27775bc0265b9b8c2013d14dd1b00bc8deda68060d737074031b01b84236addbf694f80b479000a9df562d008d19000a9ee9dec80071dc004cc1265606ce2d7c6d952aaea37c5fc23b9329dc3eece1f7570fb32e063d6fdece002779e523b5131d5092ea3755ff6eba5221d15c8e8ad4682beb411019e98acf24e67810b37af5e789aca06e64fbe3b5695d2e3ce8d6b5f83fafbad57dc4c8e4bb4720622cc6903d868020d4039c7fd4f280204440f61a001fa7be6ac0046e8ad467810ba35ad18c7c8090ef6f11aafdeb57ea9047a4809df07a8b280343a800548f03a8055c7fd459401a1d4002a477dd402e4bdbcfa017c9bde2700cbeef4ef640038ee002660932b036716be36ca955751be2fe11dc994ee1f7670fbab87d997031eb7ef670013bcf291da898ea849751baaffb75d2910e8ae47456a3415f5a0880cf4c56792733c0859bd7af3c4d65037327df1dab4ae971e746b5afc1fd7dd6abee264725da390311663481ec340106a01ce3fea79401022207b0d000fd3df35600237456a33c085d1ad68c63e404877b788d57ef5abf54823d2404ef83d459401a1d4002a4781d402ae3fea2ca00d0ea001523beea01725ddd2700be4f6f3e8061b6f749c065ebbf3be80597ba001503bac2034a9cf4c9e0047a501f2c8007f0f1887c42ff347689211a31aa664f4617609472fea857dd1e8bd3840a87203481003f5ede6d0024c9fa2b600034880054ff188b04336e7456e3cefa580d8e8b2d44007f577db400763debf7500a52a03f71b785cf449274cd233ed651a14483831407cb200692bbcda008040e135007870701dac3d8361ebdedbbec2f2361064238f190959281022404947f7ced61ec1b0f5ef6ddf61791b083211c78c84ac940811202b2bdbc6eb1866d8c327add1badc319f6d4c7b447bbc93db77d87522c33a761791b0a85584190bfedd476bda38f1902a1c81022407cb2038ebbba6eb1866d8c327add1badc319f6d4c7b447bbc93db77d87522c33a761791b0a85584190bfedd476bda38f1902a1c81022407cb2046abbbae2023f9cdc1d0124eafa2b600027680054f758884050f0df3f66f9fabacdb1947b2e9e6d79adc3a79add15c8cf24e654e0b0ea4517a708155440a1e200835005959de47003a4e6e0e801fb7775b4011227f32593507a22a47d02aa8800a806e10819406bd58b4023464002a7ba77b2001c77001330499581b38b5f1b654aaba8df17f08ee4ca770fbb387dd5c3eccb818f5bf7b38009de7946ed44c75424ba8dd57fd74e9488745723a2b51a0afad044067a62b3c9399e042cdebd79e26b281b993ef8ed5a574b8f3a35ad7e0b8beeb55f7132392ed1c8188b31a40f61a0083500e71ff53ca00808503d868007e9ef99b00113a2b519e042e8d6b4631f20243bdbc46abf7ad5faa411e920277c1ea2ca00d0ea001523c0ea01571ff5165006875000a91df7500b92f6f3e805f26f789c032fbbd3bd9000e3b80099824cac0d9c5af8db2a555d46f8bf84772653b87dd9c3eeae1f665c0c7adfbd9c004ef3ca376a263aa125d46eabfeba74a443a2b91d15a8d057d6822033d3159e49ccf02166f5ebcf135940dcc9f7c76ad2ba5c79d1ad6bf05c5f75aafb8991c9768e40c4598d207b0d0041a80738ffa9e500404281ec34003f4f7ccd80089d15a8cf021746b5a318f90121dede2355fbd6afd5208f49013be0f5165006875000a91e07500ab8ffa8b280343a800548efba805c977749c02f93dbcfa0186dbdd270197aefcefa0165ee800540eeb080d2a73d3278011c6407cb2001fc3c621f10bfcd1da24846696a9993d185d8251cbfaa15f747a2f4e102a1c80cfd400fd7b79b4009327e8ad8000d2200153fc622b90cd2dd15b8f3be960363a2cb51001fd5df6d001d8f7afdd40294a80fdc6dbb2bd1245d3348cfb594685120e03901f2c801a4aef36802010384cc01e1c1c076b0f60d87af7b6efb0bc8d841908e3c642564a0408901251fdf3b587b06c3d7bdb77d85e46c20c8471e3212b250204480acaf6f1bac619b630c9eb746eb70c67db4b1ec85eef24f6ddf61d48b0ce9d85e46c2a15610642ffae91daf68e3c640a8720408901f2c80e3aeee9bac619b630c9eb746eb70c67db4b1ec85eef24f6ddf61d48b0ce9d85e46c2a15610642ffae91daf68e3c640a8720408901f2c811aaeeeb8808fe7370740493abe8ad80009da00153dd62210143c37cfd9be7eaeb36c651ecba79b5e6bb6e9e6b7457233c93995382c3a9145e9c205551028788020d401656b791c00e939b83a007edddd6d004489fcc964d41e88a91f40aaa2002a01b842065019dd650660ee6e26833306f6dcc19acb7b6360ce096f4a34002aa9000a9df694f80b479000a9df9b8f1a5239d291accbcb65474bb17290162680126efd756c1516c80054efa77e8029048143c4003f7bd15b0001a44002a7b8b12822749a367b900578d53107a30b3049ad7f4fc8bd38405be200699dbcdac5b86e8d7665005a2cf250041a80352efdc220d9f4aeb23b7bed63353f5d2920e8d76654ab32802dd1ad68b3c941419202df10041a8024c76eb6b16e1ba35d9940168b3c940106a01bdadbc5200ff5df456c000691000a9ee2c4a089d268d9ee4015e354c41e8c2cc126b5fd3f22f4e1016f8801a676f36b16e1ba35d9940168b3c940106a00d4bbf7088367d2bac8edefb58cd4fd74a483a35d9952acca00b746b5a2cf250506480b7c40106a00931dbadac5b86e8d7665005a2cf250041a806f6eee94803a45b74a403f233ba8e021458dd030124ed7cdc78d291ce948d665e5b2a3a5d8b9480b134009377ebab60a8b64002a77d3bf40148240a1e2001fbde8ad8000d2200153dc5894113a4d1b3dc802bc6a9883d1859824d6bfa7e45e9c202df10034cede6d62dc3746bb32802d167928020d401a977ee1106cfa57591dbdf6259a9fae9490746bb32a55994016e8d6b459e4a0a0c9016f88020d401263b75b58b70dd1aecca00b459e4a0083500ded6de29007faefa2b600034880054f71625044e9346cf7200af1aa620f461660935afe9f917a7080b7c400d33b79b58b70dd1aecca00b459e4a00835006a5dfb8441b3e95d6476f7d8966a7eba5241d1aecca95665005ba35ad1679282832405be20083500498edd6d62dc3746bb32802d167928020d4037b7774a401d22dba5201f91add47010a2c6e8180927677594096ab9b86204bf98f694f80b479000a9df9b8f1a5239d291accbcb65474bb17290162680126efd756c1516c80054efa77e8029048143c4003f7bd15b0001a44002a7b8b12822749a367b900578d53107a30b3049ad7f4fc8bd38405be200699dbcdac5b86e8d7665005a2cf250041a80352efdc220d9f4aeb23b7bed63353f1d2920e8d76654ab32802dd1ad68b3c941419202df10041a8024c76eb6b16e1ba35d9940168b3c940106a01bdadbc5200ff5df456c000691000a9ee2c4a089d268d9ee4015e354c41e8c2cc126b5fd3f22f4e1016f8801a676f36b16e1ba35d9940168b3c940106a00d4bbf7088367d2bac8edefb58cd4fc74a483a35d9952acca00b746b5a2cf250506480b7c40106a00931dbadac5b86e8d7665005a2cf250041a806f6eee94803a45b74a403f233ba8e021458dd030124ed7cdc78d291ce948d665e5b2a3a5d8b9480b134009377ebab60a8b64002a77d3bf40148240a1e2001fbde8ad8000d2200153dc5894113a4d1b3dc802bc6a9883d1859824d6bfa7e45e9c202df10034cede6d62dc3746bb32802d167928020d401a977ee1106cfa57591dbdf6259a9f8e9490746bb32a55994016e8d6b459e4a0a0c9016f88020d401263b75b58b70dd1aecca00b459e4a0083500ded6de29007faefa2b600034880054f71625044e9346cf7200af1aa620f461660935afe9f917a7080b7c400d33b79b58b70dd1aecca00b459e4a00835006a5dfb8441b3e95d6476f7d8966a7e3a5241d1aecca95665005ba35ad1679282832405be20083500498edd6d62dc3746bb32802d167928020d4037b7774a401d22dba5201f91add47010a2c6e8180927677594096ab9b85e04bf97dd4904d06e6e26826ac6f6c6c136ab7b6de09bf94f9df402cbdd000a9dff4109db715938268b77a4571720034abe946800555200153fe8ad80009da00153fed29f0168f2001535ed29f0168f2001533be8e0036d8f456c0004ed000a9ff694f80b479000a9af694f80b479000a99df47001b6befb78023d7bd15b00013b4002a7fda53e02d1e4002a6bda53e02d1e4002a677d1c006dbdbcde004118f456c0004ed000a9ff694f80b479000a9af694f80b479000a99df47001b6f6f37801045f79bc02513bbada0132dcdc61009e89ee8e805e46f6d340306b9ed7660143c200153bfe36c27b79b27055d2e3c8ae2e405e12003f31fe36c27b79b27055d2e3c8ae2e405e12003f2fbace0060dcdc7100358dedb0801d573707400ff2bed7660143c2001539d456b0055538cad9d2e58ca9c15fbc9a2f4e10178480150c7515ac01554e32b774b9632a7057ef268bd38405e1200542fb8ce0075dbdb6d00400e6e0e802294f70840548b7b63602ae81db1f280d0d6d35940916765aca05d31b0d25038d7d76928218d6d16941356764b4a0af2dacae5061d8d81728360beb86941d95bd28d000af04002a6fd58b4023464002a7bec468700f846cc2a0dfad001522f5165006875000a98f9df402cbdd000a8de2030020b0f0bd8012e8381ec00abbfbefeae804f824f75e0b32e071847ce814a5401fe7b79fd5d009f049eebc1665c0e308f9d0294a8054b0f8bf901ed8ed9f166cf8ab67c4d9c77af64f8612803af059ed0fccb81c629e0b080dd1bc56816034013b6b84dc0211c1e2fe407b63b67c59b3e2ad9f13671debd93e184a00ebc167be3732e0718406e8de2b401116b80dc02bbbfea2ca00d0ea00153dc430c0ba3ed7e7888ade840313bd71d1bfa3edfd0876567a33f41f517cf6d8e7044fbb7f7d86e48f7c2365c0e30fc4986bdae948847217a305d503480803c896f3b80251637cd40405bdea2ca00d0ea00153dc430c0ba3ed7e7888ade840313bd71d1bfa3edfd0876567a33f41f517cf6d8e7044fbb7f7d86e48f7c2365c0e30fc4986bdae948847217a305d503480803c896f3b802516378d4054fbbbaea02b217de270166aefd88d0e01f08d98541bf5a002a45ea2ca00d0ea001531f3be80597ba00151bc406004161e17b0025d0703d801577f7dfd5d009f049eebc1665c0e308f9d0294a803fcf6f3faba013e093dd782ccb81c611f3a0529500a961f17f203db1db3e2cd9f156cf89b38ef5ec9f0c250075e0b3da1f997038c53c16101ba378ad02c0680276d709b8042383c5fc80f6c76cf8b367c55b3e26ce3bd7b27c309401d782cf7c6e65c0e3080dd1bc5680222d701b805777fd459401a1d4002a7b886181747dafcf1115bd0806277ae3a37f47dbfa10ecacf467e83ea2f9edb1ce089f76fefb0dc91ef846cb81c61f8930d7b5d29108e42f460baa06901007912de77004a2c6f9a8080b7bd459401a1d4002a7b886181747dafcf1115bd0806277ae3a37f47dbfa10ecacf467e83ea2f9edb1ce089f76fefb0dc91ef846cb81c61f8930d7b5d29108e42f460baa06901007912de77004a2c6f1a80a9f7775d405643bba4e02bc57dd2702cd2e6e14816926f6c8c0b5db5b42e05b919d90d02e1ae6e2b817366f6d340bafa9b6de05f31af562d008d19000a9efb11a1c03e11b30a837eb400548bd459401a1d4002a63e77d00b2f74002a37880c0082c3c2f6004ba0e07b002aefefbfaba013e093dd782ccb81c611f3a05295007f9ede7f574027c127baf05997038c23e740a52a0152c3e2fe407b63b67c59b3e2ad9f13671debd93e184a00ebc167b43f32e0718a782c203746f15a0580d004edae13700847078bf901ed8ed9f166cf8ab67c4d9c77af64f8612803af059ef8dccb81c6101ba378ad00445ae03700aeeffa8b280343a80054f710c302e8fb5f9e222b7a100c4ef5c746fe8fb7f421d959e8cfd07d45f3db639c113eedfdf61b923df08d97038c3f1261af6ba52211c85e8c17540d20200f225bcee009458df3501016f7a8b280343a80054f710c302e8fb5f9e222b7a100c4ef5c746fe8fb7f421d959e8cfd07d45f3db639c113eedfdf61b923df08d97038c3f1261af6ba52211c85e8c17540d20200f225bcee009458de350153eeeeba80ac85f789c059abbf62343807c23661506fd6800a917a8b280343a80054c7cefa0165ee800546f101801058785ec009741c0f60055dfdf7f574027c127baf05997038c23e740a52a00ff3dbcfeae804f824f75e0b32e071847ce814a5402a587c5fc80f6c76cf8b367c55b3e26ce3bd7b27c309401d782cf687e65c0e314f058406e8de2b40b01a009db5c26e0108e0f17f203db1db3e2cd9f156cf89b38ef5ec9f0c250075e0b3df1b997038c203746f15a0088b5c06e015ddff5165006875000a9ee218605d1f6bf3c4456f420189deb8e8dfd1f6fe843b2b3d19fa0fa8be7b6c738227ddbfbec37247be11b2e07187e24c35ed74a442390bd182ea81a40401e44b79dc0128b1be6a0202def5165006875000a9ee218605d1f6bf3c4456f420189deb8e8dfd1f6fe843b2b3d19fa0fa8be7b6c738227ddbfbec37247be11b2e07187e24c35ed74a442390bd182ea81a40401e44b79dc0128b1bc6a02a7dddd7501590eee9380af15f749c0b34b9b85205a49bdb2302d76d6d0b816e46764340b86b9b8ae05cd9bdb4d02ebed6d37817885369bc17cbb1e946800578200153bd6bb3019b434fab5a7d58f64df5f7373257a5d780cc9f7c64b083081751531080627401115375bc00bf39d6bb3019b434fab5a7d58f64df5f7373257a5d780cc9f7c64b083081751531080627401115371bc016939eac5a011a3200152fb80600cfdbdb23006d0d6d0e803916764d401dd31b06a00f8dbdb4762b31715983a2b75f1a86c6b687a309b048097f42a8e38045e9c202f09013cdada6d00a389fa51a0015e080054dfaeaa400c4e80054a6db7800976bd7552006274002a5369bc008233b23a004b58d803002ac06c108366667d28d000af04002a6bd58b4023464002a7ffed0e01ec3714e9b8a7497047ceaafd456f43d2c59bfa3edfd08772683b2b3dd2910cf4c57c0ae3b6ac9dab4ac06c747b9822cf2500691ede750039abef938023a7bfed0e01ec3714e9b8a7497047ceaafd456f43d2c59bfa3edfd08772683b2b3dd2910cf4c57c0ae3b6ac9dab4ac06c747b9822cf2500691ede750039af6f13801f65f789c0239bbbb0201271cdc810098aeee94804ee737094028bb7b64601501ada1700ad2cec86805926f6d5c02ddb5b49a017914da6f00ca2cfab1680468c80054fffda1c03d86e29d3714e92e08f9d55fa8ade87a58b37f47dbfa10ee4d076567ba52219e98af815c76d593b569580d8e8f730459e4a00d23dbcea007357df2700474f7fda1c03d86e29d3714e92e08f9d55fa8ade87a58b37f47dbfa10ee4d076567ba52219e98af815c76d593b569580d8e8f730459e4a00d23dbcea00735ede27003ecbef1380473777604024e39b90201315ddd29009dce6e12805176f6c8c02a035b42e015a59d90d00b24dedab805bb6b693402f233b2de018354d96f01942c6c1080cca4b659c21b9b1eac5a011a3200153fdece605947364095b2046d187268c14b2069190276c7cdb63e3938bc35c5e18eee65671e7b38e19ec9e0b539f5a9be2d4c4d6a554b52877772c3af059d4622cf1597b4ee32e07195d16f412165037327df18e1b6c3e3d611f3a378ad182ea8bd3845b9a22cf250671681a4040a52a01b93fbefac113eedfdf40d2037af7ddbfb2ce1247b2783af05997038c23e745679a052950125dede7d6089f76fefa06901bd7beedfd9670923d93c1d782ccb81c611f3a2b3cd0294a80b79077a07415ce8d9f376cf9b367c699c248f64f961291baf059ed0fccb81c629e0b081691bc56816034013b6b80dc039d3fde81d0573a367cddb3e6cd9f1a670923d93e584a46ebc167be3732e071840b48de2b401116b7cdc04473bbaea022dd7df2701248f77b3981651cd90256c811b461c9a3052c81a46409db1f36d8f8e4e2f0d717863bb9959c79ece3867b2782d4e7d6a6f8b53135a9552d4a1dddcb0ebc1675188b3c565ed3b8cb81c65745bd0485940dcc9f7c6386db0f8f5847ce8de2b460baa2f4e116e688b3c9419c5a069010294a806e4fefbeb044fbb7f7d03480debdf76fecb38491ec9e0ebc1665c0e308f9d159e6814a5404977b79f58227ddbfbe81a406f5efbb7f659c248f64f075e0b32e071847ce8acf340a52a02de41de81d0573a367cddb3e6cd9f1a670923d93e584a46ebc167b43f32e0718a782c205a46f15a0580d004edae03700e74ff7a07415ce8d9f376cf9b367c699c248f64f961291baf059ef8dccb81c6102d2378ad00445adf370111ceeeba808b77b789c04702fbc4e0491ddf5165006875000a98dd0302568e6e14812dd6f6c8c098335b42e04cbd9d90d026b0e6e2b813816f6d3409d531d4a34007ffb4fb31ed396ec5bb79ba0bb65259c248ebc165f736b3c2c197edccb81c76d01b09ae501784802a09fb4a5800dac8020d4003f87da53e02d1e4002a83d58c2024a44002a6bd15b00013b4002a4b80b4006dbfeac61012522001535e8ad80009da001525be5a00631eff8e11df1a195d16ea84268971baac7997038cb2c1462c7a07b0d00349ff6bbc813e4903dcc8007ed6f96801547b8ea9621e4723b5ed03dcc800aad6f16801ec4b78bc01ddafed29f0168f2001541eac6101240a001535e8ad80009da001525c05e0036dff5630809205000a9af456c0004ed000a92df2f00318f7fc708ef8d0cae8b75421344b8dd563ccb81c65960a3163d03d86801a4ffb5de409f6a81ee64003f6b7cbc00aa3dc754b10f2c51daf681ee6400556b78bc00f625bc5a00eed6e16d0102507b4a7c05a3c8005507ab1840494880054d7a2b60002768005497016800db7fd58c2024a44002a6bd15b00013b4002a4b7cb400c641c0da006d5eff8e11df1a195d16ea84268971baac7997038cb2c1462c7a07b0d00349ff6bbc813e4903dcc8007ed6f96801547b8ea9621e4723b5ed03dcc800aad6f16801ec4b78bc01f22fed29f0168f2001541eac6101240a001535e8ad80009da001525c05e0036dff5630809205000a9af456c0004ed000a92df2f0031907036801b57bfe38477c6865745baa109a25c6eab1e65c0e32cb0518b1e81ec3400d27fdaef204fb540f732001fb5be5e00551ee3aa58879628ed7b40f732002ab5bc5e007b12de2d007c8b7036810377f7e0408303dbd0204225ddd2902164e6e11810db6f6c5c088235b41a044b5ddd4d022ace6e3bb173cb8b9e1d25dcf327b5f77f33c565d1ad68a91f412276f6ddd8b9e5c5cf0e92ee7993dafbbf99e2b2e8d6b4548fa097c33b23a04c858d8030269406c10828a16be6e4a0ae7445679a001fbdfde9525c9a3cdcf57ef268ad5c4006963780c0075bbbb0200451cdc810027aeee948016673709400c7b7b646006e1ada17003c2cec868020a6f6d5c0119b5b49a009718d8210050a96d3382b696765bc15c931b0de0aeed4d8490dee2bebb986f9a5b59cc37e1afae361bfb16d61f0e02a7eb049b23157d15b0001a44002a6fd4594019d74002a7becdf8700f946f15a0dfad001522f562d008e31000a98fa2bc02f10d000a8de2030020b0f0bd8012e8381ec00abbfbefeae804f7d86762e5330629847d080fdc401fe7b79fd5d009efb0cec5ca660c5308fa101fb88054b0f8ac6c1e3b6da3df6d1ef368f719bda4f69e4762e53093fdec76acc18a6277cb0a7211b30a811174013b6b84dc0211c1e2b1b078edb68f7db47bcda3dc66f693da791d8b94c24ff7c09bb30629853908d985401116b80dc02bbbfeac5a011c6200153dc40a80bb7117e7d28a96540336bd71d5c03d0e01d1767cca33fcdf517ef774470918bb7f8587822f810f660c530fc4d87522e8ad4476e0a31985047a4803c89ef3b80251637cd40405bdeac5a011c6200153dc40a80bb7117e7d28a96540336bd71d5c03d0e01d1767cca33fcdf517ef774470918bb7f8587822f810f660c530fc4d87522e8ad4476e0a31985047a4803c89ef3b802516378d4054fbbbaea02b217de250166aefd9bf0e01f28de2b41bf5a002a45eac5a011c62001531f457805e21a00151bc406004161e17b0025d0703d801577f7dfd5d009efb0cec5ca660c5308fa101fb8803fcf6f3faba013df619d8b94cc18a611f4203f7100a961f158d83c76db47beda3de6d1ee337b49ed3c8ec5ca6127fbd8ed598314c4ef9614e42366150222e80276d709b8042383c56360f1db6d1efb68f79b47b8cded27b4f23b1729849fef8137660c530a7211b30a80222d701b805777fd58b40238c4002a7b88150176e22fcfa5152ca8066d7ae3ab807a1c03a2ecf99467f9bea2fdeee88e123176ff0b0f045f021ecc18a61f89b0ea45d15a88edc146330a08f49007913de77004a2c6f9a8080b7bd58b40238c4002a7b88150176e22fcfa5152ca8066d7ae3ab807a1c03a2ecf99467f9bea2fdeee88e123176ff0b0f045f021ecc18a61f89b0ea45d15a88edc146330a08f49007913de77004a2c6f1a80a9f7775d405643bba4a02bc57dd2502cd2e6e15816926f6c8c0b5db5b42e05b919d90d02e1ae6e2b817366f6d340bafabb6da05f31af516500675d000a9efb37e1c03e51bc56837eb400548bd58b40238c4002a63e8af00bc434002a37880c0082c3c2f6004ba0e07b002aefefbfaba013df619d8b94cc18a611f4203f71007f9ede7f574027bec33b172998314c23e8407ee20152c3e2b1b078edb68f7db47bcda3dc66f693da791d8b94c24ff7b1dab3062989df2c29c846cc2a0445d004edae13700847078ac6c1e3b6da3df6d1ef368f719bda4f69e4762e53093fdf026ecc18a614e423661500445ae03700aeeffab1680471880054f7102a02edc45f9f4a2a59500cdaf5c75700f4380745d9f328cff37d45fbddd11c2462edfe161e08be043d98314c3f1361d48ba2b511db828c661411e9200f227bcee009458df3501016f7ab1680471880054f7102a02edc45f9f4a2a59500cdaf5c75700f4380745d9f328cff37d45fbddd11c2462edfe161e08be043d98314c3f1361d48ba2b511db828c661411e9200f227bcee009458de350153eeeeba80ac85f7894059abbf66fc3807ca378ad06fd6800a917ab1680471880054c7d15e017886800546f101801058785ec009741c0f60055dfdf7f574027bec33b172998314c23e8407ee200ff3dbcfeae804f7d86762e5330629847d080fdc402a587c56360f1db6d1efb68f79b47b8cded27b4f23b1729849fef63b5660c5313be5853908d9854088ba009db5c26e0108e0f158d83c76db47beda3de6d1ee337b49ed3c8ec5ca6127fbe04dd98314c29c846cc2a0088b5c06e015ddff562d008e31000a9ee205405db88bf3e9454b2a019b5eb8eae01e8700e8bb3e6519fe6fa8bf7bba23848c5dbfc2c3c117c087b3062987e26c3a917456a23b70518cc2823d2401e44f79dc0128b1be6a0202def562d008e31000a9ee205405db88bf3e9454b2a019b5eb8eae01e8700e8bb3e6519fe6fa8bf7bba23848c5dbfc2c3c117c087b3062987e26c3a917456a23b70518cc2823d2401e44f79dc0128b1bc6a02a7dddd7501590eee9280af15f74940b34b9b85605a49bdb2302d76d6d0b816e46764340b86b9b8ae05cd9bdb4d02ebed6d36817885769b417cbb1e8ad8000d2200153bd754501e7d352189a90c2f69cd5fbffb26a3dd8b78ca8e964d9030a7c115ce88066d401115775b400bf39d754501e7d352189a90c2f69cd5fbffb26a3dd8b78ca8e964d9030a7c115ce88066d401115771b4016939ea2ca00ceba00152fb80600cfdbdb23006d0d6d0d803916764d401dd31b06a00f8dbdb496301d7180e3a524df24a6c6b8c79e2f3021c57e1088ed35459e4a00835013cdada6f00a38a7a2b600034880054dfb10f000cda80054aedb6800976bd88780066d4002a5769b4008233b236004b58d803002ac0ec0f8366667d15b0001a44002a6bd4594019d74002a7ffed1201ee65c5e8388105c4080eaafb454b2bd3f79c03d0e01d1774cdbb3e65d15a8cf0217be5bbb6925dabd6c103447933a2f4e100691ede750039abef928023a7bfed1201ee65c5e8388105c4080eaafb454b2bd3f79c03d0e01d1774cdbb3e65d15a8cf0217be5bbb6925dabd6c103447933a2f4e100691ede750039af6f12801f65f78940239bbbb0201271cdc810098aeee95804ee73709c028bb7b64601501ada1700ad2cec86805926f6d5c02ddb5b49a017915da6d00ca2cfa8b28033ae80054fffda2403dccb8bd071020b88101d55f68a9657a7ef3807a1c03a2ee99b767ccba2b519e042f7cb776d24bb57ad820688f26745e9c200d23dbcea007357df2500474f7fda2403dccb8bd071020b88101d55f68a9657a7ef3807a1c03a2ee99b767ccba2b519e042f7cb776d24bb57ad820688f26745e9c200d23dbcea00735ede25003ecbef1280473777604024e39b90201315ddd2b009dce6e13805176f6c8c02a035b42e015a59d90d00b24dedab805bb6b693402f233b2da018355d96d01942c6c0f80cca4f659421b9b1ea2ca00ceba00153fdf67805dfeb6400db2002d189668c2732072590306c7d0063e5d38cf59c67aaef32f66f95337b89ed3b8b5d315ae872d72956b878b5c1977991bb1729d59d0cf6447b27833062996662ca9dc65474bd05158e1fec3e85611f423661518cc28bd3845baba2cf2507a3a823d2407ee201b93fbefac2462edfe1411e9379c5ddbfb0cdc397b4ee3b172998314c23e845426a03f710125dede7d6123176ff0a08f49bce2eedfd866e1cbda771d8b94cc18a611f422a13501fb880b790778d5015310da4006d1ffb68f919b872f69e5762e5309489ec76acc18a6277cb0a7ad1b30a811174013b6b80dc039d3fde354054c4369001b47feda3e466e1cbda795d8b94c25227c09bb30629853d68d985401116b7cdc04473bbaea022dd7df2501248f77d9e0177fad90036c800b46259a309cc81c9640c1b1f4018f974e33d6719eabbccbd9be54cdee27b4ee2d74c56ba1cb5ca55ae1e2d7065de646ec5ca7567433d911ec9e0cc18a65998b2a771951d2f41456387fb0fa15847d08d98546330a2f4e116eae8b3c941e8ea08f4901fb8806e4fefbeb0918bb7f85047a4de71776fec3370e5ed3b8ec5ca660c5308fa11509a80fdc404977b79f5848c5dbfc2823d26f38bbb7f619b872f69dc762e5330629847d08a84d407ee202de41de354054c4369001b47feda3e466e1cbda795d8b94c25227b1dab3062989df2c29eb46cc2a0445d004edae03700e74ff78d5015310da4006d1ffb68f919b872f69e5762e5309489f026ecc18a614f5a3661500445adf370111ceeeba808b77b789404702fbc4a0491ddf562d008e31000a98dd0302568e6e15812dd6f6c8c098335b42e04cbd9d90d026b0e6e2b813816f6d3409d531d4efd00a413520f1ec9c2ebc077993b3b50e59b872ec5ca5fc0033d67998314cb60176aafb075310041a802a0a7b5d8001784806f94003f87daecc028784002a83d45a001b124002a6bd28d000aaa4002a4780b4006dbfea2d000d892001535e9468005552001523be5a00631effda99e04cd96662ea86668983baac8198314cae4046074a07b9900349ff6958012b2503d868007ed6f96801547b8e5cc21be2a38f1903d86800aad6f16801ec4778bc01ddafed7660143c2001541ea2d000d77a001535e9468005552001523c05e0036dff5168006bbd000a9af4a34002aa9000a91df2f00318f7fed4cf0266cb33175433344c1dd5640cc18a657202303a503dcc801a4ffb4ac0095d881ec34003f6b7cbc00aa3dc72e610dfa11c78c81ec3400556b78bc00f623bc5a00eed6e16f0102507b5d98050f08005507a8b400362480054d7a51a001554800548f016800db7fd45a001b124002a6bd28d000aaa4002a477cb400c641c0de006d5effda99e04cd96662ea86668983baac8198314cae4046074a07b9900349ff6958012b2503d868007ed6f96801547b8e5cc21be2a38f1903d86800aad6f16801ec4778bc01f22fed7660143c2001541ea2d000d77a001535e9468005552001523c05e0036dff5168006bbd000a9af4a34002aa9000a91df2f0031907037801b57bff6a67813365998baa199a260eeab20660c532b901181d281ee6400d27fda56004aec40f61a001fb5be5e00551ee3973086fd08e3c640f61a002ab5bc5e007b11de2d007c8b7037810377f7e0408303dbd0204225ddd2b02164e6e11810db6f6c5c088235b41a044b5ddd4d022ace6e3bb19a138cd05d25def37455fc5a33d911d2e3c8ae2e412276f6ddd8cd09c6682e92ef79ba2afe2d19ec88e971e457172097c33b23604c858d803026940ec0f828a16be64ba0a98845426a001fbdfde9726162bcc9d57dc4c8a8934006963780c0075bbbb0200451cdc810027aeee958016673709c00c7b7b646006e1ada17003c2cec868020a6f6d5c0119b5b49a009718d81f0050a9ed3282b696765b415c931b0da0aeed5d8470dee2bebb886f9a5b59c437e1afae3a1bfb16d6090e02aaea908703e43541d115929ea2ca00d0ea001537ea2cb00d202001537b6460014dada0d000f8cec81800a573715c006737b69a003dd2db77002c8d7a8b2c0348080054ded91800536b6834003e33b20600295cdc570019cdeda6800f76b69dc009025b4ee00b1d8f456c000691000a9ff456e1cefa5e77d0c06c75fe8822cb51020d0801269ef95801007bd15b873be979df4301b1d7fa208b2d44083420049a7bc5600759efaead82a2d9000a9cde6100486eee8b8026c737034014abbbaae00af9ce2053c86f26c34ab4548fa041a1001a95dc47006d6ded9b803946b68dc01deb3b24600f998d81d0081ededb8804386b69340230abea2ca00ceba001541ea2ca00ceba001537ea2cb00d202001535c04a0036dff516500675d000a9bf5165806901000a9adf2500318f7aeab40290480054ffbaa11b4591d782cebc0775e033ddd1599b92cb81c65b00b0f0e1d5a528ed7b471c020189d004954df7300324f7baa11b4591d782cebc0775e033ddd1599b92cb81c65b00b0f0e1d5a52ea102471c020555100c4e80274a6f398030f7f7ce4019c39bcc20141def4c9a803ffd01fb88007effb4a60020d08020d4003f7fa9dfa014827197cbaf059d4208ce15965c0e3075311edd481554400d27f7cc4007db1d4efd00a4138cbe5d782cea104670acb2e07183a988f6ea40aaa200693fbe5e003ed7df7100524aef95803147bda5300106840106a001fbfd4efd00a4138cbe5d782cea104670acb2e07183a988f6ea40aaa200693fbe62003ed8ea77e805209c65f2ebc167508233856597038c1d4c47b7520555100349fdf2f001f6befb8802927b78ac015dabbc5601849ede7f00c76e6f0b80b8577755c05d739b89a02f5dddd0d01800e6e0180c296f6c8c062935b43a031ed9d93701948c6c1b80ccd6f6db4067b35b48e0347d3d82102948cfd628c19fe68cfd04003f83d58b4023464002a83f24080c6ed4611238a7ddc53eceab207a58b3b557d80d8e8c12f400d25f809c009fbff920436aaba3089103d86e29f7714fb3aac81e962ced55f60363a304bd0039d7df27004d30fab1680468c8005507e481018dda8c224714fbb8a7d9d5640f4b1676aafb01b1d1825e801a4bf0138013f7ff24086d55746112207b0dc53eee29f6755903d2c59daabec06c746097a0073afbe4e009a5ce18300a2b07ab1680468c8005507e481018dda8c224714fbb8a7d9d5640f4b1676aafb01b1d1825e801a4bf0138013f7ff24086d55746112207b0dc53eee29f6755903d2c59daabec06c746097a0073afbe4e009a60e08300524e7041807ea7b78dc0409b7c0fa02255ff562d008d19000aa0fc902031bb518448e29f7714fb3aac81e962ced55f60363a304bd003497e0270027effe4810daaae8c22440f61b8a7ddc53eceab207a58b3b557d80d8e8c12f400e75f7c9c0134c3eac5a011a32001541f920406376a30891c53eee29f6755903d2c59daabec06c746097a00692fc04e004fdffc9021b555d1844881ec3714fbb8a7d9d5640f4b1676aafb01b1d1825e801cebef938026973860c028ac1eac5a011a32001541f920406376a30891c53eee29f6755903d2c59daabec06c746097a00692fc04e004fdffc9021b555d1844881ec3714fbb8a7d9d5640f4b1676aafb01b1d1825e801cebef938026983820c014939c10601fa9ede3701026fefbe8083c6f7df4088a3bd40a20037cb8bff5c5ff8e8fa75f9f5bd32b5813a8f4b1361205b3918def8dc8de2b46cc2a303a5159e6802a0cee8b812a77b79fc09683bbafe04be5cdc2502644ded918134b6b683409ba33b20604e75cdc610278cdedab813ef6b69dc0a0c33b2ee051058d821028d496cb3829516361bc14bd2faede0a68d7d71b05398b6b04829f557541c150f2dac920a91d4d41f054e07ea02a4d654fd58b40238c4002a6fd58bc023d24002a6f6c8c0029b5b41a001f19d9030014ae6e2b800ce6f6d34007ba7b6ee00591af562f008f49000a9bdb23000a6d6d068007c67640c0052b9b8ae00339bdb4d001eed6d3b801204f69dc0163b1e946800578200153fe946e3a2e0bd170182068c01fe45e332055510024d3df2900200f7a51b8e8b82f45c06081a3007f9178cc81554400934f78a400eb3df53cb0569ca001539bcc20090dddd17004d8e6e068029577755c015f39c430c90f0e1873788ae2e40aaa2003529b89200dadbdb3700728d6d1b803bd67648c01f331b0360103dbdb7300870d6d26804615bd58b4023464002a83d58b4023464002a6fd58bc023d24002a6b809c006dbfeac5a011a32001537eac5e011e92001535be4e00631ef621e803ffd000a9ff7a0b3664e3b1729d8b78ec5bb66bc03db64598314cbf6e61bc9ba8dd51da248e3c640336a0092abbee200649ef7a0b3664e3b1729d8b78ec5bb66bc03db64598314cbf6e61bc9ba8dd5d38288ed12408342019b5004e95de710061efef9c803387379840283bde9dfd00a52a05209000fdff6bb1805551017848007eff528d001fb8e2e0e762e53087c1d382ecdc91660c5327df11e48881068400e77f7cc4008831d4a34007ee38b839d8b94c21f074e0bb3724598314c9f7c479222041a10039dfdf2f00220befb9802bc5b7ca4019f3ded76300aaa202f09000fdfea51a003f71c5c1cec5ca610f83a705d9b922cc18a64fbe23c911020d0801cefef988011063a946800fdc717073b1729843e0e9c1766e48b3062993ef88f2444083420073bfbe5e004417df7300578f6f14802e55b78a403333dbcfe01a3dcde17017b2eeeab80c027371340615bbba1a03151cdc03018faded9180ca66b686c0667b3b26e033e18d83701a42dedb680d4a6b692406b9a7b03e053e19fac51833fcd19fa08007f07a8b28033ae8005507e481018dda8c22471032b88191d563cf4fde76d133040d118bf0801a4bf0128013f7ff24086da1f46376a07b99c40cae20647558f3d3f79db44cc1034462fc20073afbe4a009a61f516500675d000aa0fc902031bb518448e2065710323aac79e9fbceda266081a2317e1003497e0250027effe4810db43e8c6ed40f73388195c40c8eab1e7a7ef3b6899820688c5f8400e75f7c940134b9c306014560f516500675d000aa0fc902031bb518448e2065710323aac79e9fbceda266081a2317e1003497e0250027effe4810db43e8c6ed40f73388195c40c8eab1e7a7ef3b6899820688c5f8400e75f7c940134c1c10600a49ce08300fd4f6f1b808136f81f4044abfea2ca00ceba001541f920406376a30891c40cae20647558f3d3f79db44cc1034462fc200692fc04a004fdffc9021b687d18dda81ee671032b88191d563cf4fde76d133040d118bf0801cebef928026987d4594019d74002a83f24080c6ed46112388195c40c8eab1e7a7ef3b6899820688c5f8400d25f8094009fbff920436d0fa31bb503dcce2065710323aac79e9fbceda266081a2317e10039d7df25004d2e70c18051583d4594019d74002a83f24080c6ed46112388195c40c8eab1e7a7ef3b6899820688c5f8400d25f8094009fbff920436d0fa31bb503dcce2065710323aac79e9fbceda266081a2317e10039d7df25004d3070418029273820c03f53dbc6e0204dfdf7d01078defbe8111477a8144006d6715abb8ad59d1f92bf3c77a8ccb02751e9fb8c242d7c09bb37e691bc568d985462c7a2a135005419dd170254ef6f3f812d07775fc097cb9b84e04c89bdb2302696d6d068137467640c09ceb9b8c204f19bdb57027ded6d3b814186765dc0a20b1b03e051a93d9650534ac6c37829ce5f5dbc14fbafae3a0a8816d60905492aea8382a725b591c154da9a8420ab113d305055da86980a78954b484d3c5f23a2229e39d5d55d4f220a6a2da79394f4d4d3cb125a4a2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem replay00 : rejects proof00 (seed false false) = true := by
  decide +kernel

theorem reject00 {R : Inc} (h : Ok R (seed false false)) : False :=
  rejects_sound (p := proof00) (g := (seed false false).g)
    (a := (seed false false).req) replay00 h

end Cage70.Strip.Search

namespace Cage70.Strip
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip
open Cage70.Strip.Search

theorem replay_seven {R : Inc} (h : ValidInc 35 R)
    (binary : ∀ (s : Bool) (x z : Fin 35), (Balance.P (side R s) x z).card ≤ 1)
    (a b : Bool)
    (edges : ∀ i j, Step i j → Adj R (tag a b i) (tag a b j))
    (cross : ∀ (i j : Site), i.1.val + 2 = j.1.val →
      (i.2 = 0 ∧ j.2 = 4 ∨ i.2 = 4 ∧ j.2 = 0) → Far R (tag a b i) (tag a b j)) :
    False := by
  have q := seed_ok h binary a b edges cross
  cases a <;> cases b
  · exact reject00 q
  · exact reject01 q
  · exact reject10 q
  · exact reject11 q

end Cage70.Strip

namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

def Avoid (R : Inc) : Prop := ∀ s, NoFive (side R s)

theorem binary_five {R : Inc} (h : ValidInc 35 R) (perfect : Perfect R) :
    ∃ S : Finset V, S.card = 5 ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → distant R i j := by
  by_contra n
  obtain ⟨F,pr,col⟩ := seven h perfect n
  obtain ⟨T,a,b,hT,bin,edges,cross⟩ := seed_of_projection h perfect pr col
  exact Strip.replay_seven hT bin a b edges cross

theorem Avoid.pair {R : Inc} (n : Avoid R) (h : ValidInc 35 R) :
    ∃ s x z, 2 ≤ pointCount (side R s) x z := by
  by_contra! small
  exact n false (binary_five h fun s x z => Nat.le_of_lt_succ (small s x z))

theorem Avoid.flip {R : Inc} (n : Avoid R) (s : Bool) : Avoid (side R s) := by
  intro t
  cases s <;> cases t
  · exact n false
  · exact n true
  · exact n true
  · exact n false

theorem Avoid.move {R : Inc} (n : Avoid R) (p : Perms) : Avoid (renamed R p) := by
  intro s bad
  obtain ⟨S,count,d⟩ := bad
  apply n s
  refine ⟨S.map (p s).toEmbedding,by rw [card_map,count],?_⟩
  intro u hu v hv ne
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
  exact (renamed_distant R p s x y).mp
    (d _ hx _ hy (fun e => ne (congrArg (p s) e)))

end Cage70.Twins

/-! ## A count of at least two
Choose opposite roots and label both radius-three trees. In the short case
the first leaf in each tree coincides with the first depth-two vertex of the
other. Extend all remaining distinct labels to permutations. -/
namespace Cage70.Twins

open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

def leaf (short : Bool) (u : Fin 12) : Fin 35 :=
  if short && u == 0 then 4 else Fin.ofNat 35 (10 + u.val)

structure Trees (short : Bool) (R : Inc) : Prop where
  one : ∀ (s : Bool) (i : Fin 3), side R s 0 (Fin.ofNat 35 (1 + i.val)) = true
  two : ∀ (s : Bool) (i : Fin 6),
    side R (!s) (Fin.ofNat 35 (1 + i.val / 2)) (Fin.ofNat 35 (4 + i.val)) = true
  three : ∀ (s : Bool) (i : Fin 12),
    side R s (Fin.ofNat 35 (4 + i.val / 2)) (leaf short i) = true
  remote : ∀ (s : Bool) (i : Fin 3), (short = false ∨ i ≠ 0) →
    distant (side R s) 0 (Fin.ofNat 35 (1 + i.val))

end Cage70.Twins

namespace Cage70.Twins

open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

def up (j : Fin 6) : Fin 3 := ⟨j.val / 2, by omega⟩
def down (k : Fin 12) : Fin 6 := ⟨k.val / 2, by omega⟩
def bit6 (j : Fin 6) : Fin 2 := ⟨j.val % 2, by omega⟩
def bit12 (k : Fin 12) : Fin 2 := ⟨k.val % 2, by omega⟩

theorem ordered {n : ℕ} (S : Finset V) (hn : S.card = n + 1)
    (z : V) (keep : Prop) (hz : keep → z ∈ S) :
    ∃ a : Fin (n+1) → V, Function.Injective a ∧ (∀ i, a i ∈ S) ∧ (keep → a 0 = z) := by
  classical
  have hc : Fintype.card (Fin (n+1)) = Fintype.card (↥S) := by
    rw [Fintype.card_fin, Fintype.card_coe, hn]
  let e := Fintype.equivOfCardEq hc
  by_cases hk : keep
  · let j := e.symm ⟨z, hz hk⟩
    let f := (Equiv.swap 0 j).trans e
    refine ⟨fun i => (f i).val, fun i k he => f.injective (Subtype.ext he),
      fun i => (f i).property, fun _ => ?_⟩
    change (e (Equiv.swap 0 j 0)).val = z
    rw [Equiv.swap_apply_left]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hz hk⟩)
  · exact ⟨fun i => (e i).val, fun i k he => e.injective (Subtype.ext he),
      fun i => (e i).property, fun bad => (hk bad).elim⟩

variable {R : Inc} {x z : V}

theorem children (h : ValidInc 35 R) (x y z : V) (xy : R x y = true)
    (keep : Prop) (hz : keep → R x z = true ∧ z ≠ y) :
    ∃ a : Fin 2 → V, Function.Injective a ∧
      (∀ i, R x (a i) = true ∧ a i ≠ y) ∧ (keep → a 0 = z) := by
  let S := univ.filter fun j => R x j = true
  have hy : y ∈ S := mem_filter.mpr ⟨mem_univ _, xy⟩
  have cnt : (S.erase y).card = 1 + 1 := by
    rw [card_erase_of_mem hy, show S.card = 3 from h.rows x]
  obtain ⟨a, inj, inside, base⟩ := ordered (S.erase y) cnt z keep
    (fun hkeep => mem_erase.mpr ⟨(hz hkeep).2, mem_filter.mpr ⟨mem_univ _, (hz hkeep).1⟩⟩)
  refine ⟨a, inj, ?_, base⟩
  intro i
  have e := mem_erase.mp (inside i)
  exact ⟨(mem_filter.mp e.2).2, e.1⟩

structure Branches (R : Inc) (x : V) where
  a : Fin 3 → V
  b : Fin 6 → V
  c : Fin 12 → V
  first : ∀ i, R x (a i) = true
  second : ∀ j, R (b j) (a (up j)) = true
  third : ∀ k, R (b (down k)) (c k) = true
  ai : Function.Injective a
  bi : Function.Injective b
  ci : Function.Injective c
  root : ∀ j, b j ≠ x
  diff : ∀ i k, a i ≠ c k

def Begins (R : Inc) (x u v w : V) : Prop :=
  R x u = true ∧ R v u = true ∧ v ≠ x ∧ R v w = true ∧ w ≠ u

def PrefixRule (t : Branches R x) (u v w : V) (keep : Prop) : Prop :=
  keep → t.a 0 = u ∧ t.b 0 = v ∧ t.c 0 = w

theorem grow (h : ValidInc 35 R) (x u v w : V) (keep : Prop)
    (data : keep → Begins R x u v w) :
    ∃ t : Branches R x, PrefixRule t u v w keep := by
  obtain ⟨a, ai, ha, a0⟩ := ordered (n := 2)
    (univ.filter fun j => R x j = true) (h.rows x) u keep
    (fun hk => mem_filter.mpr ⟨mem_univ _, (data hk).1⟩)
  have ea (i : Fin 3) := (mem_filter.mp (ha i)).2
  have two (i : Fin 3) := children h.transpose (a i) x v (ea i) (keep ∧ i = 0) (by
    rintro ⟨hk, rfl⟩
    rw [a0 hk]
    exact ⟨(data hk).2.1, (data hk).2.2.1⟩)
  choose f fi hf f0 using two
  let b (j : Fin 6) := f (up j) (bit6 j)
  have eb (j : Fin 6) : R (b j) (a (up j)) = true := (hf _ _).1
  have bx (j : Fin 6) : b j ≠ x := (hf _ _).2
  have b0 (hk : keep) : b 0 = v := f0 0 ⟨hk, rfl⟩
  have bi : Function.Injective b := by
    intro j k eq
    have h1 := eb k
    rw [← eq] at h1
    have uv := ai (h.pair _ _ _ _ (bx j) (eb j) (ea _) h1 (ea _))
    change f (up j) (bit6 j) = f (up k) (bit6 k) at eq
    rw [uv] at eq
    have bad := fi _ eq
    have aux : ∀ j k, up j = up k → bit6 j = bit6 k → j = k := by decide
    exact aux j k uv bad
  have three (j : Fin 6) := children h (b j) (a (up j)) w (eb j) (keep ∧ j = 0) (by
    rintro ⟨hk, rfl⟩
    change R (b 0) w = true ∧ w ≠ a 0
    rw [a0 hk, b0 hk]
    exact (data hk).2.2.2)
  choose g gi hg g0 using three
  let c (k : Fin 12) := g (down k) (bit12 k)
  have ec (k : Fin 12) : R (b (down k)) (c k) = true := (hg _ _).1
  have diff (i : Fin 3) (k : Fin 12) : a i ≠ c k := by
    intro eq
    have ex := ea i
    rw [eq] at ex
    exact (hg (down k) (bit12 k)).2
      (h.pair _ _ _ _ (bx _) (ec k) ex (eb _) (ea _))
  have ci : Function.Injective c := by
    intro k l eq
    have t := ec l
    rw [← eq] at t
    have uv : down k = down l := by
      by_contra ne
      exact h.no_6cycle (bi.ne ne) (bx _) (bx _) (diff _ k).symm
        (ec k) t (eb _) (ea _) (ea _) (eb _)
    change g (down k) (bit12 k) = g (down l) (bit12 l) at eq
    rw [uv] at eq
    have bad := gi _ eq
    have aux : ∀ j k, down j = down k → bit12 j = bit12 k → j = k := by decide
    exact aux k l uv bad
  exact ⟨⟨a,b,c,ea,eb,ec,ai,bi,ci,bx,diff⟩,
    fun hk => ⟨a0 hk, b0 hk, g0 0 ⟨hk,rfl⟩⟩⟩

end Cage70.Twins

namespace Cage70.Twins

open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

def dual (R : Inc) : Inc := fun l x => R x l

variable {R : Inc} {x z : V}

theorem rev_distance {x y : V} (h : distant R x y) : distant R y x := by
  have e : Far R (false,x) (false,y) := ⟨rfl,h⟩
  exact (far_symm e).2

theorem dual_count (h : ValidInc 35 R) (x z : V) :
    pointCount (dual R) z x = pointCount R x z := by
  rw [counts_equal h]
  unfold pointCount lineCount
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun e => ⟨e.2,rev_distance e.1⟩,fun e => ⟨rev_distance e.2,e.1⟩⟩

theorem near_forbidden (e : 2 ≤ pointCount R x z) {y : V} (hy : R y z = true) :
    x ≠ y ∧ ¬ linked R x y := by
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < pointCount R x z by omega)
  obtain ⟨du, uz⟩ := (mem_filter.mp hu).2
  constructor
  · intro eq
    subst y
    exact du.2.1 ⟨du.1, z, hy, uz⟩
  · intro link
    by_cases same : y = u
    · subst y
      exact du.2.1 link
    · exact du.2.2 y ⟨link, same, z, hy, uz⟩

theorem all_remote (h : ValidInc 35 R) (e : 3 ≤ pointCount R x z)
    {y : V} (hy : R y z = true) : distant R x y := by
  have eq : (univ.filter fun u => distant R x u ∧ R u z = true) =
      univ.filter fun u => R u z = true := by
    apply eq_of_subset_of_card_le
    · exact fun _ hu => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.2⟩
    · rw [h.cols]
      exact e
  exact (mem_filter.mp (show y ∈ univ.filter (fun u => distant R x u ∧ R u z = true)
    by rw [eq]; exact mem_filter.mpr ⟨mem_univ _, hy⟩)).2.1

theorem other_remote (h : ValidInc 35 R) (e : 2 ≤ pointCount R x z)
    {d y : V} (hd : R d z = true) (nd : ¬ distant R x d)
    (hy : R y z = true) (ne : y ≠ d) : distant R x y := by
  have eq : (univ.filter fun u => distant R x u ∧ R u z = true) =
      (univ.filter fun u => R u z = true).erase d := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨du, uz⟩ := (mem_filter.mp hu).2
      exact mem_erase.mpr ⟨fun he => nd (he ▸ du), mem_filter.mpr ⟨mem_univ _, uz⟩⟩
    · have dm : d ∈ univ.filter (fun u => R u z = true) := mem_filter.mpr ⟨mem_univ _,hd⟩
      rw [card_erase_of_mem dm, h.cols]
      exact e
  have mem : y ∈ (univ.filter (fun u => R u z = true)).erase d := mem_erase.mpr
    ⟨ne, mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  rw [← eq] at mem
  exact (mem_filter.mp mem).2.1

structure Bridge (R : Inc) (x z a b c d : V) : Prop where
  left : Begins R x a b c
  right : Begins (dual R) z d c b
  missX : ¬ distant R x d
  missZ : ¬ distant (dual R) z a

theorem bridge (h : ValidInc 35 R) (e : 2 ≤ pointCount R x z)
    (lt : pointCount R x z < 3) : ∃ a b c d, Bridge R x z a b c d := by
  have ex : ∃ d, R d z = true ∧ ¬ distant R x d := by
    by_contra! bad
    have sub : (univ.filter fun u => R u z = true) ⊆
        univ.filter fun u => distant R x u ∧ R u z = true := by
      intro u hu
      have uz := (mem_filter.mp hu).2
      exact mem_filter.mpr ⟨mem_univ _, bad u uz, uz⟩
    have le := card_le_card sub
    rw [h.cols] at le
    exact (not_le.mpr lt) le
  obtain ⟨d, dz, nd⟩ := ex
  obtain ⟨xd, no⟩ := near_forbidden e dz
  obtain ⟨b, ⟨xb, a, xa, ba⟩, bd, c, bc, dc⟩ :
      ∃ b, linked R x b ∧ linked R b d := by
    by_contra bad
    exact nd ⟨xd, no, fun _ pair => bad ⟨_,pair⟩⟩
  have ca : c ≠ a := by
    intro eq
    exact no ⟨xd, a, xa, eq ▸ dc⟩
  have cz : c ≠ z := by
    intro eq
    exact (near_forbidden e (y := b) (eq ▸ bc)).2 ⟨xb,a,xa,ba⟩
  refine ⟨a,b,c,d,⟨xa,ba,xb.symm,bc,ca⟩,⟨dz,dc,cz,bc,bd⟩,nd,?_⟩
  intro far
  exact far.2.2 c ⟨⟨cz.symm,d,dz,dc⟩,ca,b,bc,ba⟩

structure Pair (R : Inc) (x z : V) (short : Bool)
    (t : Branches R x) (u : Branches (dual R) z) : Prop where
  remoteX : ∀ i, short = false ∨ i ≠ 0 → distant R x (u.a i)
  remoteZ : ∀ i, short = false ∨ i ≠ 0 → distant (dual R) z (t.a i)
  overlapX : short = true → t.b 0 = u.c 0
  overlapZ : short = true → u.b 0 = t.c 0

theorem choose_pair (h : ValidInc 35 R) (x z : V) (e : 2 ≤ pointCount R x z) :
    ∃ (short : Bool) (t : Branches R x) (u : Branches (dual R) z), Pair R x z short t u := by
  have ed : 2 ≤ pointCount (dual R) z x := by rw [dual_count h]; exact e
  by_cases big : 3 ≤ pointCount R x z
  · obtain ⟨t, _⟩ := grow h x 0 0 0 False (fun bad => bad.elim)
    obtain ⟨u, _⟩ := grow (R := dual R) h.transpose z 0 0 0 False (fun bad => bad.elim)
    have big' : 3 ≤ pointCount (dual R) z x := by rw [dual_count h]; exact big
    exact ⟨false,t,u,fun i _ => all_remote h big (u.first i),
      fun i _ => all_remote h.transpose big' (t.first i), by simp, by simp⟩
  obtain ⟨a,b,c,d,p⟩ := bridge h e (lt_of_not_ge big)
  obtain ⟨t, ta⟩ := grow h x a b c True (fun _ => p.left)
  obtain ⟨u, ud⟩ := grow (R := dual R) h.transpose z d c b True (fun _ => p.right)
  obtain ⟨t0,t1,t2⟩ := ta trivial
  obtain ⟨u0,u1,u2⟩ := ud trivial
  refine ⟨true,t,u,?_,?_,fun _ => t1.trans u2.symm,fun _ => u1.trans t2.symm⟩
  · intro i hi
    apply other_remote h e p.right.1 p.missX (u.first i)
    rw [← u0]
    exact u.ai.ne (hi.resolve_left (by decide))
  · intro i hi
    apply other_remote (R := dual R) h.transpose ed p.left.1 p.missZ (t.first i)
    rw [← t0]
    exact t.ai.ne (hi.resolve_left (by decide))

end Cage70.Twins

namespace Cage70.Twins

open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

variable {R : Inc} {x z : V} {short : Bool}
  {t : Branches R x} {u : Branches (dual R) z}

theorem link_second (t : Branches R x) (j : Fin 6) : linked R x (t.b j) :=
  ⟨(t.root j).symm, t.a (up j), t.first _, t.second _⟩

theorem link_third (u : Branches (dual R) z) (k : Fin 12) :
    linked R (u.a (up (down k))) (u.c k) :=
  ⟨u.diff _ _, u.b (down k), u.second _, u.third _⟩

theorem cross_eq (h : ValidInc 35 R) (e : 2 ≤ pointCount R x z)
    (rem : ∀ i, short = false ∨ i ≠ 0 → distant R x (u.a i))
    (ov : short = true → t.b 0 = u.c 0) (j : Fin 6) (k : Fin 12) :
    t.b j = u.c k ↔ short = true ∧ j = 0 ∧ k = 0 := by
  constructor
  · intro eq
    have link := link_third u k
    rw [← eq] at link
    have bad : ¬ (short = false ∨ up (down k) ≠ 0) := by
      intro alt
      have rev : linked R (t.b j) (u.a (up (down k))) := by
        obtain ⟨ne,l,p,q⟩ := link
        exact ⟨ne.symm,l,q,p⟩
      exact (rem _ alt).2.2 _ ⟨link_second t j, rev⟩
    have hs : short = true := by
      cases short
      · exact (bad (Or.inl rfl)).elim
      · rfl
    have hu : up (down k) = 0 := by by_contra ne; exact bad (Or.inr ne)
    rw [hu] at link
    have near : x ≠ u.a 0 := (near_forbidden e (u.first 0)).1
    have first : linked R (u.a 0) (t.b 0) := by
      rw [ov hs]
      exact link_third u 0
    have bj := h.sq x (u.a 0) (t.b j) (t.b 0) near (link_second t j) link
      (link_second t 0) first
    exact ⟨hs, t.bi bj, u.ci (eq.symm.trans (bj.trans (ov hs)))⟩
  · rintro ⟨hs,rfl,rfl⟩
    exact ov hs

abbrev Code := Unit ⊕ Fin 3 ⊕ Fin 6 ⊕ Fin 12

def label (short : Bool) : Code → V
  | .inl _ => 0
  | .inr (.inl i) => Fin.ofNat 35 (1 + i.val)
  | .inr (.inr (.inl j)) => Fin.ofNat 35 (4 + j.val)
  | .inr (.inr (.inr k)) => leaf short k

def value (t : Branches R x) (u : Branches (dual R) z) : Code → V
  | .inl _ => x
  | .inr (.inl i) => u.a i
  | .inr (.inr (.inl j)) => t.b j
  | .inr (.inr (.inr k)) => u.c k

def same (short : Bool) : Code → Code → Bool
  | .inl _, .inl _ => true
  | .inr (.inl i), .inr (.inl j) => decide (i = j)
  | .inr (.inr (.inl i)), .inr (.inr (.inl j)) => decide (i = j)
  | .inr (.inr (.inr i)), .inr (.inr (.inr j)) => decide (i = j)
  | .inr (.inr (.inl j)), .inr (.inr (.inr k)) => decide (short = true ∧ j = 0 ∧ k = 0)
  | .inr (.inr (.inr k)), .inr (.inr (.inl j)) => decide (short = true ∧ j = 0 ∧ k = 0)
  | _, _ => false

set_option maxHeartbeats 1000000 in
theorem labels_agree : ∀ short a b, label short a = label short b ↔ same short a b = true := by
  decide +kernel

theorem values_agree (h : ValidInc 35 R) (e : 2 ≤ pointCount R x z)
    (rem : ∀ i, short = false ∨ i ≠ 0 → distant R x (u.a i))
    (ov : short = true → t.b 0 = u.c 0) (a b : Code) :
    value t u a = value t u b ↔ same short a b = true := by
  have xa (i) : x ≠ u.a i := (near_forbidden e (u.first i)).1
  have xc (k) : x ≠ u.c k := by
    intro eq
    have l := link_third u k
    rw [← eq] at l
    obtain ⟨ne,q,p,qx⟩ := l
    exact (near_forbidden e (u.first (up (down k)))).2 ⟨ne.symm,q,qx,p⟩
  have ab (i j) : u.a i ≠ t.b j := by
    intro eq
    have l := link_second t j
    rw [← eq] at l
    exact (near_forbidden e (u.first i)).2 l
  have truth (P : Prop) [Decidable P] : P ↔ decide P = true := ⟨fun h => decide_eq_true h,of_decide_eq_true⟩
  have no {i j : V} (ne : i ≠ j) : i = j ↔ false = true :=
    ⟨fun he => (ne he).elim, fun he => (Bool.false_ne_true he).elim⟩
  rcases a with _ | i | j | k <;> rcases b with _ | r | s | w
  · exact iff_of_true rfl rfl
  · exact no (xa r)
  · exact no (t.root s).symm
  · exact no (xc w)
  · exact no (xa i).symm
  · exact u.ai.eq_iff.trans (truth _)
  · exact no (ab i s)
  · exact no (u.diff i w)
  · exact no (t.root j)
  · exact no (ab r j).symm
  · exact t.bi.eq_iff.trans (truth _)
  · exact (cross_eq h e rem ov j w).trans (truth _)
  · exact no (xc k).symm
  · exact no (u.diff r k).symm
  · exact eq_comm.trans ((cross_eq h e rem ov s k).trans (truth _))
  · exact u.ci.eq_iff.trans (truth _)

end Cage70.Twins

namespace Cage70.Twins

open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

theorem extend_labels {α : Type} [Fintype α] (f g : α → V)
    (agreement : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ p : Equiv.Perm V, ∀ a, p (f a) = g a := by
  classical
  have aux (S : Finset α) : ∃ p : Equiv.Perm V, ∀ a ∈ S, p (f a) = g a := by
    induction S using Finset.induction_on with
    | empty => exact ⟨Equiv.refl _, by simp⟩
    | @insert a S _ ih =>
      obtain ⟨p,hp⟩ := ih
      by_cases seen : ∃ b ∈ S, f a = f b
      · obtain ⟨b,hb,eq⟩ := seen
        refine ⟨p, ?_⟩
        intro i hi
        rcases mem_insert.mp hi with rfl | h
        · rw [eq, hp b hb, (agreement _ _).mp eq]
        · exact hp i h
      · refine ⟨p.trans (Equiv.swap (p (f a)) (g a)), ?_⟩
        intro i hi
        rcases mem_insert.mp hi with rfl | h
        · exact Equiv.swap_apply_left _ _
        · have left : p (f i) ≠ p (f a) :=
            fun he => seen ⟨i,h,(p.injective he).symm⟩
          have right : p (f i) ≠ g a := by
            rw [hp i h]
            exact fun he => seen ⟨i,h,(agreement _ _).mpr he.symm⟩
          exact (Equiv.swap_apply_of_ne_of_ne left right).trans (hp i h)
  obtain ⟨p,hp⟩ := aux univ
  exact ⟨p,fun a => hp a (mem_univ _)⟩

variable {R : Inc} {x z : V} {short : Bool}
  {t : Branches R x} {u : Branches (dual R) z}

structure Names (short : Bool) (t : Branches R x) (u : Branches (dual R) z)
    (p : Equiv.Perm V) : Prop where
  root : p 0 = x
  one : ∀ i : Fin 3, p (Fin.ofNat 35 (1 + i.val)) = u.a i
  two : ∀ j : Fin 6, p (Fin.ofNat 35 (4 + j.val)) = t.b j
  three : ∀ k : Fin 12, p (leaf short k) = u.c k

theorem name_side (h : ValidInc 35 R) (e : 2 ≤ pointCount R x z)
    (rem : ∀ i, short = false ∨ i ≠ 0 → distant R x (u.a i))
    (ov : short = true → t.b 0 = u.c 0) : ∃ p, Names short t u p := by
  obtain ⟨p,hp⟩ := extend_labels (label short) (value t u)
    (fun a b => (labels_agree short a b).trans (values_agree h e rem ov a b).symm)
  exact ⟨p, hp (.inl ()), fun i => hp (.inr (.inl i)),
    fun j => hp (.inr (.inr (.inl j))), fun k => hp (.inr (.inr (.inr k)))⟩

theorem edges_of_names {p q : Equiv.Perm V} (hp : Names short t u p)
    (hq : Names (R := dual R) short u t q) :
    (∀ i : Fin 3, R (p 0) (q (Fin.ofNat 35 (1 + i.val))) = true) ∧
    (∀ j : Fin 6, R (p (Fin.ofNat 35 (4 + j.val))) (q (Fin.ofNat 35 (1 + j.val / 2))) = true) ∧
    (∀ k : Fin 12, R (p (Fin.ofNat 35 (4 + k.val / 2))) (q (leaf short k)) = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [hp.root, hq.one i]
    exact t.first i
  · intro j
    change R (p (Fin.ofNat 35 (4+j.val))) (q (Fin.ofNat 35 (1+(up j).val))) = true
    rw [hp.two j, hq.one (up j)]
    exact t.second j
  · intro k
    change R (p (Fin.ofNat 35 (4+(down k).val))) (q (leaf short k)) = true
    rw [hp.two (down k), hq.three k]
    exact t.third k

theorem normalize_trees (h : ValidInc 35 R) (x z : V) (e : 2 ≤ pointCount R x z) :
    ∃ (p : Perms) (short : Bool), Trees short (renamed R p) := by
  obtain ⟨short, t, u, pair⟩ := choose_pair h x z e
  obtain ⟨p,hp⟩ := name_side h e pair.remoteX pair.overlapX
  have ed : 2 ≤ pointCount (dual R) z x := by rw [dual_count h]; exact e
  obtain ⟨q,hq⟩ := name_side (R := dual R) (t := u) (u := t) h.transpose ed
    pair.remoteZ pair.overlapZ
  let pp : Perms := fun s => if s then q else p
  have f := edges_of_names hp hq
  have g := edges_of_names (R := dual R) (t := u) (u := t) hq hp
  refine ⟨pp,short,?_,?_,?_,?_⟩
  · intro s i
    cases s
    · exact f.1 i
    · exact g.1 i
  · intro s j
    cases s
    · exact f.2.1 j
    · exact g.2.1 j
  · intro s k
    cases s
    · exact f.2.2 k
    · exact g.2.2 k
  · intro s i hi
    rw [renamed_distant]
    cases s
    · change distant R (p 0) (p (Fin.ofNat 35 (1 + i.val)))
      rw [hp.root, hp.one i]
      exact pair.remoteX i hi
    · change distant (dual R) (q 0) (q (Fin.ofNat 35 (1 + i.val)))
      rw [hq.root, hq.one i]
      exact pair.remoteZ i hi

end Cage70.Twins

namespace Cage70.Twins

open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

abbrev P6 := Equiv.Perm (Fin 6)
abbrev P12 := Equiv.Perm (Fin 12)

def evenSlot (i : Fin 3) : Fin 6 := ⟨2 * i.val, by omega⟩

theorem up_slot : ∀ i, up (evenSlot i) = i := by decide

def rootOrder (p : P6) (i : Fin 3) : Fin 3 := up (p (evenSlot i))

abbrev Respects (p : P6) := ∀ i j : Fin 6,
  i.val / 2 = j.val / 2 ↔ (p i).val / 2 = (p j).val / 2

theorem rootOrder_up {p : P6} (hp : Respects p) (j : Fin 6) :
    rootOrder p (up j) = up (p j) := by
  apply Fin.ext
  apply (hp (evenSlot (up j)) j).mp
  exact congrArg Fin.val (up_slot (up j))

theorem sibling_iff (p : P6)
    (hp : ∀ i j : Fin 6, i.val / 2 = j.val / 2 → (p i).val / 2 = (p j).val / 2) :
    Respects p := by
  have lift (j : Fin 6) : rootOrder p (up j) = up (p j) :=
    Fin.ext (hp (evenSlot (up j)) j (congrArg Fin.val (up_slot (up j))))
  have sur : Function.Surjective (rootOrder p) := by
    intro i
    refine ⟨up (p.symm (evenSlot i)), ?_⟩
    rw [lift, p.apply_symm_apply, up_slot]
  have inj := (Finite.surjective_iff_bijective.mp sur).1
  intro i j
  refine ⟨hp i j, ?_⟩
  intro eq
  have e : up (p i) = up (p j) := Fin.ext eq
  rw [← lift, ← lift] at e
  exact congrArg Fin.val (inj e)

theorem rootOrder_inj {p : P6} (hp : Respects p) : Function.Injective (rootOrder p) := by
  intro i j eq
  have uv : up (evenSlot i) = up (evenSlot j) :=
    Fin.ext ((hp _ _).mpr (congrArg Fin.val eq))
  rwa [up_slot, up_slot] at uv

theorem rootOrder_fix {p : P6} (hp : p 0 = 0) : rootOrder p 0 = 0 := by
  change up (p 0) = 0
  rw [hp]
  rfl

def move (a : Fin 3 → Fin 3) (p : P6) (q : P12) : Code → Code
  | .inl _ => .inl ()
  | .inr (.inl i) => .inr (.inl (a i))
  | .inr (.inr (.inl j)) => .inr (.inr (.inl (p j)))
  | .inr (.inr (.inr k)) => .inr (.inr (.inr (q k)))

theorem move_same {short : Bool} {a : Fin 3 → Fin 3} {p : P6} {q : P12}
    (ha : Function.Injective a) (hp : short = true → p 0 = 0)
    (hq : short = true → q 0 = 0) (x y : Code) :
    same short (move a p q x) (move a p q y) = same short x y := by
  have ov (j : Fin 6) (k : Fin 12) :
      (short = true ∧ p j = 0 ∧ q k = 0) ↔ (short = true ∧ j = 0 ∧ k = 0) := by
    constructor
    · rintro ⟨hs,x,y⟩
      exact ⟨hs,p.injective (x.trans (hp hs).symm),q.injective (y.trans (hq hs).symm)⟩
    · rintro ⟨hs,rfl,rfl⟩
      exact ⟨hs,hp hs,hq hs⟩
  rcases x with _ | i | j | k <;> rcases y with _ | r | s | w <;>
    simp [move, same, ha.eq_iff, ov]

def Spare (short : Bool) (x : V) := 22 ≤ x.val ∨ short = true ∧ x = 10

theorem used_label : ∀ short i, ¬ Spare short (label short i) := by
  unfold Spare
  decide +kernel

theorem extend_fixed {short : Bool} (m : Code → Code)
    (hm : ∀ i j, same short (m i) (m j) = same short i j) :
    ∃ r : Equiv.Perm V, (∀ i, r (label short i) = label short (m i)) ∧
      ∀ x, Spare short x → r x = x := by
  classical
  let U := {x : V // Spare short x}
  let f : Code ⊕ U → V := Sum.elim (label short) Subtype.val
  let g : Code ⊕ U → V := Sum.elim (fun i => label short (m i)) Subtype.val
  have dis (i : Code) (x : U) : label short i ≠ x.val := by
    intro eq
    exact used_label short i (eq.symm ▸ x.property)
  have eq : ∀ i j, f i = f j ↔ g i = g j := by
    rintro (i | x) (j | y)
    · change label short i = label short j ↔ label short (m i) = label short (m j)
      rw [labels_agree, labels_agree, hm]
    · exact iff_of_false (dis i y) (dis (m i) y)
    · exact iff_of_false (dis j x).symm (dis (m j) x).symm
    · exact Iff.rfl
  obtain ⟨r,hr⟩ := extend_labels f g eq
  exact ⟨r,fun i => hr (.inl i),fun x hx => hr (.inr ⟨x,hx⟩)⟩

theorem reorder_trees {short : Bool} {R : Inc} (t : Trees short R)
    (p : Bool → Equiv.Perm (Fin 6)) (q : Bool → Equiv.Perm (Fin 12))
    (hp : ∀ s (i j : Fin 6), i.val / 2 = j.val / 2 ↔ (p s i).val / 2 = (p s j).val / 2)
    (hp0 : short = true → ∀ s, p s 0 = 0)
    (hq : ∀ s (i : Fin 12), (q s i).val / 2 = (p s ⟨i.val / 2, by omega⟩).val)
    (hq0 : short = true → ∀ s, q s 0 = 0) :
    ∃ r : Perms, Trees short (renamed R r) ∧
      (∀ s i, r (!s) (leaf short i) = leaf short (q s i)) ∧
      (∀ s x, (22 ≤ x.val ∨ short = true ∧ x = 10) → r s x = x) := by
  have all (s : Bool) := extend_fixed (short := short)
    (move (rootOrder (p (!s))) (p s) (q (!s)))
    (move_same (rootOrder_inj (hp (!s))) (fun e => hp0 e s) (fun e => hq0 e (!s)))
  choose r maps fixed using all
  have zero (s : Bool) : r s 0 = 0 := maps s (.inl ())
  have one (s : Bool) (i : Fin 3) :
      r (!s) (Fin.ofNat 35 (1+i.val)) = Fin.ofNat 35 (1+(rootOrder (p s) i).val) := by
    have e := maps (!s) (.inr (.inl i))
    rw [Bool.not_not] at e
    exact e
  have two (s : Bool) (j : Fin 6) :
      r s (Fin.ofNat 35 (4+j.val)) = Fin.ofNat 35 (4+(p s j).val) :=
    maps s (.inr (.inr (.inl j)))
  have three (s : Bool) (i : Fin 12) :
      r (!s) (leaf short i) = leaf short (q s i) := by
    have e := maps (!s) (.inr (.inr (.inr i)))
    rw [Bool.not_not] at e
    exact e
  refine ⟨r,?_,three,fixed⟩
  constructor
  · intro s i
    rw [renamed_side]
    change side R s (r s 0) (r (!s) (Fin.ofNat 35 (1+i.val))) = true
    rw [zero, one]
    exact t.one _ _
  · intro s j
    rw [renamed_side, Bool.not_not]
    change side R (!s) (r (!s) (Fin.ofNat 35 (1+(up j).val)))
      (r s (Fin.ofNat 35 (4+j.val))) = true
    rw [one, two, rootOrder_up (hp s)]
    exact t.two s (p s j)
  · intro s k
    rw [renamed_side]
    change side R s (r s (Fin.ofNat 35 (4+(down k).val))) (r (!s) (leaf short k)) = true
    have eq : p s (down k) = down (q s k) := Fin.ext (hq s k).symm
    rw [two, three, eq]
    exact t.three s (q s k)
  · intro s i hi
    rw [renamed_distant, zero]
    have e := one (!s) i
    rw [Bool.not_not] at e
    rw [e]
    apply t.remote
    rcases hi with long | ni
    · exact Or.inl long
    · cases hs : short
      · exact Or.inl rfl
      · right
        intro bad
        exact ni (rootOrder_inj (hp (!s)) (bad.trans (rootOrder_fix (hp0 hs (!s))).symm))

end Cage70.Twins

namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

def parent (i : Fin 12) : V := Fin.ofNat 35 (4 + i.val / 2)
def arm (i : Fin 12) : V := Fin.ofNat 35 (1 + i.val / 4)
def active (b : Bool) (i : Fin 12) := b = false ∨ 2 ≤ i.val
instance (b : Bool) (i : Fin 12) : Decidable (active b i) := by unfold active; infer_instance
def branch (b : Bool) (i : Fin 12) := b = false ∨ i ≠ 0
instance (b : Bool) (i : Fin 12) : Decidable (branch b i) := by unfold branch; infer_instance

theorem leaf_inj (b : Bool) : Function.Injective (leaf b) := by
  intro i j
  revert b i j
  decide

theorem parent_pos (i : Fin 12) : (0 : V) ≠ parent i := by revert i; decide
theorem arm_ne (b : Bool) (i : Fin 12) : arm i ≠ leaf b i := by revert b i; decide
theorem active_ne (b : Bool) (i : Fin 12) (a : active b i) (j : Fin 12) :
    leaf b i ≠ parent j := by revert b i j; decide

variable {b : Bool} {R : Inc} {s : Bool} {i j : Fin 12} {x : V}

theorem Trees.up (t : Trees b R) (s : Bool) (i : Fin 12) : side R s 0 (arm i) = true :=
  t.one s ⟨i.val / 4,by omega⟩

theorem Trees.back (t : Trees b R) (s : Bool) (i : Fin 12) :
    side R s (parent i) (arm i) = true := by
  have e := t.two s ⟨i.val / 2,by omega⟩
  rw [side_flip] at e
  change side R s (parent i) (Fin.ofNat 35 (1 + (i.val / 2) / 2)) = true at e
  rw [Nat.div_div_eq_div_mul] at e
  exact e

theorem Trees.last (t : Trees b R) (s : Bool) (i : Fin 12) :
    side R s (parent i) (leaf b i) = true := t.three s i

theorem Trees.twoLink (t : Trees b R) (s : Bool) (i : Fin 12) :
    linked (side R s) 0 (parent i) :=
  ⟨parent_pos i,arm i,t.up s i,t.back s i⟩

def Down (b : Bool) (R : Inc) (s : Bool) (i : Fin 12) (x : V) : Prop :=
  parent i ≠ x ∧ side R s x (leaf b i) = true

instance (b : Bool) (R : Inc) (s : Bool) (i : Fin 12) (x : V) :
    Decidable (Down b R s i x) := by unfold Down; infer_instance

theorem Down.link (t : Trees b R) (u : Down b R s i x) :
    linked (side R s) x (parent i) := ⟨u.1.symm,leaf b i,u.2,t.last s i⟩

theorem Down.excludes (h : ValidInc 35 R) (t : Trees b R) (u : Down b R s i x) :
    (0 : V) ≠ x ∧ ¬ linked (side R s) 0 x := by
  have rev (x y : V) (e : side R s x y = true) : Adj R (s,x) (!s,y) :=
    ⟨show s ≠ !s by cases s <;> decide,e⟩
  exact four_leg h (rev _ _ (t.up s i)) (adj_symm (rev _ _ (t.back s i)))
    (rev _ _ (t.last s i)) (adj_symm (rev _ _ u.2))
    (fun e => parent_pos i (congrArg Prod.snd e))
    (fun e => arm_ne b i (congrArg Prod.snd e))
    (fun e => u.1 (congrArg Prod.snd e))

theorem Down.unique (h : ValidInc 35 R) (t : Trees b R)
    (u : Down b R s i x) (v : Down b R s j x) : i = j := by
  have e := (side_valid h s).sq 0 x _ _ (u.excludes h t).1 (t.twoLink s i)
    (u.link t) (t.twoLink s j) (v.link t)
  have f := t.last s j
  rw [← e] at f
  exact leaf_inj b ((side_valid h s).pair _ _ _ _ u.1 (t.last s i) u.2 f v.2)

theorem Down.noParent (h : ValidInc 35 R) (t : Trees b R)
    (u : Down b R s i x) (j : Fin 12) : x ≠ parent j := by
  intro e
  exact (u.excludes h t).2 (e.symm ▸ t.twoLink s j)

theorem Down.noRemote (t : Trees b R) (u : Down b R s i x) :
    ¬ distant (side R s) 0 x := fun d => d.2.2 (parent i)
      ⟨t.twoLink s i,u.1,leaf b i,t.last s i,u.2⟩

theorem down_two (h : ValidInc 35 R) (t : Trees b R) (s : Bool) (i : Fin 12) :
    (univ.filter (Down b R s i)).card = 2 := by
  let S := univ.filter fun y => side R s y (leaf b i) = true
  have eq : univ.filter (Down b R s i) = S.erase (parent i) := by
    ext x
    simp only [S,Down,mem_filter,mem_univ,true_and,mem_erase]
    exact and_congr ne_comm Iff.rfl
  have mem : parent i ∈ S := mem_filter.mpr ⟨mem_univ _,t.last s i⟩
  have sz : S.card = 3 := (side_valid h s).cols (leaf b i)
  exact (congrArg Finset.card eq).trans ((card_erase_of_mem mem).trans
    (congrArg (fun n : ℕ => n-1) sz))

end Cage70.Twins

namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

def fresh (b : Bool) (x : V) : Prop := 22 ≤ x.val ∨ b = true ∧ x = 10
instance (b : Bool) (x : V) : Decidable (fresh b x) := by unfold fresh; infer_instance

def Meet (b : Bool) (R : Inc) (s : Bool) (i j : Fin 12) : Prop :=
  active b i ∧ active b j ∧ side R s (leaf b j) (leaf b i) = true
instance (b : Bool) (R : Inc) (s : Bool) (i j : Fin 12) : Decidable (Meet b R s i j) :=
  by unfold Meet; infer_instance

variable {b : Bool} {R : Inc} {s : Bool} {i j k : Fin 12} {x : V}

theorem Meet.rev (u : Meet b R s i j) : Meet b R (!s) j i := by
  refine ⟨u.2.1,u.1,?_⟩
  rw [side_flip]
  exact u.2.2

theorem Meet.down (u : Meet b R s i j) : Down b R s i (leaf b j) :=
  ⟨(active_ne b j u.2.1 i).symm,u.2.2⟩

theorem Meet.right_unique (h : ValidInc 35 R) (t : Trees b R)
    (u : Meet b R s i j) (v : Meet b R s i k) : j = k :=
  u.rev.down.unique h t v.rev.down

theorem special (t : Trees true R) (s : Bool) {x : V} (pos : x = 1 ∨ x = 11) :
    Down true R s 0 x := by
  rcases pos with rfl|rfl
  · refine ⟨by decide,?_⟩
    have p := t.two (!s) 0
    rw [Bool.not_not] at p
    exact p
  · refine ⟨by decide,?_⟩
    have p := t.three (!s) 1
    rw [side_flip] at p
    exact p

theorem Down.noncentral (h : ValidInc 35 R) (t : Trees b R)
    (u : Down b R s i x) (hi : branch b i) :
    ¬ (b = true ∧ (x = 1 ∨ x = 11)) := by
  rintro ⟨rfl,e⟩
  exact (hi.resolve_left (by decide)) (u.unique h t (special t s e))

theorem occupy (b : Bool) (x : V) :
    x = 0 ∨ (∃ i : Fin 12, x = parent i) ∨
    (∃ i : Fin 3, (b = false ∨ i ≠ 0) ∧ x = Fin.ofNat 35 (1+i.val)) ∨
    (b = true ∧ (x = 1 ∨ x = 11)) ∨ fresh b x ∨
    (∃ j : Fin 12, active b j ∧ x = leaf b j) := by
  revert b x
  decide +kernel

theorem Down.cases (h : ValidInc 35 R) (t : Trees b R) (u : Down b R s i x)
    (hi : branch b i) : fresh b x ∨ ∃ j, Meet b R s i j ∧ x = leaf b j := by
  rcases occupy b x with e | ⟨j,e⟩ | ⟨j,a,e⟩ | e | f | ⟨j,a,e⟩
  · exact ((u.excludes h t).1 e.symm).elim
  · exact (u.noParent h t j e).elim
  · exact (u.noRemote t (e.symm ▸ t.remote s j a)).elim
  · exact (u.noncentral h t hi e).elim
  · exact Or.inl f
  · subst x
    have br : branch b j := (show ∀ c k, active c k → branch c k by decide) b j a
    have ne : parent j ≠ leaf b i :=
      (show ∀ c k l, branch c k → parent l ≠ leaf c k by decide) b i j hi
    have rev : Down b R (!s) j (leaf b i) := by
      refine ⟨ne,?_⟩
      rw [side_flip]
      exact u.2
    have ac : active b i := by
      have f : ∀ c k, branch c k → ¬(c = true ∧ (leaf c k = 1 ∨ leaf c k = 11)) →
          active c k := by decide
      exact f b i hi (rev.noncentral h t br)
    exact Or.inr ⟨j,⟨ac,a,u.2⟩,rfl⟩

theorem Meet.siblings (h : ValidInc 35 R) (t : Trees b R)
    (u : Meet b R s i j) {l : Fin 12} (v : Meet b R s k l)
    (same : parent i = parent k) (common : arm j = arm l) : i = k := by
  by_contra ne
  have jl : j ≠ l := by
    intro e
    subst l
    exact ne (u.down.unique h t v.down)
  have a := u.down.link t
  have d := v.down.link t
  rw [← same] at d
  have bridge (p : Fin 12) : side R s (leaf b p) (parent p) = true := by
    have e := t.last (!s) p
    rwa [side_flip] at e
  have both (p : Fin 12) : side R s (arm p) (parent p) = true := by
    have e := t.back (!s) p
    rwa [side_flip] at e
  have link (p : Fin 12) : linked (side R s) (leaf b p) (arm p) :=
    ⟨(arm_ne b p).symm,parent p,bridge p,both p⟩
  have second := link l
  rw [← common] at second
  have clash := (side_valid h s).sq _ _ _ _ ((leaf_inj b).ne jl) a d (link j) second
  exact (show ∀ p q, parent p ≠ arm q by decide) i j clash

end Cage70.Twins

namespace Cage70.Twins

open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

variable {b : Bool} {R : Inc}

theorem attach (h : ValidInc 35 R) (t : Trees b R)
    (A : Bool → Fin 12 → Finset V)
    (sp : ∀ s i x, x ∈ A s i → fresh b x)
    (dis : ∀ s i j x, x ∈ A s i → x ∈ A s j → i = j)
    (cap : ∀ s i, (A s i).card ≤ (univ.filter fun x => Down b R s i x ∧ fresh b x).card) :
    ∃ r : Perms, (∀ s x, ¬ fresh b x → r s x = x) ∧
      ∀ s i x, x ∈ A s i → Down b R s i (r s x) := by
  classical
  let B (s : Bool) (i : Fin 12) := univ.filter fun x => Down b R s i x ∧ fresh b x
  have embed (s : Bool) (i : Fin 12) : Nonempty (↥(A s i) ↪ ↥(B s i)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_coe]
    exact cap s i
  let f (s : Bool) (i : Fin 12) := Classical.choice (embed s i)
  have props (s : Bool) (i : Fin 12) (x : ↥(A s i)) :
      Down b R s i (f s i x).val ∧ fresh b (f s i x).val :=
    (mem_filter.mp (f s i x).property).2
  have atSide (s : Bool) : ∃ p : Equiv.Perm V,
      (∀ x, ¬ fresh b x → p x = x) ∧ ∀ i x, x ∈ A s i → Down b R s i (p x) := by
    let U := {x : V // ¬ fresh b x}
    let W := Σ i, ↥(A s i)
    let src : U ⊕ W → V := Sum.elim Subtype.val (fun w => w.2.val)
    let dst : U ⊕ W → V := Sum.elim Subtype.val (fun w => (f s w.1 w.2).val)
    have first (x : U) (i : Fin 12) (y : ↥(A s i)) : x.val ≠ y.val := by
      intro eq
      exact x.property (eq.symm ▸ sp s i y.val y.property)
    have last (x : U) (i : Fin 12) (y : ↥(A s i)) : x.val ≠ (f s i y).val := by
      intro eq
      exact x.property (eq.symm ▸ (props s i y).2)
    have agreement : ∀ a c, src a = src c ↔ dst a = dst c := by
      rintro (x | ⟨i,x⟩) (y | ⟨j,y⟩)
      · exact Iff.rfl
      · exact iff_of_false (first x j y) (last x j y)
      · exact iff_of_false (first y i x).symm (last y i x).symm
      · change x.val = y.val ↔ (f s i x).val = (f s j y).val
        constructor
        · intro eq
          have ij := dis s i j _ x.property (eq.symm ▸ y.property)
          subst j
          have ex : x = y := Subtype.ext eq
          rw [ex]
        · intro eq
          have yi := (props s j y).1
          rw [← eq] at yi
          have ij := (props s i x).1.unique h t yi
          subst j
          exact congrArg Subtype.val ((f s i).injective (Subtype.ext eq))
    obtain ⟨p,hp⟩ := extend_labels src dst agreement
    refine ⟨p,fun x hx => hp (.inl ⟨x,hx⟩),?_⟩
    intro i x hx
    have eq : p x = (f s i ⟨x,hx⟩).val := hp (.inr ⟨i,⟨x,hx⟩⟩)
    rw [eq]
    exact (props s i ⟨x,hx⟩).1
  choose r fixed mapped using atSide
  exact ⟨r,fixed,mapped⟩

theorem Trees.fix (t : Trees b R) (r : Perms)
    (fix : ∀ s x, ¬ fresh b x → r s x = x) : Trees b (renamed R r) := by
  have root (s) := fix s 0 ((show ∀ c, ¬ fresh c 0 by decide) b)
  have first (s) (i : Fin 3) := fix s (Fin.ofNat 35 (1+i.val))
    ((show ∀ c, ∀ j : Fin 3, ¬ fresh c (Fin.ofNat 35 (1+j.val)) by decide) b i)
  have second (s) (j : Fin 6) := fix s (Fin.ofNat 35 (4+j.val))
    ((show ∀ c, ∀ i : Fin 6, ¬ fresh c (Fin.ofNat 35 (4+i.val)) by decide) b j)
  have last (s) (k : Fin 12) := fix s (leaf b k)
    ((show ∀ c i, ¬ fresh c (leaf c i) by decide) b k)
  constructor
  · intro s i
    rw [renamed_side]
    change side R s (r s 0) (r (!s) (Fin.ofNat 35 (1+i.val))) = true
    rw [root, first]
    exact t.one s i
  · intro s j
    rw [renamed_side, Bool.not_not]
    change side R (!s) (r (!s) (Fin.ofNat 35 (1+(Cage70.Twins.up j).val))) (r s (Fin.ofNat 35 (4+j.val))) = true
    rw [first, second]
    exact t.two s j
  · intro s i
    rw [renamed_side]
    change side R s (r s (Fin.ofNat 35 (4+(down i).val))) (r (!s) (leaf b i)) = true
    rw [second, last]
    exact t.three s i
  · intro s i hi
    rw [renamed_distant, root, first]
    exact t.remote s i hi

theorem meet_fix {s : Bool} {i j : Fin 12} (r : Perms)
    (fix : ∀ s x, ¬ fresh b x → r s x = x) :
    Meet b (renamed R r) s i j ↔ Meet b R s i j := by
  have old : ∀ c i, ¬ fresh c (leaf c i) := by decide
  unfold Meet
  rw [renamed_side]
  change (active b i ∧ active b j ∧ side R s (r s (leaf b j)) (r (!s) (leaf b i)) = true) ↔ _
  rw [fix _ _ (old b j), fix _ _ (old b i)]

theorem down_fix {s : Bool} {i : Fin 12} {x : V} (r : Perms)
    (fix : ∀ s x, ¬ fresh b x → r s x = x) :
    Down b (renamed R r) s i x ↔ Down b R s i (r s x) := by
  have first : ∀ c i, ¬ fresh c (parent i) := by decide
  have last : ∀ c i, ¬ fresh c (leaf c i) := by decide
  unfold Down
  rw [renamed_side]
  change (parent i ≠ x ∧ side R s (r s x) (r (!s) (leaf b i)) = true) ↔ _
  rw [fix _ _ (last b i)]
  have eq : parent i = r s x ↔ parent i = x := by
    calc
      _ ↔ r s (parent i) = r s x := by rw [fix _ _ (first b i)]
      _ ↔ _ := (r s).injective.eq_iff
  exact and_congr (not_congr eq.symm) Iff.rfl

end Cage70.Twins

/-! Contract the six sibling pairs on each side of the matching to form a
six-by-six Boolean matrix. Row i occupies bits 6i through 6i+5. The following
orbit calculation gives 174 representatives under the allowed relabelings
and interchange of the colors. -/
namespace Cage70.Twins

abbrev I := Fin 6
abbrev Mat := I → I → Bool

def degree (f : I → Bool) : ℕ := (Finset.univ.filter fun j => f j = true).card

def mask (v : ℕ) (i j : I) : Bool := v.testBit (6 * i.val + j.val)

def kind (k : Fin 174) : ℕ := if k.val < 9 then 12 else if k.val < 44 then 11 else 10

def Allowed (fixed : Bool) (p : Equiv.Perm I) : Prop :=
  (∀ i j, i.val / 2 = j.val / 2 → (p i).val / 2 = (p j).val / 2) ∧
  (fixed = true → p 0 = 0 ∧ p 1 = 1)

structure Laws (n : ℕ) (M : Mat) : Prop where
  kind : n = 12 ∨ n = 11 ∨ n = 10
  row : ∀ i, degree (M i) ≤ 2
  col : ∀ j, degree (fun i => M i j) ≤ 2
  rs : ∀ i j k, j ≠ k → j.val / 2 = k.val / 2 → M i j = true → M i k = false
  cs : ∀ i k j, i ≠ k → i.val / 2 = k.val / 2 → M i j = true → M k j = false
  full : n ≠ 10 → ∀ i, degree (M i) = (if n = 11 ∧ i = 0 then 1 else 2)
  deficit : n = 11 → degree (fun i => M i 0) ≤ 1
  path : n = 10 → (∀ j, M 0 j = false) ∧ (∀ i, M i 0 = false) ∧ M 1 1 = false ∧
    8 ≤ ∑ i, degree (M i)

def seed (k : Fin 174) : ℕ :=
  ((#[
    0xa14891285, 0x918891285, 0xa12911285, 0x898911285, 0x894a11285, 0xa12a05485,
    0x898a05485, 0x858a06485, 0x85890a485, 0xa14a12181, 0x918a12181, 0xa12a06501,
    0x898a06501, 0x89890a501, 0xa14a12142, 0x918a12142, 0xa12a05502, 0x898a05502,
    0x858a06502, 0xa14889502, 0x918889502, 0x898909502, 0xa14891284, 0x918891284,
    0xa12911284, 0x898911284, 0x912a11284, 0x894a11284, 0xa12a05484, 0x898a05484,
    0xa11a06484, 0x858a06484, 0xa12909484, 0x898909484, 0x85890a484, 0xa12885604,
    0x898885604, 0xa12846604, 0x898846604, 0x891a06604, 0x852a06604, 0x91284a604,
    0x89484a604, 0x85290a604, 0xa12a06500, 0x898a06500, 0x89890a500, 0xa12606100,
    0x898606100, 0xa1250a100, 0x89850a100, 0xa12912100, 0x898912100, 0xa12a12100,
    0xa14a12100, 0x898a12100, 0x918a12100, 0xa06602500, 0x90a602500, 0x606a02500,
    0xa06a02500, 0x50aa02500, 0x90aa02500, 0xa12284500, 0x898284500, 0xa12884500,
    0x898884500, 0xa12206500, 0x80a606500, 0xa12806500, 0x898806500, 0x894888500,
    0x606606000, 0xa06606000, 0x50a606000, 0x90a606000, 0x912606000, 0xa12606000,
    0xa14606000, 0x898606000, 0x918606000, 0xa14a14000, 0x918a14000, 0xa12502100,
    0x898502100, 0x606602100, 0xa06602100, 0x50a602100, 0x90a602100, 0x912602100,
    0xa12602100, 0x894602100, 0xa14602100, 0x898602100, 0x918602100, 0xa12284100,
    0xa12484100, 0x898484100, 0xa12604100, 0x898604100, 0xa12206100, 0xa12406100,
    0x898406100, 0x488606100, 0x888606100, 0x40a606100, 0x80a606100, 0x890606100,
    0xa10606100, 0x812606100, 0x818606100, 0x50a488100, 0x90a488100, 0x912488100,
    0xa12488100, 0x894488100, 0xa14488100, 0x898488100, 0x918488100, 0xa12508100,
    0x50a40a100, 0x90a40a100, 0x91240a100, 0xa1240a100, 0x89440a100, 0xa1440a100,
    0x89840a100, 0x91840a100, 0x89050a100, 0xa1050a100, 0x81250a100, 0x81850a100,
    0x912890100, 0xa12890100, 0x894890100, 0xa14890100, 0x898890100, 0x918890100,
    0xa12180500, 0x898180500, 0x606280500, 0xa06280500, 0x50a280500, 0x90a280500,
    0x912280500, 0xa12280500, 0x894280500, 0x898280500, 0xa12102500, 0x898102500,
    0xa06202500, 0x90a202500, 0x912202500, 0xa12202500, 0x894202500, 0x898202500,
    0xa02502500, 0x888502500, 0x902602500, 0xa02602500, 0x884602500, 0x806602500,
    0x888602500, 0x80a602500, 0xa02a02500, 0x484a02500, 0x806a02500, 0x890284500,
    0x812284500, 0x888484500, 0x80a484500, 0x40a884500, 0x812206500, 0x488806500 ] : Array ℕ)[k.val]!)

end Cage70.Twins

namespace Cage70.Twins

theorem degree_sum (f : I → Bool) :
    degree f = ∑ i, if f i = true then (1 : ℕ) else 0 := by
  simp [degree]

theorem degree_perm (f : I → Bool) (p : Equiv.Perm I) :
    degree (fun i => f (p i)) = degree f := by
  rw [degree_sum, degree_sum]
  exact Equiv.sum_comp p (fun i => if f i = true then (1 : ℕ) else 0)

theorem Allowed.trans {b : Bool} {p q : Equiv.Perm I}
    (hp : Allowed b p) (hq : Allowed b q) : Allowed b (p.trans q) := by
  refine ⟨fun i j h => hq.1 _ _ (hp.1 i j h), fun e => ?_⟩
  simp only [Equiv.trans_apply, (hp.2 e).1, (hp.2 e).2, (hq.2 e).1, (hq.2 e).2,
    and_self]

theorem Allowed.weaken {b b' : Bool} {p : Equiv.Perm I}
    (hp : Allowed b p) (h : b' = true → b = true) : Allowed b' p :=
  ⟨hp.1, hp.2 ∘ h⟩

def changeLabels (M : Mat) (p q : Equiv.Perm I) : Mat := fun i j => M (p i) (q j)

theorem Laws.relabel {n : ℕ} {M : Mat} (h : Laws n M) {p q : Equiv.Perm I}
    (hp : Allowed (n != 12) p) (hq : Allowed (n != 12) q) :
    Laws n (changeLabels M p q) := by
  unfold changeLabels
  refine ⟨h.kind, fun i => ?_, fun j => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [degree_perm]
    exact h.row _
  · rw [degree_perm (fun k => M k (q j))]
    exact h.col _
  · exact fun i j k ne he => h.rs _ _ _ (q.injective.ne ne) (hq.1 _ _ he)
  · exact fun i k j ne he => h.cs _ _ _ (p.injective.ne ne) (hp.1 _ _ he)
  · intro ne i
    rw [degree_perm, h.full ne]
    by_cases e : n = 11
    · have hzero := (hp.2 (by simp [e])).1
      have he : p i = 0 ↔ i = 0 := by
        exact ⟨fun e' => p.injective (e'.trans hzero.symm), fun e' => by rw [e', hzero]⟩
      simp only [he]
    · simp [e]
  · intro e
    rw [(hq.2 (by simp [e])).1, degree_perm (fun k => M k 0)]
    exact h.deficit e
  · intro e
    obtain ⟨a,b,c,d⟩ := h.path e
    obtain ⟨p0,p1⟩ := hp.2 (by simp [e])
    obtain ⟨q0,q1⟩ := hq.2 (by simp [e])
    refine ⟨fun j => by rw [p0, a], fun i => by rw [q0, b], by rw [p1,q1,c], ?_⟩
    simp only [degree_perm]
    rw [Equiv.sum_comp p (fun i => degree (M i))]
    exact d

namespace Orbit

def permAt (v : ℕ) (k : Fin 48) (i : I) : I :=
  Fin.ofNat 6 ((v >>> (18 * k.val + 3 * i.val)) % 8)

def fwd : Fin 48 → I → I := permAt
  0x539484e505a9486a54c195a0654c895a225053b084ec05ab086ac4c1b1a06c4c8b1a22c0654c895306c4c8b139414ec0539484ec21306568895a06c688b1a9416ac05a9486ac21a4e505a9414ec05ab0195306c4c195a06c6814e521a9484ec21ab0895322c4c895a22c688

def rev : Fin 48 → I → I := permAt
  0x539414ec05a9416ac0654c1b13065681b1a2139484ec21a9486ac2254c8b13225688b1a4c195306c68195a06c9414ec0539416ac05a4c895322c68895a22c9484ec2139486ac21a4e5053b016a505ab0195306c4c195a06c6814e5213b086a521ab0895322c4c895a22c688

set_option maxHeartbeats 0 in
theorem inverses : ∀ k : Fin 48, ∀ i : I, rev k (fwd k i) = i ∧ fwd k (rev k i) = i := by
  decide +kernel

def perm (k : Fin 48) : Equiv.Perm I where
  toFun := fwd k
  invFun := rev k
  left_inv i := (inverses k i).1
  right_inv i := (inverses k i).2

set_option maxHeartbeats 0 in
private theorem patterns : ∀ k : Fin 48,
    (∀ i j : I, i.val / 2 = j.val / 2 → (fwd k i).val / 2 = (fwd k j).val / 2) ∧
    (k.val < 8 → fwd k 0 = 0 ∧ fwd k 1 = 1) := by
  decide +kernel

theorem permitted {k : Fin 48} {b : Bool} (hk : b = true → k.val < 8) :
    Allowed b (perm k) := ⟨(patterns k).1, (patterns k).2 ∘ hk⟩

def enc (f : I → Bool) : ℕ :=
  (f 0).toNat + 2 * (f 1).toNat + 4 * (f 2).toNat +
    8 * (f 3).toNat + 16 * (f 4).toNat + 32 * (f 5).toNat

def weight (w : ℕ) : ℕ :=
  if w = 0 then 0 else if w &&& (w - 1) = 0 then 1 else 2

def singles : List ℕ := [1,2,4,8,16,32]
def doubles : List ℕ := [5,6,9,10,17,18,20,24,33,34,36,40]
def lower : List ℕ := [0,2,4,6,8,10,16,18,20,24,32,34,36,40]
def nextRow : List ℕ := [0,4,8,16,20,24,32,36,40]

set_option maxHeartbeats 0 in
private theorem valid_rows : ∀ a b c d e f : Bool,
    let r : I → Bool := ![a,b,c,d,e,f]
    (∀ j : I, (enc r).testBit j.val = r j) ∧
    (degree r ≤ 2 →
     (∀ j k : I, j ≠ k → j.val / 2 = k.val / 2 → r j = true → r k = false) →
     weight (enc r) = degree r ∧
     (degree r = 1 → enc r ∈ singles) ∧
     (degree r = 2 → enc r ∈ doubles) ∧
     (r 0 = false → enc r ∈ lower) ∧
     (r 0 = false → r 1 = false → enc r ∈ nextRow)) := by
  decide +kernel

private theorem vec (f : I → Bool) :
    (![f 0, f 1, f 2, f 3, f 4, f 5] : I → Bool) = f := by
  funext i
  fin_cases i <;> rfl

theorem decode (f : I → Bool) (j : I) : (enc f).testBit j.val = f j := by
  have h := (valid_rows (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)).1
  rw [vec] at h
  exact h j

theorem weights {M : Mat} {n : ℕ} (h : Laws n M) (i : I) :
    weight (enc (M i)) = degree (M i) ∧
    (degree (M i) = 1 → enc (M i) ∈ singles) ∧
    (degree (M i) = 2 → enc (M i) ∈ doubles) ∧
    (M i 0 = false → enc (M i) ∈ lower) ∧
    (M i 0 = false → M i 1 = false → enc (M i) ∈ nextRow) := by
  have a := (valid_rows (M i 0) (M i 1) (M i 2) (M i 3) (M i 4) (M i 5)).2
  rw [vec] at a
  exact a (h.row i) (h.rs i)

def rank (x y : ℕ) := 64 * x + y

def Ordered (M : Mat) : Prop :=
  enc (M 2) ≤ enc (M 3) ∧ enc (M 4) ≤ enc (M 5) ∧
    rank (enc (M 2)) (enc (M 3)) ≤ rank (enc (M 4)) (enc (M 5))

theorem orderRows (M : Mat) :
    ∃ p : Equiv.Perm I, Allowed true p ∧ Ordered (fun i => M (p i)) := by
  classical
  let S := Finset.univ.filter (Allowed true)
  let key (p : Equiv.Perm I) :=
    4096 * rank (enc (M (p 2))) (enc (M (p 3))) + rank (enc (M (p 4))) (enc (M (p 5)))
  have mem : ∀ p, Allowed true p → p ∈ S :=
    fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  have ne : S.Nonempty := ⟨Equiv.refl I, mem _ ⟨fun _ _ h => h, fun _ => ⟨rfl,rfl⟩⟩⟩
  obtain ⟨p,hp,hm⟩ := Finset.exists_min_image S key ne
  have ha := (Finset.mem_filter.mp hp).2
  have h₁ := hm _ (mem _ ((permitted (k := 2) (fun _ => by decide)).trans ha))
  have h₂ := hm _ (mem _ ((permitted (k := 1) (fun _ => by decide)).trans ha))
  have h₃ := hm _ (mem _ ((permitted (k := 4) (fun _ => by decide)).trans ha))
  let a := enc (M (p 2))
  let b := enc (M (p 3))
  let c := enc (M (p 4))
  let d := enc (M (p 5))
  change 4096 * rank a b + rank c d ≤ 4096 * rank b a + rank c d at h₁
  change 4096 * rank a b + rank c d ≤ 4096 * rank a b + rank d c at h₂
  change 4096 * rank a b + rank c d ≤ 4096 * rank c d + rank a b at h₃
  refine ⟨p,ha,?_⟩
  change a ≤ b ∧ c ≤ d ∧ rank a b ≤ rank c d
  unfold rank at *
  omega

end Orbit
end Cage70.Twins

namespace Cage70.Twins.Orbit

abbrev Tile := ℕ × ℕ

def firstList (n : ℕ) : List ℕ :=
  if n = 10 then [0] else if n = 11 then singles else doubles
def secondList (n : ℕ) : List ℕ := if n = 10 then nextRow else doubles
def restList (n : ℕ) : List ℕ := if n = 10 then lower else doubles

def clear (v : ℕ) : Bool :=
  !(v.testBit 0 || v.testBit 1 || v.testBit 2 || v.testBit 3 || v.testBit 4 || v.testBit 5)

def pairs (xs ys : List ℕ) (sorted : Bool) : List Tile :=
  xs.flatMap fun a =>
    (ys.filter fun b => (!sorted || decide (a ≤ b)) && clear (a &&& b)).map (a, ·)

def first (n : ℕ) : List Tile := pairs (firstList n) (secondList n) false
def rest (n : ℕ) : List Tile := pairs (restList n) (restList n) true

def used (a : Tile) : ℕ := a.1 ||| a.2
def val (a : Tile) : ℕ := weight a.1 + weight a.2

def allowedTriple (n : ℕ) (a b c : Tile) : Bool :=
  decide (rank b.1 b.2 ≤ rank c.1 c.2) &&
  clear (used a &&& used b &&& used c) &&
  (n != 11 || !(((used a &&& used b) ||| (used a &&& used c) ||| (used b &&& used c)).testBit 0)) &&
  (n != 10 || decide (8 ≤ val a + val b + val c))

def candidates (n : ℕ) (a : Tile) : List (Tile × Tile) :=
  let r := rest n
  r.flatMap fun b => (r.filter (allowedTriple n a b)).map (b, ·)

def mat (a b c : Tile) (i j : I) : Bool :=
  (![a.1,a.2,b.1,b.2,c.1,c.2] i).testBit j.val

def rotate (x : ℕ) (q : Fin 48) : ℕ := enc (fun j => x.testBit (fwd q j).val)
def move (a : Tile) (q : Fin 48) : Tile := (rotate a.1 q, rotate a.2 q)

def pages (n : ℕ) : List (Tile × ℕ) :=
  if n = 12 then [
    ((5, 10), 0xc8a01810c0808e060470402180010c040000981403000018000080000200000),
    ((5, 18), 0x40c341cb520852103328838c341a0820652002000039f7c180000c00005) ]
  else if n = 11 then [
    ((1, 6), 0x2184811c280001400009),
    ((1, 20), 0x6841430000180000b),
    ((2, 5), 0x2187011c3c0001e0000e),
    ((2, 20), 0x838a84144420628102130000a8414480002800013000090410400002200010),
    ((4, 9), 0x82189c018520822900013),
    ((4, 10), 0x238d010c6008e320471b0218b010c5c000360001a0000c8000600002e00016),
    ((4, 17), 0x8208ac5104a0822300010),
    ((4, 18), 0x1145107e086370021a0001080008208233000180000f8000780003a0001c),
    ((4, 24), 0x15c510a00005400029860934200940005000027000130000940004800023) ]
  else [
    ((0, 0), 0x10d44384a01c34800029071d38000a21834e0c1a4860940306901404e0a0a50505402829614048080a804052c2009c1014a08024840120182a00c14c060a70305342889a0c14f0602402013838c9a08050040278201301009a08049040240105380829a04150020a601053c2089a0404a02025810120000a00004f000270619340009a0004c000258001280009200048),
    ((0, 4), 0x10cd80866b006508032f011ce20009c043338013fc219d800070000378002e0000d808e69080740001a8000d2000fa00033021c3810e140871204384021c4010e1a08e9d0475c822a8411df608abd0457f863ba4315d80011200088000438002180010a00084020988106040826404180020c1810608082fa0417b020bf8105e8082fc0417c0203c0000c800106000310004100020400100044790003f8001f8000fa0007c0003d8001e8000f200078020bbc41588082e804172020bb0105c4082ea04173020378101c230ec4000770003b0001d4000e800073000390001c4000e00006f020978105b0082600416b020b70105b4080d20406a020338101a0082ca04166000180001b80005e0006d000360001ac000d4000690003400019c000cc00065020b2000190082c404163020b0010584000c60006200030800180082be0005f020ae010568082bc04159020ae81056c080ae040580202a810158082a6041540002f000174000b80005b0002d000164000b0000570002b000154000a800053),
    ((0, 20), 0x174000c420a5b0803f82099041502100bf041348031d40014e000670c142840304010e61008300094820aa4305860832b1043d8004e041d1c206850449d88398c0093220a5f1056d882a6c41e0a20ab31057a8a11a401cf6004b31023300023c209c600a76105448014c410d6e186e70439a8829d400a7a38485042a0881a9c40e7200c970065880224c019e6008ad1056a882ac4415e630ae318760081a3400a86206cb047a58c2b80000b60005e0002c08221c104c02087f000648801d841906202731015608322c101a00008d0006500022c2022a082cd0c18b8a252c212aa20342000ad00022461906000d4103a9081d54618fe000da00043000564105ac20951104988c248441a5230d151473280026c514c228ad70414f8a3c045156e28af9147548a3b300010a004f40004184148410df218725145a000055c51e7630755086708a2b44715ce38ec2000aa00054800102005040003f00054410e000014f1459a8e2c9451e5638f171865f882324104dc2027d0005a8001a8404f6100e41003c0801dc00266082bb0c175820cd8000fa0013e0003d8205144056a2033f18172080d30000f00014c0003b080d2c40266282bb141a28e0ba80029628336000a40809d4001ec2007308091820bf43064c20344101a0080d18406842013f08085080cbc3062210d1e100968424684066c20334100990804c0000e8001471017b000510000e400143180918a0bf000282383260009f0004f0406740013a0009c080ca8402523030a0009b8e0c400026800132000980004bc6123c0012d1848d0004a80025200e9500757802a4401de200aab10569882abc415e220aab00569843b7c5159e105081018f861c30406382011a1008c080c984064820122100908c2b7c1159c203161008a8c1c200024e3870c00092000488002400011e0008e00046800230001160008a) ]

def hit (n : ℕ) (a : Tile) (q : Fin 48) : Bool :=
  decide ((n ≠ 12 → q.val < 8) ∧ move a q ∈ (pages n).map Prod.fst)

def firstOK (n : ℕ) : Bool :=
  (first n).all fun a => (List.finRange 48).any (hit n a)

def rep (w : ℕ) : Fin 174 := Fin.ofNat 174 (w % 256)
def px (w : ℕ) : Fin 48 := Fin.ofNat 48 ((w >>> 8) % 64)
def py (w : ℕ) : Fin 48 := Fin.ofNat 48 ((w >>> 14) % 64)

def inspect (n : ℕ) (M : Mat) (w : ℕ) : Bool :=
  decide (kind (rep w) = n ∧ (n ≠ 12 → (px w).val < 8 ∧ (py w).val < 8) ∧
    ∀ i j, (if w.testBit 20 then M (fwd (px w) j) (fwd (py w) i)
      else M (fwd (px w) i) (fwd (py w) j)) = mask (seed (rep w)) i j)

def check (n : ℕ) (a : Tile) : List (Tile × Tile) → ℕ → Bool
  | [], _ => true
  | (b,c) :: ts, w => inspect n (mat a b c) w && check n a ts (w >>> 21)

def pagesOK (n : ℕ) : Bool := (pages n).all fun x => check n x.1 (candidates n x.1) x.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem initials : firstOK 12 && firstOK 11 && firstOK 10 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all12 : pagesOK 12 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all11 : pagesOK 11 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all10 : pagesOK 10 := by decide +kernel

end Cage70.Twins.Orbit

namespace Cage70.Twins

theorem sum_six (f : I → ℕ) :
    ∑ i, f i = (f 0 + f 1) + (f 2 + f 3) + (f 4 + f 5) := by
  simp [I, Fin.sum_univ_succ, add_assoc]

namespace Orbit

def ab (M : Mat) : Tile := (enc (M 0), enc (M 1))
def cd (M : Mat) : Tile := (enc (M 2), enc (M 3))
def ef (M : Mat) : Tile := (enc (M 4), enc (M 5))

private theorem recover (M : Mat) : mat (ab M) (cd M) (ef M) = M := by
  funext i j
  fin_cases i <;> exact decode _ _

private theorem zeroClear {w : ℕ} (h : ∀ i : I, w.testBit i.val = false) : clear w = true := by
  have a : w.testBit 0 = false := h 0
  have b : w.testBit 1 = false := h 1
  have c : w.testBit 2 = false := h 2
  have d : w.testBit 3 = false := h 3
  have e : w.testBit 4 = false := h 4
  have f : w.testBit 5 = false := h 5
  simp [clear,a,b,c,d,e,f]

private theorem inPairs {M : Mat} {n : ℕ} (h : Laws n M) {i j : I}
    (ne : i ≠ j) (eq : i.val / 2 = j.val / 2)
    {xs ys : List ℕ} {s : Bool} (hi : enc (M i) ∈ xs) (hj : enc (M j) ∈ ys)
    (ord : s = true → enc (M i) ≤ enc (M j)) :
    (enc (M i), enc (M j)) ∈ pairs xs ys s := by
  apply List.mem_flatMap.mpr
  refine ⟨_,hi,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hj, ?_⟩, rfl⟩⟩
  rw [Bool.and_eq_true]
  refine ⟨?_,zeroClear ?_⟩
  · cases s with
    | false => rfl
    | true => exact decide_eq_true (ord rfl)
  · intro k
    rw [Nat.testBit_and, decode, decode]
    cases he : M i k with
    | false => rfl
    | true => rw [h.cs _ _ _ ne eq he]; rfl

private theorem firstIn {M : Mat} {n : ℕ} (h : Laws n M) : ab M ∈ first n := by
  refine inPairs h (i := 0) (j := 1) (by decide) (by decide) ?_ ?_ (by simp)
  · by_cases e : n = 10
    · have z : M 0 = fun _ => false := funext (h.path e).1
      simp [firstList, e, z, enc]
    · simp only [firstList, if_neg e]
      by_cases u : n = 11
      · rw [if_pos u]
        exact (weights h 0).2.1 (by simp [h.full e,u])
      · rw [if_neg u]
        exact (weights h 0).2.2.1 (by simp [h.full e,u])
  · by_cases e : n = 10
    · rw [secondList, if_pos e]
      exact (weights h 1).2.2.2.2 ((h.path e).2.1 1) (h.path e).2.2.1
    · rw [secondList, if_neg e]
      exact (weights h 1).2.2.1 (by simp [h.full e])

private theorem later {M : Mat} {n : ℕ} (h : Laws n M) {i : I}
    (e0 : i ≠ 0) : enc (M i) ∈ restList n := by
  by_cases e : n = 10
  · rw [restList, if_pos e]
    exact (weights h i).2.2.2.1 ((h.path e).2.1 i)
  · rw [restList, if_neg e]
    exact (weights h i).2.2.1 (by simp [h.full e,e0])

private theorem capacity : ∀ a b c d e f : Bool,
    let count := ((if a then 1 else 0) + (if b then 1 else 0)) +
      ((if c then 1 else 0) + (if d then 1 else 0)) +
      ((if e then 1 else 0) + (if f then 1 else 0))
    let x := a || b
    let y := c || d
    let z := e || f
    (count ≤ 2 → (x && y && z) = false) ∧
    (count ≤ 1 → ((x && y) || (x && z) || (y && z)) = false) := by
  decide +kernel

private theorem fits {M : Mat} {n : ℕ} (h : Laws n M) (ord : Ordered M) :
    allowedTriple n (ab M) (cd M) (ef M) = true := by
  have small (j : I) := capacity (M 0 j) (M 1 j) (M 2 j) (M 3 j) (M 4 j) (M 5 j)
  unfold allowedTriple
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨decide_eq_true ord.2.2, zeroClear ?_⟩, ?_⟩, ?_⟩
  · intro j
    simp only [used, ab, cd, ef, Nat.testBit_and, Nat.testBit_or, decode]
    apply (small j).1
    simpa only [degree_sum, sum_six] using h.col j
  · by_cases e : n = 11
    · have z : ((used (ab M) &&& used (cd M)) ||| (used (ab M) &&& used (ef M)) |||
         (used (cd M) &&& used (ef M))).testBit (0 : I).val = false := by
        simp only [used, ab, cd, ef, Nat.testBit_and, Nat.testBit_or, decode]
        apply (small 0).2
        simpa only [degree_sum, sum_six] using h.deficit e
      rw [Bool.or_eq_true]
      right
      have neg {x : Bool} (hx : x = false) : (!x) = true := by simp [hx]
      exact neg z
    · simp [e]
  · by_cases e : n = 10
    · rw [Bool.or_eq_true]
      right
      apply decide_eq_true
      have wt (i : I) := (weights h i).1
      simp only [val, ab, cd, ef, wt]
      simpa only [sum_six] using (h.path e).2.2.2
    · simp [e]

theorem candidate {M : Mat} {n : ℕ} (h : Laws n M) (ord : Ordered M) :
    (cd M, ef M) ∈ candidates n (ab M) := by
  have b : cd M ∈ rest n :=
    inPairs h (i := 2) (j := 3) (by decide) (by decide)
      (later h (by decide)) (later h (by decide)) (fun _ => ord.1)
  have c : ef M ∈ rest n :=
    inPairs h (i := 4) (j := 5) (by decide) (by decide)
      (later h (by decide)) (later h (by decide)) (fun _ => ord.2.1)
  exact List.mem_flatMap.mpr ⟨_,b,List.mem_map.mpr
    ⟨_, List.mem_filter.mpr ⟨c,fits h ord⟩,rfl⟩⟩

theorem initial {M : Mat} {n : ℕ} (h : Laws n M) :
    ∃ q : Equiv.Perm I, Allowed (n != 12) q ∧
      ab (fun i j => M i (q j)) ∈ (pages n).map Prod.fst := by
  have ok : firstOK n = true := by
    have c := initials
    simp only [Bool.and_eq_true] at c
    rcases h.kind with e | e | e
    · rw [e]; exact c.1.1
    · rw [e]; exact c.1.2
    · rw [e]; exact c.2
  obtain ⟨q,_,hq⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok _ (firstIn h))
  unfold hit at hq
  have hh := of_decide_eq_true hq
  have w : n ≠ 12 → q.val < 8 := hh.1
  refine ⟨perm q, permitted (fun e => w (by simpa using e)), ?_⟩
  have m : move (ab M) q ∈ (pages n).map Prod.fst := hh.2
  simp only [move, ab, rotate, decode] at m
  exact m

private theorem witness {n : ℕ} {a b c : Tile} {ts : List (Tile × Tile)}
    (mem : (b,c) ∈ ts) {w : ℕ} (ok : check n a ts w = true) :
    ∃ v, inspect n (mat a b c) v = true := by
  induction ts generalizing w with
  | nil => simp at mem
  | cons t ts ih =>
    obtain ⟨d,e⟩ := t
    simp only [check, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
      exact ⟨_,ok.1⟩
    · exact ih mem ok.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem packed {M : Mat} {n : ℕ} (h : Laws n M) (ord : Ordered M)
    (m : ab M ∈ (pages n).map Prod.fst) : ∃ w, inspect n M w = true := by
  have ok : pagesOK n = true := by
    rcases h.kind with e | e | e
    · rw [e]; exact all12
    · rw [e]; exact all11
    · rw [e]; exact all10
  obtain ⟨⟨a,w⟩,ha,he⟩ := List.mem_map.mp m
  change a = ab M at he
  subst a
  have checked : check n (ab M) (candidates n (ab M)) w = true :=
    List.all_eq_true.mp ok (ab M,w) ha
  obtain ⟨v,hv⟩ := witness (a := ab M) (w := w) (candidate h ord) checked
  rw [recover] at hv
  exact ⟨v,hv⟩

end Orbit

open Orbit

set_option maxHeartbeats 0 in
theorem classify {n : ℕ} {M : Mat} (h : Laws n M) :
    ∃ (k : Fin 174) (p q : Equiv.Perm I) (t : Bool),
    kind k = n ∧ Allowed (n != 12) p ∧ Allowed (n != 12) q ∧
      ∀ i j, (if t then M (p j) (q i) else M (p i) (q j)) = mask (seed k) i j := by
  obtain ⟨v,hv,ha⟩ := initial h
  obtain ⟨u,hu,ord⟩ := orderRows (fun i j => M i (v j))
  have hu' : Allowed (n != 12) u := hu.weaken (fun _ => rfl)
  have hb : ab (changeLabels M u v) ∈ (pages n).map Prod.fst := by
    unfold ab changeLabels
    rw [(hu.2 rfl).1, (hu.2 rfl).2]
    exact ha
  obtain ⟨w,hw⟩ := packed (h.relabel hu' hv) ord hb
  unfold inspect at hw
  obtain ⟨hk, hpq, eq⟩ := of_decide_eq_true hw
  have hp : Allowed (n != 12) (perm (px w)) :=
    permitted (fun e => (hpq (by simpa using e)).1)
  have hq : Allowed (n != 12) (perm (py w)) :=
    permitted (fun e => (hpq (by simpa using e)).2)
  exact ⟨rep w, (perm (px w)).trans u, (perm (py w)).trans v,
    w.testBit 20, hk, hp.trans hu', hq.trans hv, eq⟩

end Cage70.Twins

namespace Cage70.Twins

open Orbit

private theorem count_transpose (M : Mat) :
    (∑ j, degree (fun i => M i j)) = ∑ i, degree (M i) := by
  simp only [degree_sum]
  exact Finset.sum_comm

set_option maxHeartbeats 0 in
private theorem toOrigin : ∀ i : I, fwd (Fin.ofNat 48 (8 * i.val)) 0 = i := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem baseAtZero (d : I → ℕ) (small : ∀ i, d i ≤ 2) (bound : 11 ≤ ∑ i, d i) :
    ((∑ i, d i) = 12 ∨ (∑ i, d i) = 11) ∧
    ∃ p : Equiv.Perm I, Allowed false p ∧
      ∀ i, d (p i) = (if (∑ j, d j) = 11 ∧ i = 0 then 1 else 2) := by
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  let p := perm (Fin.ofNat 48 (8 * x.val))
  have hp : Allowed false p := permitted (by simp)
  let a : I → ℕ := fun i => d (p i)
  have least (i : I) : a 0 ≤ a i := by
    have e : p 0 = x := toOrigin x
    change d (p 0) ≤ d (p i)
    rw [e]
    exact hx _ (Finset.mem_univ _)
  have top (i : I) : a i ≤ 2 := small _
  have eq : ∑ i, d i = (a 0 + a 1) + (a 2 + a 3) + (a 4 + a 5) :=
    (Equiv.sum_comp p d).symm.trans (sum_six a)
  have h0 := top 0
  have h1 := top 1
  have h2 := top 2
  have h3 := top 3
  have h4 := top 4
  have h5 := top 5
  have l1 := least 1
  have l2 := least 2
  have l3 := least 3
  have l4 := least 4
  have l5 := least 5
  refine ⟨by omega,p,hp,?_⟩
  intro i
  change a i = _
  by_cases e : i = 0
  · by_cases eleven : (∑ j, d j) = 11
    · rw [if_pos (And.intro eleven e), e]
      omega
    · rw [if_neg (fun h => eleven h.1), e]
      omega
  · rw [if_neg (fun h => e h.2)]
    have rest : a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2 ∧ a 5 = 2 := by omega
    fin_cases i
    · exact (e rfl).elim
    · exact rest.1
    · exact rest.2.1
    · exact rest.2.2.1
    · exact rest.2.2.2.1
    · exact rest.2.2.2.2

set_option maxHeartbeats 0 in
theorem classify_unbased (b : Bool) {M : Mat}
    (row : ∀ i, degree (M i) ≤ 2)
    (col : ∀ j, degree (fun i => M i j) ≤ 2)
    (rs : ∀ i j k, j ≠ k → j.val / 2 = k.val / 2 → M i j = true → M i k = false)
    (cs : ∀ i k j, i ≠ k → i.val / 2 = k.val / 2 → M i j = true → M k j = false)
    (path : b = true → (∀ j, M 0 j = false) ∧ (∀ i, M i 0 = false) ∧ M 1 1 = false)
    (total : (if b then 8 else 11) ≤ ∑ i, degree (M i)) :
    ∃ (k : Fin 174) (p q : Equiv.Perm I) (t : Bool),
    b = decide (kind k = 10) ∧ Allowed b p ∧ Allowed b q ∧
      ∀ i j, (if t then M (p j) (q i) else M (p i) (q j)) = mask (seed k) i j := by
  cases b with
  | true =>
    obtain ⟨z₁,z₂,z₃⟩ := path rfl
    have h : Laws 10 M :=
      ⟨by decide,row,col,rs,cs,by simp,by simp,fun _ => ⟨z₁,z₂,z₃,total⟩⟩
    obtain ⟨k,p,q,t,hk,hp,hq,eq⟩ := classify h
    exact ⟨k,p,q,t,by simp [hk],hp,hq,eq⟩
  | false =>
    let n := ∑ i, degree (M i)
    obtain ⟨hn,u,hu,hu'⟩ := baseAtZero _ row total
    have ht : 11 ≤ ∑ j, degree (fun i => M i j) := by
      rw [count_transpose]; exact total
    obtain ⟨_,v,hv,hv'⟩ := baseAtZero (fun j => degree (fun i => M i j)) col ht
    rw [count_transpose] at hv'
    have ne : n ≠ 10 := by unfold n; omega
    have h : Laws n (changeLabels M u v) := by
      unfold changeLabels
      refine ⟨hn.imp_right .inl, fun i => ?_, fun j => ?_, ?_, ?_, ?_, ?_, fun e => (ne e).elim⟩
      · rw [degree_perm]; exact row _
      · rw [degree_perm (fun k => M k (v j))]; exact col _
      · exact fun i j k neq sib => rs _ _ _ (v.injective.ne neq) (hv.1 _ _ sib)
      · exact fun i k j neq sib => cs _ _ _ (u.injective.ne neq) (hu.1 _ _ sib)
      · intro _ i
        rw [degree_perm]
        exact hu' i
      · intro e
        rw [degree_perm (fun k => M k (v 0)), hv' 0, if_pos (show (∑ i, degree (M i)) = 11 ∧ (0 : I) = 0 from ⟨e,rfl⟩)]
    obtain ⟨k,p,q,t,hk,hp,hq,eq⟩ := classify h
    have hp' : Allowed false p := hp.weaken (by simp)
    have hq' : Allowed false q := hq.weaken (by simp)
    exact ⟨k,p.trans u,q.trans v,t,by simp [hk,ne],hp'.trans hu,hq'.trans hv,eq⟩

end Cage70.Twins

namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip
variable {b : Bool} {R : Inc} {s : Bool} {i j : Fin 12}

theorem Meet.short_edge (h : ValidInc 35 R) (t : Trees true R)
    (m : Meet true R s i j) (hi : i.val / 2 = 1) (hj : j.val / 2 = 1) : False := by
  have rev (x y : V) (e : side R s x y = true) : Adj R (s,x) (!s,y) :=
    ⟨show s ≠ !s by cases s <;> decide,e⟩
  have rev' (x y : V) (e : side R (!s) x y = true) : Adj R (!s,x) (s,y) :=
    ⟨show (!s) ≠ s by cases s <;> decide,e⟩
  have a := t.last s i
  have d := t.last (!s) j
  unfold parent at a d
  rw [hi] at a
  rw [hj] at d
  have r : side R s 1 5 = true := by
    have w := t.two (!s) 1
    rw [Bool.not_not] at w
    exact w
  have w : side R s 1 4 = true := by
    have q := t.two (!s) 0
    rw [Bool.not_not] at q
    exact q
  have ng (k : Fin 12) (e : k.val / 2 = 1) : leaf true k ≠ 5 ∧ leaf true k ≠ 1 :=
    (show ∀ u : Fin 12, u.val / 2 = 1 → leaf true u ≠ 5 ∧ leaf true u ≠ 1 by decide) k e
  apply eight_leg h (rev 5 _ a) (adj_symm (rev _ _ m.2.2)) (adj_symm (rev' 5 _ d))
    (adj_symm (rev 1 5 r)) (rev 1 4 w) (adj_symm (rev 4 4 (t.last s 0)))
    (adj_symm (rev' 1 4 (t.two s 0))) (rev' 1 5 (t.two s 1))
  · exact fun e => (ng j hj).1 (congrArg Prod.snd e).symm
  · exact fun e => (ng i hi).1 (congrArg Prod.snd e)
  · exact fun e => (ng j hj).2 (congrArg Prod.snd e)
  · exact fun e => (by decide : (5 : V) ≠ 4) (congrArg Prod.snd e)
  · exact fun e => (by decide : (1 : V) ≠ 4) (congrArg Prod.snd e)
  · exact fun e => (by decide : (4 : V) ≠ 1) (congrArg Prod.snd e)
  · exact fun e => (by decide : (4 : V) ≠ 5) (congrArg Prod.snd e)

def marked (b : Bool) (R : Inc) (s : Bool) : Finset (Fin 12) :=
  univ.filter (fun j => ∃ i, Meet b R s i j)

def fourth (b : Bool) (R : Inc) (s : Bool) : Finset V :=
  (univ.filter (branch b)).biUnion (fun i => univ.filter (Down b R s i))

lemma fourth_card (h : ValidInc 35 R) (t : Trees b R) (s : Bool) :
    (fourth b R s).card = (univ.filter (branch b)).card * 2 := by
  unfold fourth
  rw [card_biUnion]
  · simp [down_two h t]
  · intro i _ j _ ne
    exact disjoint_left.mpr fun _ a d =>
      ne ((mem_filter.mp a).2.unique h t (mem_filter.mp d).2)

lemma fourth_cover (h : ValidInc 35 R) (t : Trees b R) (s : Bool) :
    fourth b R s ⊆ (univ.filter (fresh b)) ∪ (marked b R s).image (leaf b) := by
  intro y a
  obtain ⟨i,hi,hy⟩ := mem_biUnion.mp a
  rcases (mem_filter.mp hy).2.cases h t (mem_filter.mp hi).2 with f|⟨j,e,e'⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,f⟩)
  · exact mem_union_right _ (mem_image.mpr
      ⟨j,mem_filter.mpr ⟨mem_univ _,i,e⟩,e'.symm⟩)

theorem marked_bounds (h : ValidInc 35 R) (t : Trees b R) (s : Bool) :
    (if b then 8 else 11) ≤ (marked b R s).card ∧
    (marked b R s).card ≤ (if b then 10 else 12) := by
  have lo := (card_le_card (fourth_cover h t s)).trans (card_union_le _ _)
  rw [fourth_card h t,card_image_of_injective _ (leaf_inj b)] at lo
  have sub : marked b R s ⊆ univ.filter (active b) := by
    intro j hj
    obtain ⟨i,m⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,m.2.1⟩
  have up := card_le_card sub
  have na : (univ.filter (active b)).card = if b then 10 else 12 := by cases b <;> decide
  have nb : (univ.filter (branch b)).card = if b then 11 else 12 := by cases b <;> decide
  have nf : (univ.filter (fresh b)).card = if b then 14 else 13 := by cases b <;> decide
  rw [na] at up
  rw [nb,nf] at lo
  exact ⟨by split_ifs at * <;> omega,up⟩

end Cage70.Twins

namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance

def slot (i : Fin 12) : I := ⟨i.val / 2,by omega⟩

def cross (b : Bool) (R : Inc) (s : Bool) (i j : I) : Bool :=
  decide (∃ k l, Meet b R s k l ∧ slot k = i ∧ slot l = j)

variable {b : Bool} {R : Inc} {s : Bool}

theorem cross_iff {i j : I} : cross b R s i j = true ↔
    ∃ k l, Meet b R s k l ∧ slot k = i ∧ slot l = j := decide_eq_true_iff

theorem cross_rev (b : Bool) (R : Inc) (s : Bool) (i j : I) :
    cross b R (!s) i j = cross b R s j i := by
  apply Bool.eq_iff_iff.mpr
  rw [cross_iff,cross_iff]
  constructor
  · rintro ⟨k,l,m,rfl,rfl⟩
    exact ⟨l,k,by simpa using m.rev,rfl,rfl⟩
  · rintro ⟨k,l,m,rfl,rfl⟩
    exact ⟨l,k,m.rev,rfl,rfl⟩

theorem same_slot {i j k l : Fin 12} (h : ValidInc 35 R) (t : Trees b R)
    (u : Meet b R s i j) (v : Meet b R s k l)
    (p : slot i = slot k) (q : (slot j).val / 2 = (slot l).val / 2) :
    i = k ∧ j = l := by
  have hi := u.siblings h t v
    ((show ∀ x y, slot x = slot y → parent x = parent y by decide) _ _ p)
    ((show ∀ x y, (slot x).val / 2 = (slot y).val / 2 → arm x = arm y by decide) _ _ q)
  subst k
  exact ⟨rfl,u.right_unique h t v⟩

theorem cross_siblings (h : ValidInc 35 R) (t : Trees b R) (s : Bool)
    (i j k : I) (ne : j ≠ k) (eq : j.val / 2 = k.val / 2)
    (e : cross b R s i j = true) : cross b R s i k = false := by
  by_contra! a
  obtain ⟨u,v,m,hu,hv⟩ := cross_iff.mp e
  obtain ⟨x,y,n,hx,hy⟩ := cross_iff.mp ((show ∀ z : Bool, z ≠ false → z = true by decide) _ a)
  subst j k
  exact ne (congrArg slot (same_slot h t m n (hu.trans hx.symm) eq).2)

theorem cross_degree (h : ValidInc 35 R) (t : Trees b R) (s : Bool) (i : I) :
    degree (cross b R s i) ≤ 2 := by
  let S := univ.filter fun k => slot k = i
  let T := univ.filter fun j => cross b R s i j = true
  have witnesses (j : I) (e : j ∈ T) : ∃ k ∈ S, ∃ l, Meet b R s k l ∧ slot l = j := by
    obtain ⟨k,l,m,hk,hl⟩ := cross_iff.mp (mem_filter.mp e).2
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,l,m,hl⟩
  choose! f hf hg using witnesses
  have inj : Set.InjOn f (T : Set I) := by
    intro j hj k hk eq
    obtain ⟨l,m,hl⟩ := hg j hj
    obtain ⟨v,n,hv⟩ := hg k hk
    rw [← eq] at n
    exact hl.symm.trans ((congrArg slot (m.right_unique h t n)).trans hv)
  have sub : T.image f ⊆ S := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact hf j hj
  have two : S.card = 2 :=
    (show ∀ j : I, (univ.filter fun k => slot k = j).card = 2 by decide) i
  exact (card_image_of_injOn inj).symm.le.trans ((card_le_card sub).trans two.le)

theorem cross_sum (h : ValidInc 35 R) (t : Trees b R) (s : Bool) :
    (if b then 8 else 11) ≤ ∑ i, degree (cross b R s i) := by
  let S := univ.filter fun p : Fin 12 × Fin 12 => Meet b R s p.1 p.2
  let T := univ.filter fun p : I × I => cross b R s p.1 p.2 = true
  let f := fun p : Fin 12 × Fin 12 => (slot p.1,slot p.2)
  have inj : Set.InjOn f (S : Set (Fin 12 × Fin 12)) := by
    intro a ha d hd eq
    have z := same_slot h t (mem_filter.mp ha).2 (mem_filter.mp hd).2
      (congrArg Prod.fst eq)
      (congrArg (fun p : I × I => p.2.val / 2) eq)
    exact Prod.ext z.1 z.2
  have sub : S.image f ⊆ T := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,cross_iff.mpr
      ⟨q.1,q.2,(mem_filter.mp hq).2,rfl,rfl⟩⟩
  have marks : marked b R s ⊆ S.image Prod.snd := by
    intro j hj
    obtain ⟨i,m⟩ := (mem_filter.mp hj).2
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩
  calc
    _ ≤ (marked b R s).card := (marked_bounds h t s).1
    _ ≤ S.card := (card_le_card marks).trans card_image_le
    _ = (S.image f).card := (card_image_of_injOn inj).symm
    _ ≤ T.card := card_le_card sub
    _ = _ := by simp only [T,degree,card_filter,Fintype.sum_prod_type]

theorem cross_path (h : ValidInc 35 R) (t : Trees true R) (s : Bool) :
    (∀ j, cross true R s 0 j = false) ∧ (∀ i, cross true R s i 0 = false) ∧
      cross true R s 1 1 = false := by
  have e : ∀ x, active true x → slot x ≠ 0 := by decide
  refine ⟨?_,?_,?_⟩
  · intro j
    by_contra! q
    obtain ⟨k,l,m,hk,_⟩ := cross_iff.mp ((show ∀ z : Bool, z ≠ false → z = true by decide) _ q)
    exact e _ m.1 hk
  · intro i
    by_contra! q
    obtain ⟨k,l,m,_,hl⟩ := cross_iff.mp ((show ∀ z : Bool, z ≠ false → z = true by decide) _ q)
    exact e _ m.2.1 hl
  · by_contra! q
    obtain ⟨k,l,m,hk,hl⟩ := cross_iff.mp ((show ∀ z : Bool, z ≠ false → z = true by decide) _ q)
    exact m.short_edge h t (congrArg Fin.val hk) (congrArg Fin.val hl)

end Cage70.Twins

namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance

def orient (M : Mat) (s : Bool) : Mat := if s then fun i j => M j i else M

theorem orient_flip (M : Mat) (s : Bool) (i j : I) :
    orient M (!s) i j = orient M s j i := by cases s <;> rfl

def later (f : I → Bool) (i : I) := decide (∃ j, j < i ∧ f j = true)
def child (i : I) (v : Bool) : Fin 12 :=
  ⟨2*i.val + if v then 1 else 0,by split <;> omega⟩
def upper (u : Fin 12) : Bool := decide (u.val % 2 = 1)
def wing (M : Mat) (s : Bool) (i j : I) : Fin 12 := child i (later (orient M s i) j)

theorem slot_child (i : I) (v : Bool) : slot (child i v) = i := by revert i v; decide
theorem upper_child (i : I) (v : Bool) : upper (child i v) = v := by revert i v; decide
theorem child_slot (u : Fin 12) : child (slot u) (upper u) = u := by revert u; decide

lemma later_lt {f : I → Bool} (d : degree f ≤ 2) {i j : I} (a : f i = true)
    (b : f j = true) (lt : i < j) : later f i ≠ later f j := by
  have late : later f j = true := decide_eq_true ⟨i,lt,a⟩
  intro eq
  obtain ⟨k,ki,c⟩ := of_decide_eq_true (eq.trans late)
  have sub : ({k,i,j} : Finset I) ⊆ univ.filter (fun t => f t = true) := by
    intro t ht
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> assumption
  have sz : ({k,i,j} : Finset I).card = 3 := by
    rw [card_insert_of_notMem (by simp [ki.ne,(ki.trans lt).ne]),
        card_insert_of_notMem (by simp [lt.ne]),card_singleton]
  have bad := (card_le_card sub).trans d
  omega

theorem later_eq {f : I → Bool} (d : degree f ≤ 2) {i j : I}
    (a : f i = true) (b : f j = true) : later f i = later f j ↔ i = j := by
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact iff_of_false (later_lt d a b lt) lt.ne
  · simp
  · exact iff_of_false (later_lt d b a lt).symm lt.ne.symm

def liftKids (p : Equiv.Perm I) (r : I → Equiv.Perm Bool) : Equiv.Perm (Fin 12) where
  toFun u := child (p (slot u)) (r (slot u) (upper u))
  invFun v := child (p.symm (slot v)) ((r (p.symm (slot v))).symm (upper v))
  left_inv u := by simp only [slot_child,upper_child,Equiv.symm_apply_apply,child_slot]
  right_inv v := by simp only [slot_child,upper_child,Equiv.apply_symm_apply,child_slot]

variable {b : Bool} {R : Inc} {M : Mat}
abbrev Orders := Bool → Equiv.Perm I

def Ranked (b : Bool) (R : Inc) (M : Mat) (p : Orders) :=
  ∀ s i j, orient M s i j = cross b R s (p s i) (p (!s) j)

theorem Ranked.bound {p : Orders} (rank : Ranked b R M p)
    (h : ValidInc 35 R) (t : Trees b R) (s : Bool) (i : I) :
    degree (orient M s i) ≤ 2 := by
  let S := univ.filter (fun j => orient M s i j = true)
  have sub : S.map (p (!s)).toEmbedding ⊆
      univ.filter (fun j => cross b R s (p s i) j = true) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(rank s i j).symm.trans (mem_filter.mp hj).2⟩
  have le := (card_le_card sub).trans (cross_degree h t s (p s i))
  rw [card_map] at le
  exact le

theorem Ranked.order {p : Orders} (rank : Ranked b R M p)
    (h : ValidInc 35 R) (t : Trees b R) (s : Bool) (i : I) :
    ∃ r : Equiv.Perm Bool, (b = true → p s i = 0 → r false = false) ∧
    ∀ j u v, Meet b R s u v → slot u = p s i → slot v = p (!s) j →
      r (later (orient M s i) j) = upper u := by
  let S := univ.filter (fun j => orient M s i j = true)
  have real (j : I) (hj : j ∈ S) :
      ∃ u v, Meet b R s u v ∧ slot u = p s i ∧ slot v = p (!s) j :=
    cross_iff.mp ((rank s i j).symm.trans (mem_filter.mp hj).2)
  by_cases block : b = true ∧ p s i = 0
  · refine ⟨Equiv.refl _,fun _ _ => rfl,?_⟩
    intro j u v e hu _
    exact ((show ∀ c k, active c k → c = true → slot k ≠ 0 by decide) b u e.1
      block.1 (hu.trans block.2)).elim
  choose! f g fg using real
  have inj (x : I) (hx : x ∈ S) (y : I) (hy : y ∈ S) :
      upper (f x) = upper (f y) ↔ x = y := by
    constructor
    · intro eq
      obtain ⟨u,a,c⟩ := fg x hx
      obtain ⟨v,d,e⟩ := fg y hy
      have key : f x = f y := by
        rw [← child_slot (f x),← child_slot (f y),a,d,eq]
      rw [← key] at v
      exact (p (!s)).injective (c.symm.trans ((congrArg slot (u.right_unique h t v)).trans e))
    · rintro rfl
      rfl
  obtain ⟨r,spec⟩ := Strip.extend_partial (later (orient M s i)) (fun j => upper (f j)) S
    (fun x hx y hy => (later_eq (rank.bound h t s i) (mem_filter.mp hx).2
      (mem_filter.mp hy).2).trans (inj x hx y hy).symm)
  refine ⟨r,fun a d => (block ⟨a,d⟩).elim,?_⟩
  intro j u v e hu hv
  have hj : j ∈ S := mem_filter.mpr ⟨mem_univ _,(rank s i j).trans
    (cross_iff.mpr ⟨u,v,e,hu,hv⟩)⟩
  obtain ⟨m,hf,hg⟩ := fg j hj
  have eq := same_slot h t m e (hf.trans hu.symm)
    (congrArg (fun z : I => z.val / 2) (hg.trans hv.symm))
  exact (spec j hj).trans (congrArg upper eq.1)

end Cage70.Twins

namespace Cage70.Twins
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

abbrev Kids := Bool → Equiv.Perm (Fin 12)
def SortedKids (b : Bool) (R : Inc) (M : Mat) (p : Orders) (q : Kids) : Prop :=
  ∀ s i j u v, Meet b R s u v → slot u = p s i → slot v = p (!s) j →
    q s (wing M s i j) = u

def Positioned (b : Bool) (R : Inc) (M : Mat) : Prop :=
  ∀ s u v, Meet b R s u v ↔
    orient M s (slot u) (slot v) = true ∧
    u = wing M s (slot u) (slot v) ∧ v = wing M (!s) (slot v) (slot u)

variable {b : Bool} {R : Inc} {M : Mat} {p : Orders} {q : Kids}

theorem Ranked.children (rank : Ranked b R M p) (h : ValidInc 35 R) (t : Trees b R)
    (hp0 : b = true → ∀ s, p s 0 = 0) :
    ∃ q : Kids, (∀ s i, slot (q s i) = p s (slot i)) ∧
      (b = true → ∀ s, q s 0 = 0) ∧ SortedKids b R M p q := by
  choose r fix order using rank.order h t
  refine ⟨fun s => liftKids (p s) (r s),?_,?_,?_⟩
  · intro s i
    exact slot_child _ _
  · intro hb s
    change child (p s 0) (r s 0 false) = 0
    rw [fix s 0 hb (hp0 hb s),hp0 hb s]
    rfl
  · intro s i j u v m hu hv
    change child (p s (slot (wing M s i j))) (r s (slot (wing M s i j))
      (upper (wing M s i j))) = u
    rw [wing,slot_child,upper_child,order s i j u v m hu hv,← hu,child_slot]

theorem positioned_of (rank : Ranked b R M p)
    (hp0 : b = true → ∀ s, p s 0 = 0)
    (hq : ∀ s i, slot (q s i) = p s (slot i)) (kids : SortedKids b R M p q)
    (r : Perms) (hr : ∀ s i, r (!s) (leaf b i) = leaf b (q s i)) :
    Positioned b (renamed R r) M := by
  have ac (s : Bool) (u : Fin 12) : active b u ↔ active b (q s u) := by
    have key : ∀ a k, active a k ↔ a = false ∨ slot k ≠ 0 := by decide
    rw [key,key,hq]
    cases e : b
    · simp
    · have f : p s (slot u) ≠ 0 ↔ slot u ≠ 0 := by
        have z : p s (slot u) ≠ p s 0 ↔ slot u ≠ 0 := (p s).injective.ne_iff
        rwa [hp0 e s] at z
      simp [f]
  have mv (s : Bool) (u v : Fin 12) :
      Meet b (renamed R r) s u v ↔ Meet b R s (q s u) (q (!s) v) := by
    have a := hr (!s) v
    rw [Bool.not_not] at a
    unfold Meet
    rw [ac s u,ac (!s) v,renamed_side,Cage70.MaxRoot.relabel,a,hr]
  intro s u v
  rw [mv,rank]
  constructor
  · intro m
    have l := kids s _ _ _ _ m (hq s u) (hq (!s) v)
    have c := kids (!s) (slot v) (slot u) _ _ m.rev (hq (!s) v) (by
      rw [Bool.not_not]; exact hq s u)
    exact ⟨cross_iff.mpr ⟨_,_,m,hq s u,hq (!s) v⟩,(q s).injective l.symm,
      (q (!s)).injective c.symm⟩
  · rintro ⟨edge,hu,hv⟩
    obtain ⟨a,d,m,ha,hd⟩ := cross_iff.mp edge
    have x : q s u = a := (congrArg (q s) hu).trans (kids s _ _ _ _ m ha hd)
    have y : q (!s) v = d := (congrArg (q (!s)) hv).trans
      (kids (!s) (slot v) (slot u) _ _ m.rev hd (by rw [Bool.not_not]; exact ha))
    rwa [x,y]

theorem Positioned.claim {s : Bool} {i j : I} (al : Positioned b R M)
    (e : orient M s i j = true) :
    Meet b R s (wing M s i j) (wing M (!s) j i) := by
  apply (al _ _ _).mpr
  have key (a : Bool) (x y : I) : slot (wing M a x y) = x := slot_child _ _
  rw [key,key]
  exact ⟨e,rfl,rfl⟩

end Cage70.Twins

namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance

def busy (M : Mat) (s : Bool) (i : Fin 12) : Bool :=
  decide (∃ j : I, orient M s (slot i) j = true ∧ wing M s (slot i) j = i)

def need (b : Bool) (M : Mat) (s : Bool) (i : Fin 12) : ℕ :=
  if branch b i then (if busy M s i then 1 else 2) else 0

def prefixSum (f : Fin 12 → ℕ) (i : Fin 12) : ℕ :=
  ∑ u : Fin 12, if u < i then f u else 0

def nextLabel (n : ℕ) : V := if n = 13 then 10 else Fin.ofNat 35 (22 + n)

def allot (b : Bool) (M : Mat) (s : Bool) (i : Fin 12) : Finset V :=
  (range (need b M s i)).image fun k => nextLabel (prefixSum (need b M s) i + k)

variable {b : Bool} {R : Inc} {M : Mat}

theorem amount_le (h : ValidInc 35 R) (t : Trees b R) (al : Positioned b R M)
    (s : Bool) (i : Fin 12) :
    need b M s i ≤ (univ.filter fun x => Down b R s i x ∧ fresh b x).card := by
  let D := univ.filter (Down b R s i)
  let U := univ.filter (fun x => Down b R s i x ∧ fresh b x)
  have two : D.card = 2 := down_two h t s i
  unfold need
  by_cases a : branch b i
  · rw [if_pos a]
    by_cases seen : ∃ j, Meet b R s i j
    · obtain ⟨j,m⟩ := seen
      have occ : busy M s i = true := by
        obtain ⟨e,u,_⟩ := (al _ _ _).mp m
        exact decide_eq_true ⟨slot j,e,u.symm⟩
      have sub : D ⊆ insert (leaf b j) U := by
        intro y hy
        have dy := (mem_filter.mp hy).2
        rcases Down.cases h t dy a with f|⟨k,g,rfl⟩
        · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,dy,f⟩)
        · exact mem_insert.mpr (Or.inl (congrArg (leaf b) (m.right_unique h t g).symm))
      have count := (card_le_card sub).trans (card_insert_le _ _)
      rw [if_pos occ]
      change 1 ≤ U.card
      omega
    · have sub : D ⊆ U := by
        intro x hx
        have d := (mem_filter.mp hx).2
        refine mem_filter.mpr ⟨mem_univ _,d,?_⟩
        rcases Down.cases h t d a with e|⟨j,m,_⟩
        · exact e
        · exact (seen ⟨j,m⟩).elim
      have le := card_le_card sub
      change (if busy M s i then 1 else 2) ≤ U.card
      split <;> omega
  · rw [if_neg a]
    exact Nat.zero_le _

theorem total_le (h : ValidInc 35 R) (t : Trees b R) (al : Positioned b R M) (s : Bool) :
    ∑ i, need b M s i ≤ if b then 14 else 13 := by
  let A (i : Fin 12) := univ.filter (fun x => Down b R s i x ∧ fresh b x)
  have eq : (univ.biUnion A).card = ∑ i, (A i).card := by
    apply card_biUnion
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ a d =>
      ne (Down.unique h t (mem_filter.mp a).2.1 (mem_filter.mp d).2.1)
  have sub : univ.biUnion A ⊆ univ.filter (fresh b) := by
    intro x hx
    obtain ⟨i,_,e⟩ := mem_biUnion.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2.2⟩
  calc
    _ ≤ ∑ i, (A i).card := sum_le_sum (fun i _ => amount_le h t al s i)
    _ = _ := eq.symm
    _ ≤ _ := card_le_card sub
    _ = _ := by cases b <;> decide

lemma prefix_span (f : Fin 12 → ℕ) (i : Fin 12) :
    prefixSum f i + f i = ∑ u : Fin 12, if u ≤ i then f u else 0 := by
  unfold prefixSum
  have one : f i = ∑ u : Fin 12, if u = i then f u else 0 := by simp
  conv_lhs => rhs; rw [one]
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun u _ => by split_ifs <;> omega)

lemma label_range (b : Bool) (x : ℕ) (lt : x < if b then 14 else 13) :
    fresh b (nextLabel x) := by
  cases b <;> norm_num at lt <;> interval_cases x <;> decide

lemma label_inj (x y : ℕ) (a : x < 14) (c : y < 14) (e : nextLabel x = nextLabel y) :
    x = y := by
  have h : ∀ i j : Fin 14, nextLabel i.val = nextLabel j.val → i.val = j.val := by decide
  exact h ⟨x,a⟩ ⟨y,c⟩ e

lemma field_bound (h : ValidInc 35 R) (t : Trees b R) (al : Positioned b R M) (s : Bool)
    (i : Fin 12) {n : ℕ} (hn : n < need b M s i) :
    prefixSum (need b M s) i + n < if b then 14 else 13 := by
  apply lt_of_lt_of_le (Nat.add_lt_add_left hn _)
  rw [prefix_span]
  exact (sum_le_sum (fun j _ => show (if j ≤ i then need b M s j else 0) ≤
    need b M s j by split <;> omega)).trans (total_le h t al s)

theorem allot_fresh (h : ValidInc 35 R) (t : Trees b R) (al : Positioned b R M)
    (s : Bool) (i : Fin 12) (x : V) (hx : x ∈ allot b M s i) : fresh b x := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
  exact label_range b _ (field_bound h t al s i (mem_range.mp hn))

theorem allot_disjoint (h : ValidInc 35 R) (t : Trees b R) (al : Positioned b R M)
    (s : Bool) (i j : Fin 12) (x : V) (hi : x ∈ allot b M s i) (hj : x ∈ allot b M s j) : i = j := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,ev⟩ := mem_image.mp hj
  have lu := mem_range.mp hu
  have lv := mem_range.mp hv
  have eq := label_inj _ _ ((field_bound h t al s j lv).trans_le (by split <;> decide))
    ((field_bound h t al s i lu).trans_le (by split <;> decide)) ev
  have mono (a d : Fin 12) (lt : a < d) :
      prefixSum (need b M s) a + need b M s a ≤ prefixSum (need b M s) d := by
    rw [prefix_span,prefixSum]
    apply sum_le_sum
    intro z _
    split_ifs <;> omega
  rcases lt_trichotomy i j with l|e|g
  · have := mono _ _ l
    omega
  · exact e
  · have := mono _ _ g
    omega

end Cage70.Twins

/-! The fourth-level labels, the chosen matching and the edges of both
trees determine a pair of tables. The construction only records edges
whose existence follows from the incidence geometry. -/
namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip
open Cage70.Strip.Search

abbrev Arc := Bool × V × V

def arcOk (R : Inc) (a : Arc) := side R a.1 a.2.1 a.2.2 = true

def coreArcs (b : Bool) (s : Bool) : List Arc :=
  ((List.finRange 3).map fun i => (s,0,Fin.ofNat 35 (1+i.val))) ++
  ((List.finRange 6).map fun i => (!s,Fin.ofNat 35 (1+i.val/2),Fin.ofNat 35 (4+i.val))) ++
  ((List.finRange 12).map fun i => (s,parent i,leaf b i))

def matchArcs (b : Bool) (M : Mat) : List Arc :=
  (List.finRange 6).flatMap fun i =>
    ((List.finRange 6).filter (M i)).map fun j =>
      (false,leaf b (wing M true j i),leaf b (wing M false i j))

def restArcs (b : Bool) (M : Mat) (s : Bool) : List Arc :=
  (List.finRange 12).flatMap fun i =>
    (List.range (need b M s i)).map fun k =>
      (s,nextLabel (prefixSum (need b M s) i + k),leaf b i)

def layout (b : Bool) (M : Mat) : List Arc :=
  coreArcs b false ++ coreArcs b true ++ matchArcs b M ++
    restArcs b M false ++ restArcs b M true

def addArc (g : Table) (a : Arc) := g.addI a.1 a.2.1 a.2.2

def build (b : Bool) (M : Mat) : Table := (layout b M).foldl addArc {}

variable {b : Bool} {M : Mat} {R : Inc}

theorem layout_ok (t : Trees b R) (al : Positioned b R M)
    (extra : ∀ s i x, x ∈ allot b M s i → Down b R s i x) :
    ∀ a ∈ layout b M, arcOk R a := by
  have base (s : Bool) : ∀ a ∈ coreArcs b s, arcOk R a := by
    intro a ha
    simp only [coreArcs,List.mem_append,List.mem_map] at ha
    rcases ha with (⟨i,_,rfl⟩|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
    · exact t.one s i
    · exact t.two s i
    · exact t.last s i
  have pairs : ∀ a ∈ matchArcs b M, arcOk R a := by
    intro a ha
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact (al.claim (s := false) (i := i) (j := j) (List.mem_filter.mp hj).2).2.2
  have extras (s : Bool) : ∀ a ∈ restArcs b M s, arcOk R a := by
    intro a ha
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
    exact (extra s i _ (mem_image.mpr ⟨k,mem_range.mpr (List.mem_range.mp hk),rfl⟩)).2
  intro a ha
  simp only [layout,List.mem_append] at ha
  rcases ha with (((u|u)|u)|u)|u
  · exact base false a u
  · exact base true a u
  · exact pairs a u
  · exact extras false a u
  · exact extras true a u

def Fits (R : Inc) (g : Table) :=
  SymmI g ∧ Admissible g (fun s x y => side R s x y = true)

theorem pack_arcs (L : List Arc) (ok : ∀ a ∈ L, arcOk R a)
    (g : Table) (hg : Fits R g) : Fits R (L.foldl addArc g) := by
  induction L generalizing g with
  | nil => exact hg
  | cons a L ih =>
    apply ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    have e : side R a.1 a.2.1 a.2.2 = true := ok a (by simp)
    have rev : side R (!a.1) a.2.2 a.2.1 = true := by rw [side_flip]; exact e
    exact ⟨hg.1.add _ _ _,(hg.2.put e).put rev⟩

theorem fits_build (t : Trees b R) (al : Positioned b R M)
    (extra : ∀ s i x, x ∈ allot b M s i → Down b R s i x) :
    Fits R (build b M) := by
  apply pack_arcs _ (layout_ok t al extra)
  refine ⟨?_,empty_ok _⟩
  intro s x y
  simp [empty_row]

def packedSeed (k : Fin 174) : ℕ × ℕ :=
  let g := build (decide (kind k = 10)) (Cage70.Twins.mask (Cage70.Twins.seed k))
  (g.pt,g.ln)

end Cage70.Twins

/-! ## Completion certificates
A state keeps required and forbidden edges. Prove that the test for each
leaf excludes a valid completion, and that every internal node covers all
remaining possibilities. This proves soundness before any traces are read. -/
namespace Cage70.TwinSearch
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip
open Cage70.Strip.Search Finset

def Avoid (R : Inc) := ∀ s, ¬ ∃ S : Finset V, S.card = 5 ∧
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → distant (side R s) i j

structure Fits (R : Inc) (q : Data) : Prop where
  valid : ValidInc 35 R
  avoid : Avoid R
  edges : Admissible q.g (fun s x y => side R s x y = true)
  symm : SymmI q.g
  banned : Admissible q.ban (fun s x y => side R s x y ≠ true)

variable {R : Inc} {q : Data} {s : Bool} {x y z : V}

def init (g : Table) : Data := {g := g}

theorem Fits.reset (h : Fits R q) : Fits R (init q.g) :=
  ⟨h.valid,h.avoid,h.edges,h.symm,empty_ok _⟩

theorem Fits.addI (h : Fits R q) (e : side R s x y = true) :
    Fits R {q with g := q.g.addI s x y} := by
  have rev : side R (!s) y x = true := by rw [side_flip]; exact e
  exact {h with edges := (h.edges.put e).put rev, symm := h.symm.add s x y}

theorem Fits.addBan (h : Fits R q) (e : side R s x y ≠ true) :
    Fits R {q with ban := q.ban.addI s x y} := by
  have rev : side R (!s) y x ≠ true := by rw [side_flip]; exact e
  exact {h with banned := (h.banned.put e).put rev}

theorem Fits.neighbors_card (h : Fits R q) (s : Bool) (x : V) :
    (neighbors R s x).card = 3 := (side_valid h.valid s).rows x

theorem Fits.subG (h : Fits R q) (s : Bool) (x : V) :
    bits (q.g.row s x) ⊆ neighbors R s x :=
  fun y hy => mem_filter.mpr ⟨mem_univ _, h.edges s x y hy⟩

theorem Fits.space (h : Fits R q) (e : side R s x y = true)
    (miss : y ∉ bits (q.g.row s x)) : q.g.full s x = false := by
  have strict : bits (q.g.row s x) ⊂ neighbors R s x :=
    ⟨h.subG s x,fun bad => miss (bad (mem_filter.mpr ⟨mem_univ _,e⟩))⟩
  have lt := card_lt_card strict
  rw [h.neighbors_card s x] at lt
  have hlt : q.g.row s x < 2^35 := rowMask_lt _ _ _
  rw [Table.full, popLe3_eq_min hlt]
  change decide (min 3 (bits (q.g.row s x)).card = 3) = false
  exact decide_eq_false (by omega)

theorem Fits.subU (h : Fits R q) (s : Bool) (x : V) :
    neighbors R s x ⊆ bits (q.upper s x) := by
  intro y hy
  have edge := (mem_filter.mp hy).2
  by_cases old : y ∈ bits (q.g.row s x)
  · unfold Data.upper
    dsimp only
    split
    · exact old
    · exact bits_mod.mpr (hit_or.mpr (Or.inl old))
  have rev : side R (!s) y x = true := by rw [side_flip]; exact edge
  have miss : x ∉ bits (q.g.row (!s) y) := mt (h.symm s x y).mpr old
  have room : y ∈ bits (q.g.room (!s)) := by
    apply support_iff.mpr
    exact ⟨List.mem_finRange _, by rw [h.space rev miss]; rfl⟩
  have absent : y ∉ bits (distForb 35 (q.g.get s) (q.g.get (!s)) x.val) := by
    intro hr
    have sub : ∀ i j : V, (rowMask 35 (q.g.get s) i.val).testBit j.val = true →
        side R s i j = true := fun i j v => h.edges s i j (mem_bits.mpr v)
    have sym : ∀ i j : V, (rowMask 35 (q.g.get s) i.val).testBit j.val =
        (rowMask 35 (q.g.get (!s)) j.val).testBit i.val := by
      intro i j
      exact Bool.eq_iff_iff.mpr (mem_bits.symm.trans ((h.symm s i j).trans mem_bits))
    have no : (rowMask 35 (q.g.get s) x.val).testBit y.val = false := by
      apply Bool.eq_false_iff.mpr
      exact fun eq => old (mem_bits.mpr eq)
    exact distForb_sound (side_valid h.valid s) sub sym edge no (mem_bits.mp hr)
  simp only [Data.upper, h.space edge old, Bool.false_eq_true, ↓reduceIte]
  apply bits_mod.mpr
  apply hit_or.mpr
  right
  refine hit_diff.mpr ⟨room,?_⟩
  intro z
  exact (hit_or.mp z).elim (fun hz => h.banned s x y hz edge) absent

theorem Fits.inBall (h : Fits R q) (a : linked (side R s) x y) : y ∈ bits (q.ball s x) := by
  obtain ⟨_,l,first,second⟩ := a
  have rev : side R (!s) l y = true := by rw [side_flip]; exact second
  have u := h.subU s x (show l ∈ neighbors R s x from mem_filter.mpr ⟨mem_univ _,first⟩)
  have v := h.subU (!s) l (show y ∈ neighbors R (!s) l from mem_filter.mpr ⟨mem_univ _,rev⟩)
  exact hit_or.mpr (Or.inr (follow_mem (List.mem_finRange _) u v))

theorem Fits.missing (h : Fits R q) (test : q.missing s x y = true) :
    distant (side R s) x y := by
  rw [Data.missing, beq_iff_eq] at test
  have center (u : V) : u ∈ bits (q.ball s u) := hit_or.mpr (Or.inl (mem_mask.mpr rfl))
  refine ⟨?_,fun e => hit (h.inBall e) (center y) test,?_⟩
  · intro eq
    subst y
    exact hit (center x) (center x) test
  · rintro m ⟨a,ne,l,ml,yl⟩
    have rev : linked (side R s) y m := ⟨ne.symm,l,yl,ml⟩
    exact hit (h.inBall a) (h.inBall rev) test

def shortage (q : Data) (s : Bool) (x : V) : Bool :=
  decide (popLe3 (q.upper s x) < 3)

theorem Fits.enough (h : Fits R q) (bad : shortage q s x = true) : False := by
  have le := card_le_card (h.subU s x)
  rw [h.neighbors_card s x] at le
  rw [shortage,popLe3_eq_min (upper_lt q s x),decide_eq_true_eq] at bad
  change min 3 (bits (q.upper s x)).card < 3 at bad
  omega

def prune (q : Data) (s : Bool) (x y : V) : Data :=
  if shortage {q with g := q.g.addI s x y} s x then
    {q with ban := q.ban.addI s x y}
  else q

theorem Fits.prune_ok (h : Fits R q) (s : Bool) (x y : V) :
    Fits R (prune q s x y) := by
  unfold prune
  split
  · rename_i bad
    exact h.addBan (fun e => (h.addI e).enough bad)
  · exact h

def forced (q : Data) (s : Bool) (x y : V) : Bool :=
  decide (cap 4 (q.upper s x) ≤ 3) && (q.upper s x).testBit y.val

theorem Fits.must (h : Fits R q) (test : forced q s x y = true) :
    side R s x y = true := by
  rw [forced,Bool.and_eq_true,decide_eq_true_eq,cap_eq _ (upper_lt _ _ _)] at test
  have eq : neighbors R s x = bits (q.upper s x) :=
    eq_of_subset_of_card_le (h.subU s x) (by rw [h.neighbors_card s x]; omega)
  have hy : y ∈ bits (q.upper s x) := mem_bits.mpr test.2
  rw [← eq] at hy
  exact (mem_filter.mp hy).2

def five (q : Data) (s : Bool) (b : ℕ) : Bool :=
  let m := b % 2^35
  (cap 6 m == 5) && (List.finRange 35).all fun i =>
    !m.testBit i.val || (List.finRange 35).all fun j =>
      (!m.testBit j.val || i == j) || q.missing s i j

theorem Fits.no_five {b : ℕ} (h : Fits R q) (bad : five q s b = true) : False := by
  let m := b % 2^35
  have lt : m < 2^35 := Nat.mod_lt _ (Nat.two_pow_pos _)
  change ((cap 6 m == 5) && (List.finRange 35).all fun i =>
    !m.testBit i.val || (List.finRange 35).all fun j =>
      (!m.testBit j.val || i == j) || q.missing s i j) = true at bad
  rw [Bool.and_eq_true,beq_iff_eq,cap_eq _ lt,List.all_eq_true] at bad
  refine h.avoid s ⟨bits m,by omega,?_⟩
  intro i hi j hj ne
  have ti := bad.2 i (List.mem_finRange i)
  have ii := mem_bits.mp hi
  have jj := mem_bits.mp hj
  rw [ii, Bool.not_true, Bool.false_or, List.all_eq_true] at ti
  have tj := ti j (List.mem_finRange j)
  apply h.missing
  simpa [jj,ne] using tj

end Cage70.TwinSearch

namespace Cage70.TwinSearch
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip
open Cage70.Strip.Search Finset

variable {R : Inc} {q : Data} {s : Bool} {x y z : V}

theorem Avoid.perm (h : Avoid R) (p : Perms) : Avoid (renamed R p) := by
  rintro s ⟨A,card,far⟩
  apply h s
  refine ⟨A.image (p s), (card_image_of_injective _ (p s).injective).trans card,?_⟩
  intro i hi j hj ne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
  exact (renamed_distant _ _ _ _ _).mp
    (far u hu v hv (fun e => ne (congrArg (p s) e)))

theorem Fits.swap (h : Fits R q) (rows : q.g.row (!s) y = q.g.row (!s) z)
    (e : side R s x y = true) : ∃ R', Fits R' (init (q.g.addI s x z)) := by
  let p : Perms := fun t => if t = s then Equiv.refl V else Equiv.swap y z
  have ne : (!s) ≠ s := by cases s <;> decide
  have fixed (u : V) : p s u = u := by simp [p]
  have same (u : V) : q.g.row (!s) (p (!s) u) = q.g.row (!s) u := by
    simp only [p, if_neg ne]
    by_cases eq : u = y
    · subst u
      rw [Equiv.swap_apply_left,rows]
    by_cases eq' : u = z
    · subst u
      rw [Equiv.swap_apply_right,rows]
    rw [Equiv.swap_apply_of_ne_of_ne eq eq']
  have old : Fits (renamed R p) (init q.g) := by
    refine ⟨h.valid.perm _ _,h.avoid.perm _,?_,h.symm,empty_ok _⟩
    intro t i j hit
    change j ∈ bits (q.g.row t i) at hit
    rw [renamed_side]
    change side R t (p t i) (p (!t) j) = true
    have dirs : t = s ∨ t = !s := by cases t <;> cases s <;> decide
    rcases dirs with eq|eq
    · subst t
      rw [fixed]
      apply h.edges
      rw [h.symm,same]
      exact (h.symm _ _ _).mp hit
    · subst t
      rw [Bool.not_not,fixed]
      apply h.edges
      rw [same]
      exact hit
  refine ⟨renamed R p, old.addI ?_⟩
  rw [renamed_side]
  change side R s (p s x) (p (!s) z) = true
  have flip : p (!s) z = y := by simp [p,ne]
  rw [fixed,flip]
  exact e

def remain (q : Data) (s : Bool) (x : V) := bitDiff (q.upper s x) (q.g.row s x)

def extend (g : Table) (s : Bool) (x : V) (left : ℕ) : Prop :=
  ∃ y ∈ bits left, ∃ R, Fits R (init g) ∧ side R s x y = true

theorem Fits.choose (h : Fits R q) (short : q.g.full s x = false) :
    extend q.g s x (remain q s x) := by
  have lt : q.g.row s x < 2^35 := rowMask_lt _ _ _
  have few : (bits (q.g.row s x)).card < 3 := by
    rw [Table.full,popLe3_eq_min lt] at short
    change decide (min 3 (bits (q.g.row s x)).card = 3) = false at short
    by_contra! big
    rw [decide_eq_true (by omega : min 3 (bits (q.g.row s x)).card = 3)] at short
    contradiction
  have extra : ∃ y ∈ neighbors R s x, y ∉ bits (q.g.row s x) := by
    by_contra! allEdges
    have sub : neighbors R s x ⊆ bits (q.g.row s x) := fun y hy => allEdges y hy
    have le := card_le_card sub
    rw [h.neighbors_card] at le
    omega
  obtain ⟨y,inc,miss⟩ := extra
  exact ⟨y,hit_diff.mpr ⟨h.subU _ _ inc,miss⟩,R,h.reset,(mem_filter.mp inc).2⟩

def exclude (g : Table) (s : Bool) (y z : V) : ℕ :=
  if g.row (!s) y == g.row (!s) z then mask y ||| mask z else mask y

theorem reduce {g : Table} {left : ℕ} (y z : V) (h : extend g s x left)
    (bad : (∃ R, Fits R (init (g.addI s x y))) → False) :
    extend g s x (bitDiff left (exclude g s y z)) := by
  obtain ⟨u,hu,R,ok,e⟩ := h
  refine ⟨u,hit_diff.mpr ⟨hu,?_⟩,R,ok,e⟩
  have miss : u ∉ bits (mask y) := by
    intro hit
    have eq := mem_mask.mp hit
    subst u
    exact bad ⟨R,ok.addI e⟩
  unfold exclude
  split
  · rename_i test
    intro hit
    have eq := mem_mask.mp ((hit_or.mp hit).resolve_left miss)
    subst u
    exact bad (ok.swap (beq_iff_eq.mp test).symm e)
  · exact miss

end Cage70.TwinSearch

namespace Cage70.TwinSearch
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip
open Cage70.Strip.Search Finset

inductive Task where
  | solve (q : Data)
  | choose (g : Table) (s : Bool) (x : V) (left : ℕ)

def Task.feasible : Task → Prop
  | .solve q => ∃ R, Fits R q
  | .choose g s x left => extend g s x left

inductive Tree where
  | close (s : Bool) (x : V)
  | clique (s : Bool) (b : ℕ)
  | cut (s : Bool) (x y : V) (tail : Tree)
  | force (s : Bool) (x y : V) (tail : Tree)
  | fork (s : Bool) (x : V) (choices : Tree)
  | take (y z : V) (child rest : Tree)
  | done

def Tree.check : Tree → Task → Bool
  | .close s x, .solve q => shortage q s x
  | .clique s b, .solve q => five q s b
  | .cut s x y tail, .solve q => tail.check (.solve (prune q s x y))
  | .force s x y tail, .solve q =>
    forced q s x y && tail.check (.solve (init (q.g.addI s x y)))
  | .fork s x choices, .solve q =>
    (!q.g.full s x) && choices.check (.choose q.g s x (remain q s x))
  | .take y z child rest, .choose g s x left =>
    child.check (.solve (init (g.addI s x y))) &&
      rest.check (.choose g s x (bitDiff left (exclude g s y z)))
  | .done, .choose _ _ _ left => left == 0
  | _,_ => false

theorem Tree.reject (t : Tree) {task : Task} (good : t.check task = true)
    (h : task.feasible) : False := by
  induction t generalizing task with
  | close s x =>
    cases task with
    | solve q =>
      obtain ⟨R,hq⟩ := h
      exact hq.enough (s := s) (x := x) good
    | choose => simp [Tree.check] at good
  | clique s b =>
    cases task with
    | solve q =>
      obtain ⟨R,hq⟩ := h
      exact hq.no_five (s := s) (b := b) good
    | choose => simp [Tree.check] at good
  | cut s x y tail ih =>
    cases task with
    | solve q =>
      obtain ⟨R,hq⟩ := h
      exact ih (task := .solve (prune q s x y)) good ⟨R,hq.prune_ok s x y⟩
    | choose => simp [Tree.check] at good
  | force s x y tail ih =>
    cases task with
    | solve q =>
      obtain ⟨R,hq⟩ := h
      rw [Tree.check,Bool.and_eq_true] at good
      exact ih good.2 ⟨R,(hq.addI (hq.must good.1)).reset⟩
    | choose => simp [Tree.check] at good
  | fork s x choices ih =>
    cases task with
    | solve q =>
      obtain ⟨R,hq⟩ := h
      rw [Tree.check,Bool.and_eq_true] at good
      have short : q.g.full s x = false := by simpa using good.1
      exact ih good.2 (hq.choose short)
    | choose => simp [Tree.check] at good
  | take y z child rest ih jh =>
    cases task with
    | solve => simp [Tree.check] at good
    | choose g s x left =>
      rw [Tree.check,Bool.and_eq_true] at good
      exact jh good.2 (reduce y z h (ih good.1))
  | done =>
    cases task with
    | solve => simp [Tree.check] at good
    | choose g s x left =>
      obtain ⟨y,hit,_⟩ := h
      have eq : left = 0 := by simpa [Tree.check] using good
      simp [eq] at hit

def decode : ℕ → Bool → ℕ → Tree
  | 0, _, _ => .done
  | d+1, mode, n =>
    if mode then
      if n = 0 then .done else
      let pair := n.testBit 0
      let off := if pair then 13 else 8
      let key := (n >>> 2) % (if pair then 2048 else 64) - 1
      let y := Fin.ofNat 35 (if pair then key / 35 else key)
      let z := Fin.ofNat 35 key
      let tail := n >>> off
      if n.testBit 1 then
        let width := tail % 131072
        .take y z (decode d false ((tail >>> 17) % (1 <<< width)))
          (decode d true (tail >>> (17 + width)))
      else .take y z (decode d false tail) .done
    else
      let v := n >>> 2
      let k := v % 4096
      let x := Fin.ofNat 35 (k / 35)
      let y := Fin.ofNat 35 k
      let s := decide (1225 ≤ k)
      match n % 4 with
      | 0 => if v < 70 then .close (decide (35 ≤ v)) (Fin.ofNat 35 v)
             else .clique (v.testBit 0) (v >>> 1)
      | 1 => .cut s x y (decode d false (n >>> 14))
      | 2 => .force s x y (decode d false (n >>> 14))
      | _ =>
        let p := v % 128
        .fork (decide (35 ≤ p)) (Fin.ofNat 35 p) (decode d true (n >>> 9))

def accepts (u : ℕ × ℕ) (d n : ℕ) : Bool :=
  (decode d false n).check (.solve (init ⟨u.1,u.2⟩))

def closed (u : ℕ × ℕ) : Prop := ∀ R, Fits R (init ⟨u.1,u.2⟩) → False

theorem accept_sound {u : ℕ × ℕ} {d n : ℕ} (h : accepts u d n = true) : closed u :=
  fun R f => (decode d false n).reject (task := .solve (init ⟨u.1,u.2⟩)) h ⟨R,f⟩

end Cage70.TwinSearch

namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip
open Cage70.Petersen Cage70.Strip.Search

theorem five_of_distant {R : Inc} {S : Finset V} (n : S.card = 5)
    (far : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → distant R i j) : Five R S := by
  refine ⟨n, ?_⟩
  intro x hx y hy ne
  obtain ⟨_,nl,nw⟩ := far x hx y hy ne
  apply mem_compl.mpr
  intro hit
  rcases (mem_filter.mp hit).2 with eq | e | ⟨k,u,v⟩
  · exact ne eq.symm
  · exact nl e
  · exact nw k ⟨u,v⟩

theorem three_models {R : Inc} (h : ValidInc 35 R) (e : ¬ Avoid R) :
    Supports canonicalB canonicalC R := by
  by_contra bad
  apply e
  intro s hs
  obtain ⟨S,sz,far⟩ := hs
  have cert := classify_five (side_valid h s) (five_of_distant sz far)
  cases s
  · exact bad cert
  · exact bad (supports_of_transpose cert)

theorem join_replay
    (start : ∀ R : Inc, ValidInc 35 R → Avoid R →
      ∃ (T : Inc) (k : Fin 174), ValidInc 35 T ∧ Avoid T ∧
        Fits T (build (decide (kind k = 10)) (Cage70.Twins.mask (Cage70.Twins.seed k))))
    (cert : ∀ k, TwinSearch.closed (packedSeed k)) :
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1.H2 := by
  intro R rows cols pair sq _columns
  have h : ValidInc 35 R := ⟨rows,cols,pair,sq⟩
  apply three_models h
  intro no
  obtain ⟨T,k,ht,n,a⟩ := start R h no
  exact cert k T ⟨ht,n,a.2,a.1,empty_ok _⟩

end Cage70.Twins


namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

variable {b : Bool} {R : Inc} {M : Mat}

theorem Trees.flip (t : Trees b R) : Trees b (side R true) := by
  have eq (s : Bool) : side (side R true) s = side R (!s) := by cases s <;> rfl
  constructor
  · intro s i
    rw [eq]
    exact t.one _ _
  · intro s i
    rw [eq]
    exact t.two (!s) i
  · intro s i
    rw [eq]
    exact t.three _ _
  · intro s i hi
    rw [eq]
    exact t.remote _ _ hi

theorem rank_basic {p : Orders}
    (a : ∀ i j, M i j = cross b R false (p false i) (p true j)) :
    Ranked b R M p := by
  intro s i j
  cases s
  · exact a i j
  · exact (a j i).trans (cross_rev b R false _ _).symm

theorem select_matrix (h : ValidInc 35 R) (n : Avoid R) (t : Trees b R) :
    ∃ (U : Inc) (k : Fin 174) (p : Orders), ValidInc 35 U ∧ Avoid U ∧
      Trees b U ∧ b = decide (kind k = 10) ∧ (∀ s, Allowed b (p s)) ∧
      Ranked b U (mask (seed k)) p := by
  have rev (i j : I) : cross b R false i j = cross b R true j i :=
    (cross_rev b R false j i).symm
  have col (j : I) : degree (fun i => cross b R false i j) ≤ 2 := by
    simp only [rev]
    exact cross_degree h t true j
  have cs (i k j : I) (ne : i ≠ k) (eq : i.val / 2 = k.val / 2) :
      cross b R false i j = true → cross b R false k j = false := by
    rw [rev,rev k j]
    exact cross_siblings h t true _ _ _ ne eq
  have path (e : b = true) : (∀ j, cross b R false 0 j = false) ∧
      (∀ i, cross b R false i 0 = false) ∧ cross b R false 1 1 = false := by
    subst b
    exact cross_path h t false
  obtain ⟨k,p,q,flip,hk,hp,hq,m⟩ := classify_unbased b (M := cross b R false)
    (cross_degree h t false) col (cross_siblings h t false) cs path (cross_sum h t false)
  cases flip
  · refine ⟨R,k,(fun s => if s then q else p),h,n,t,hk,?_,?_⟩
    · intro s; cases s
      · exact hp
      · exact hq
    · exact rank_basic (fun i j => (m i j).symm)
  · refine ⟨side R true,k,(fun s => if s then p else q),h.transpose,n.flip true,t.flip,hk,?_,?_⟩
    · intro s; cases s
      · exact hq
      · exact hp
    · apply rank_basic
      intro i j
      exact (m i j).symm.trans (rev (p j) (q i))

theorem position_matrix (h : ValidInc 35 R) (n : Avoid R) (t : Trees b R)
    {p : Orders} (hp : ∀ s, Allowed b (p s)) (rank : Ranked b R M p) :
    ∃ U, ValidInc 35 U ∧ Avoid U ∧ Trees b U ∧ Positioned b U M := by
  have fixed (e : b = true) (s : Bool) := ((hp s).2 e).1
  obtain ⟨q,hq,hq0,aligned⟩ := rank.children h t fixed
  obtain ⟨r,tree,moves,_⟩ := reorder_trees t p q (fun s => sibling_iff _ (hp s).1)
    fixed (fun s i => congrArg Fin.val (hq s i)) hq0
  exact ⟨renamed R r,h.perm _ _,n.move r,tree,positioned_of rank fixed hq aligned r moves⟩

theorem place_all (h : ValidInc 35 R) (n : Avoid R) (t : Trees b R)
    (al : Positioned b R M) :
    ∃ U, ValidInc 35 U ∧ Avoid U ∧ Fits U (build b M) := by
  have cap (s : Bool) (i : Fin 12) :
      (allot b M s i).card ≤ (univ.filter fun x => Down b R s i x ∧ fresh b x).card := by
    exact card_image_le.trans ((card_range _).le.trans (amount_le h t al s i))
  obtain ⟨r,fix,mapped⟩ := attach h t (allot b M) (allot_fresh h t al)
    (allot_disjoint h t al) cap
  have pos : Positioned b (renamed R r) M := fun s i j =>
    (meet_fix r fix).trans (al s i j)
  exact ⟨renamed R r,h.perm _ _,n.move r,fits_build (t.fix r fix) pos
    (fun s i x a => (down_fix r fix).mpr (mapped s i x a))⟩

theorem has_start (h : ValidInc 35 R) (a : Avoid R) :
    ∃ (T : Inc) (k : Fin 174), ValidInc 35 T ∧ Avoid T ∧
      Fits T (build (decide (kind k = 10)) (mask (seed k))) := by
  obtain ⟨s,x,z,e⟩ := a.pair h
  have hS := side_valid h s
  obtain ⟨p,b,t⟩ := normalize_trees hS x z e
  obtain ⟨U,k,q,hU,nU,tU,hk,allowed,rank⟩ := select_matrix
    (R := renamed (side R s) p) (hS.perm _ _) ((a.flip s).move p) t
  obtain ⟨W,hW,nW,tW,pos⟩ := position_matrix hU nU tU allowed rank
  obtain ⟨T,hT,nT,fit⟩ := place_all hW nW tW pos
  rw [hk] at fit
  exact ⟨T,k,hT,nT,fit⟩

end Cage70.Twins

/-! Run the certificates on the inputs calculated directly from the 174
representatives. Only successful Boolean evaluations yield refutations. -/
namespace Cage70.TwinSearch
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip
open Cage70.Strip.Search Finset

def starts : List (ℕ × ℕ) := (List.finRange 174).map Cage70.Twins.packedSeed

def safe (l : List (ℕ × ℕ)) := ∀ p ∈ l, closed p

def verify : List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => true
  | n::ns, p::ps => accepts p 64 n && verify ns ps
  | _, [] => false

theorem attach {ns : List ℕ} {l : List (ℕ × ℕ)} (h : verify ns l = true)
    (r : safe (l.drop ns.length)) : safe l := by
  induction ns generalizing l with
  | nil => exact r
  | cons n ns ih =>
    cases l with
    | nil => simp [verify] at h
    | cons u us =>
      rw [verify,Bool.and_eq_true] at h
      have ok := ih h.2 r
      intro v mem
      rcases List.mem_cons.mp mem with e|tail
      · subst v
        exact accept_sound h.1
      · exact ok v tail

theorem noneLeft : safe [] := by simp [safe]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem suffix98 : safe (starts.drop 98) :=
  attach (ns := [0x1c89788ba2c693fc4cd09c89788ba2c693fc27c876614d83060357ea4009a5cfb0058c17c876614d83060357ea6266002d973ee26d,
    0x4224e2934a4cb136a615138c04224e2934a4cb13680101dbe1316000b3922d30d,
    0x361e9279e9ddac9d82f10bb42f2800c98d68b8bcec3d24f453d04f3d3bb4009acdd82f10bb42f2800c98d68b,
    0x1f9176b866290e95b9b54002d667798150713518ecc69859d6a7149b3ac9d82f10bb42f2800c98d68b80fc8bb5c3314874adcdaa0016b33bcc0a8389a8c76634c2ceb538a4d9d4c5801e4cdd82f10bb42f2800c98d68b,
    0xc923eb867048f200156677981506c9d893b24dc93c800c98d79247d70ce091e4002accef64ec49d926e49e40064c6b41802e8c0e83,
    0x86251a900a2eb209b448d51a94474006460739b865fefcf31a456e9431a5f6001c7286251a900a2eb209b448d51a94474006460739b865fefcf0bd5108c30a00e76358ae185,
    0xe41746412f74c045e16349ee1496cf04348002cd5c82e8c825ee9808bc2869001598d67b,
    0x2091f8c7d31f2a3f3018261d964650591e58fd851a13284e613570cbfd27e80fa02a7eb801a66077bb1a4f70a4b67821a400166a8247e31f4c7ca8fcc0609876591941647963f614684ca13984d5c32ff49fa03e80a9fae0069981dee869005458d67b,
    0xf44c052751784e0e70cadcf793bb4c0a837eb92f149945d16349ee1496cf04348002cd5e8980a4ea2f09c1ce195b9ef2776981506fd725e29328ba2869003398d67b,
    0xe8820a4150629814e701b4054fab4825ee9808bc2c693dc292d910986a612982a60200406ae8820a4150629814e701b4054fab4825ee9808bc2869002c58d67b,
    0x143fc2faac42520979a5fa2eeb867a12f5884a412e74bc45d1002b31acf6e143fc2faac42520979a5fa2eea1ac007070df425eb1094825ce9788ba286b001918d67b,
    0xf03a74e11418904245f8c0a73876a03a80aa221123ec8eb238800ccc0ee76349ee1496cf04348002cd5e074e9c2283120848bf1814e70ed40750154442247d91d64710019981dce869003f98d67b,
    0x432509941650193f4f4574864a13282ca0327e9e8a8f944d2006b70dc045eb134800918d6834786269,
    0x1440daff0beab14f386608942a3f26871a0520982250a8fc9a1c68100104c0e5b176a29e006931afb1c33044a151f93438d02904c1128547e4d0e340800826072d802d98d6ff1769fe17d5402385cff,
    0x4111f9389a2f28b833a0ae82a60a581b629e70cf61d327069b03179e1316cb43014bf3ac86bf25ee8f5481c007f7e2d8bb514f003f18d70447e4e268bca2e0ce82ba0a9829606d70cf61d327069b03179e1316cb43014bf3ac86bf25ee8f5481c007f7e2d8bb400ee635bfc03465cff,
    0x7c45a515d634a2e03e22d28aea62c0031635a2d2f9,
    0x7c458515d634a2e03e22c28aea62c0031635a2d2f9,
    0x341d7275ac16741d7275a8008dd8cee1977981506c9e887921a486ac45a200a7bc9dda00326a33b866069868bdb0593fbf5481a9f5278e9815060124635e83ae4eb582ce83ae4eb50011bb19dc32ef64f443c90d2435622d10053de4eed00193519dc33034c345ed82c9fdfaa40d4fa93c74021cc6b4180720c0e83,
    0x4243c30aac19301ebf62e19f1176c4c32d544788bb6261645800626072d802458d70388848786155832603d7ec6386002e386fc45db130cb5511e22ed89859160018981cb71c30027d8d703,
    0x3b0e993834d81302a0d93e13051795e73e89808bc200246e3fc07c8bc626587660367f88009afcb739815060109635f61d327069b02c9f09828bcaf39f44c045e10012371fe03e45e3132c3b301b3fc4004d7e5b9c01e6c6b4180550c0e83,
    0x3912f117458d27f7c884bf52f94bd52f100203b7225e22e8a2dd178c4ca004e6359fe265,
    0x3e22b28aaa2a28a6c0420eb538a4d9d3444c854c5800bae1bf88aca2aa98b000c58d68b,
    0x1b0f493d14f413bb61c98cd87a49e8a7a09ddb0e4c19c2ec801a5c36ef82945d9,
    0x703f44fcd3de58d22b74e07e89f9a7bc8bd4003f6358ac5d9,
    0x1d21d18e0a0b26784d60a97e798d28b8335c33f1130c4aa0024635c2e33a43a31c14164cf09ac152fcf31a517066c944009570dfc44c312ac9440032635c2e479,
    0x8025026851815071353ce4b6c69859d6a7149b3a97d4082fdac04012813428c0a8389a9e725b634c2ceb538a4d9d4c58015acdc898b000598d68b,
    0x341d7275ac164cf23eb865de60541b245262198766199854f4d872602a7f8a1d3e88aea1a22f14054ff100139e9ce7d4981506011a635e83ae4eb582c99e47d70cbbd9229310cc3b30ccc2a7a6c3930153fc50e9f445750d1178a02a7f88009cf4e73ea40208c6b4180640c0e83,
    0x1926219655901874bcdc330c94265058b88d12341a2219284ca0b1711a246830013cc0e5b0066b1ae06e19e07ea9ef20023635a1de324c432cab2030e979b86619284ca0b1711a246834443250994162e23448d060027981cb600cd635c0d28200ab386f81faa7bca5040031635a1d26d,
    0xc923eb867048f200156677981506c9f0824bce7d1045000b370acfd280a9fe2874fc22c286abce7d115d43440048dc2b3f4a02a7f880142f4e7302a0c02d6c6bc923eb867048f200156677b27c2092f39f44114002cdc2b3f4a02a7f8a1d3f08b0a1aaf39f445750d10012370acfd280a9fe20050bd39c02aac6b4180774c0e83,
    0xd075c9d6a730b864cf284c8fb1953866c49fb238c6540031635e4942647d70cd893f64710011b1ae06e19e07e89ef200236358ac01a25d03,
    0x1083ad4e293674d1132153164c2a1e54c4530d4c160b310986a612982a60200406a841d6a7149b3a688990a98b26150f2a622986a60b0593d802e58d67b,
    0x11097ea5f297aa5e2f91097aa5e2871000c9c371097ea5f2871000c98d67b,
    0x881d5511f11614574004660733b866022697eb98d273968a23e22c2001530398c0118ccf3688089a603a80a9276888448fb23cc8eb23880104c0ee7005831acf7059881d5511f11614574004660733b866022697eb98d273968a23e22c2001530398c0118ccf382c9ec0274d501134c07501524ed110891f647991d64710020981dcf0593d803198d67b,
    0x440f4988b43bb4002c60733b866187e89e8a68b1a0d11f1151453400466072d8024d8d70770cc045eb01d405493d4442247591c4004a60773b8660e00aa6359edf2207a4c45a1dda001630399dc330c3f44f453458d0688f88a8a29a002330396c0126c6b83a1c4013170dc045eb01d405493d4442247591c4004a60773b8660e871002e18d67b,
    0x208942a3f30e9fc49f51f100123f2cfefd531a517066b867e22618976259001931ae1f09f112ec4b2c6987b865de98d001799a08942a3f30e9fc49f51f100123f2cfee1987bf5498d002bd8d68b,
    0x1d874c9c1a6c0b26484d60a970ce084c60a50011b343dfaa0041b1ad1709d874c9c1a6c0a634004066c909ac152e19c1098c14a00236687bf5498d002458d68b,
    0x7c45b5169459515d634a0e33e22da8b4a2ca8aea414004d635a0d1e1,
    0x1e08209f6a794bc7c8df62650011b1acff132c3a744b332869d35286800fde8cee19fc8b962e143640064c6b8bb867e22da8b4a2c20031635a0e33c10413ed4f2978f91bec4ca00236359fe265874e8966650d3a6a50d001fbd19dc33f9172c5c286c800c98d717482802e8e1bf88b6a2d28b0a414003f635a0d1e1,
    0x7c45b5165458515d634a0e33e22da8b2a2c28aea414004d635a0d1e1,
    0x1f88269f8279a98f4c698b9d8271a9b52e19f88b6a2ca8b0800c58d6838cfc4134fc13cd4c7a634c5cec138d4da94828011ce1bf88b6a2ca8b0a414003f635a0d1e1,
    0x3b05e217685e5634a2e0cd80ec4c58002ccdd82f10bb42f2800c98d68b,
    0x180c0a838298e0d64ec49d926e49e40064c6bec3834d8164ec49d926e49e40064c6b4180214c0e83,
    0x22241310000830398e0a6383633b0e22000b3544482620001060731c19c00526677b1a457036b6760bc400166688904c400020c0e638298e0d8cec3888002cd511209880004181cc70670014999de2f1004658d62b,
    0xec4be60aa7c82250a8fca2dd17939c282fd500195f97044a151f945ba2f26b84e5faa0032baadeec6915c0dad9d87069b02002466ec4be60aa7c82250a8fca2dd17939c282fd500195f97044a151f945ba2f26b84e5faa0032baadee2f1005258d62b,
    0x4124018ff63f98fd51f93888e0e38462d9,
    0x3b12f917660aa82945d9,
    0xec3834d81176a0b3920b22b82a8d81001cb30ac5e9634a2e0cd80ec4c58002ccdd87069b022ed416724164570551b02003966158bd298b002d98d68b,
    0x3246ca7091c1b01d898b000599b246ca7091c1a98b000fd8d68b,
    0x190e0d82cc3251d9466515944650d34558d2ff0039bb22e0321c1a98b0008e0b70c947651994565119434d15634bfd3160040bb22d301,
    0x3b0e263838e2180ec3898e0e4c580064f5d87131c1c710a62c004079da2d301,
    0x3c42930e9e90a280055ea167e69e8275ab1a517066c076262c001666f10a4c3a7a428a00157a859f9a7a09d6a98b002458d68b,
    0x180c0a838298e0d64ec49b60a682a40064c6bec3834d8164ec49b60a682a40064c6b4180214c0e83,
    0xf43ee4f2d3a862f3044a151f90012bf1ee1d3e87dc9e5a750c5e608942a3f200257e3b80219ea212c4c7ed200c6e4711429d067414d09b4293098c07d01743a5ee00d579db9d8d22b81b5b3b05e2000b337a1f727969d4317982250a8fc80095f8f70e9f43ee4f2d3a862f3044a151f90012bf1dc010cf51096263f69006372388a14e833a0a684da14984c603e80ba1d2f7006abcedce2f1008f18d62b,
    0x1d87069b02c9d897cc155052800c98d62b74ec3834d8117a80064cdd897cc155052800c98d62b,
    0xc91f8c6cb16cc0dcd18206e000ab3648fc63658b660aa3604009a5cef634a2e0cd80ec4c58002ccd923f18d962d981b9a3040dc001566c91f8c6cb16cc1546c080134b9de98b003c98d68b,
    0x3a1e739236538480046dd0b874e48d94e0e84d602e874c2c00aaf3b73b1a517066c076262c001666e879ce48d94e120011b742e1d392365383a13580ba1d30b002abcedce98b003c58d68b,
    0x7a43ab0e6c3930e2c53d0631c3c70741661928eca332869a2ac697fbce616006d7645c07a43ab0e6c3930e2c53d0631c3c707262c008682dc3251d946650d34558d2ff79cc2d316003dbb22d301,
    0x180c0a838298e0d64ec49b60a682a40064c6bec3834d8164ec49b60a682a40064c6b4180214c0e83,
    0x1f068098eae1e87dc9e5a750b1a45703680159bbe0d0131d45e686140080cde87dc9e5a7508bc5108801398d62b,
    0x341d7a7309f85245262c98326327971c1d1b321baf3973a18281ab1a457059f83404c750012396c6348ade72f73a840082dda0ebd3984fc292293164c193193cb8e0e8d990dd79cb9d0c140d60b3e87dc9e5a750800c9b857108805098d62b,
    0x111055466482ce40003bb0ae06e4be400b2d58206e000ab36482ce40003bb0ae0aa360400b25cef,
    0x32426b054be603029de5a53464c8d851a1327c86251a8ba99140033635bee4130379c8ae06e383a135008dbd648518002ad580c0a779694d19323614684c9f218946a2ea645000cd8d6fb904c0de722b81b8e228fc40236cc67,
    0xf10993e7430298e13238440072f592146000ab57430298e14643340072ccf3,
    0x1e08693e7488e8000730398e132384400b2f592146000ab57488e8000730398e146433400b2ccf3,
    0xf0433613284d623a1814c70991c2200396af0433613284d40064c6bf03844d8568f0433613284d40064c6b3b80214c0e77,
    0x410e0e7c80444000012607779c1d09a80175ebc0e22000b3540222000009303bbce228fc400bacc67,
    0x8412001007e51f547973ce56e8bd0bd48af250524f3fc486b20c481d1d6c7551cc30a51c4c7091a1465f3ce4b6c6941c8262ec6987c825170671b05098c64210800804a5927647da412e74368ebe3a88fca922a0324c792f645c85e6459917d81b8e223478e0e3439e725b6349bde72b7634c3e412778518d4a987403d2d5082400200fca3ea8f2e79cadd17a17a915e4a0a49e7f890d6418903a3ad8eaa398614a3898e123428cbe79c96d8d283904c5d8d30f904a2e0ce36a98fd00f4b34210800804a5927647da412e74368ebe3a88fca922a0324c792f645c85e6459917d81b8e223478e0e3439e725b6349bde72b7634c3e412778518d86829403d25c63,
    0x110904bbcd8284c623c10cd41040048d58261d96458fd904bbc008ecde0820b47648256e001e663180178c0e63,
    0x228c6941c643105d79cb9d0c140d58d283002fc82e1082cbce5ce860a06ac69418017e0a1882ebce5ce860a06b2098420b2f3973a18281a80126090731e8033d8d683,
    0xe882ea0b28029b0511623e58d662cd96398d30f4189046419505984881a32646a0c50ed43a50f0c76d209779c4c7071c3a00ab82d9bde72f330298c0326d5d106141750594014007ecd623e58d662cd96398d30f4189046419505984881a32646a0c50ed43a50f0c76d209779c4c7071c3a00ab82d9bde72f368e882ea0b20023663180728c0e63,
    0x2022697eb98d27b96a9e72f3361a0a5888089a5fae6349ee5aa88f88b4a2ca8b0800c4c0e6379cbcc017cd5d106141750594014007ecdf1169459516168e882ea0b200236631801f8c0e63,
    0x3b126d4785155360a232415316d45dac6981c167b0e0d4559175634a0e412b7002f3b1bde72f330298c0200d5d8936a3c28aac47624da8f0a2aa003230398c0126cd920a98b6a2ed634c0e0b3d8706a2ac8bab1a5072095b80179d8def3979b47624da8f0a2aa0032663180518c0e63,
    0x40130d4a045ed6349ee0b3f8c693d80079dbb0da63608c0a7f876930149d45e16349ec0110dd004c3528117b60b3d86d31b046053fc3b4980a4ea2f0801c9b8f7176803898d67b,
    0x109136c3c311444230c280088c0ee7384a3664c3528117b58d27b82cfe1c3ac693d800b1dbd130149d515d17858d27b002b377a22ba86941650f136c3c311e8980a4ea2f0a1a4004086f445750d282c8ae211861400ac60773804d18d67b,
    0x1e0866a0827da9b0d052c478219a8209f6b11e0866a0827da800c8c0e630049b57644683ae4eb582cfa43ba8aec1656e003a76159815de00a230398c01b2cde0866a0827dab4683ae4eb582cfa43ba8aec1656e003a76159815de00a26631803f8c0e63,
    0x42128947f51713d08f223d14c0a6b8da90dd4144fc56348ae0b3f0c691580079cbd10d14114fb96348ac0090dd084a251fd45c4f423c88f453029ae36a43750513f160b3e8868a08a7dc800c9b857108804698d62b]) (by decide +kernel) noneLeft

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem suffix68 : safe (starts.drop 68) :=
  attach (ns := [0x140bfa2fca46d01ebf63299a05fd46aa0397eb4007d0cf783e9a3f0e1d3414c7917a53124c191f247891ed48da533c0fd13ed4da2360a5327b7cc91b2c5b2c83320501b404c005b2e7ba35400e886889054e62966a03a809a06e64a05d99568f493af4007c5c8794cf4407ae140bd31da9cc400306e89c0dcc940bb32ad1e9275e800f8b90600e686e880f6039708046bb1ac80095ba2600732e7bca66d1905375606e49ba53368c829bab03723c4004086b46414dd5176a0f994cd107cc0da002286b46414dd50012330ae0f9006e173dc03485c7f021c4176414a8f0a614d9d9052a3c2985320c0040635add2368326533623598b358d2b76c864a23286800958d6b746aa0c50054c3603f4a5327b375a14284d800aafcf701019739c1030c6bc06d29b427091c43037324423e48f123dafab001018d68794ce03694e12388606e64fc17c85ea80da02680a5f56002e31ad0600ca86f03ed606e3688d8294c9ec00acfd8261d964650584c8e1174f03878002cd58261d96465058508007eccf383e401e65cf70198171ddb2817f45f948da03d7ec653340bfa8d54072fd6800fa19ef07d367a43c30eecab5299f487864ce00124318d93d05fa17890d68756533044358002efde82fd0bc52993dc80a0048723dc3aa00f52e7980690b8ee02956afc3874d0531e45e94c4930647c91e247b523694cf03f44fb53688d8294c9edf3246cb16cb20cc81406d0130016cb9ee8d5003a21a22415398a59a80ea02681b9928176655a3d24ebd001f1721e533d101eb8502f4c76a731000c1ba2703732502eccab47a49d7a003e2e418039a1ba203d80e5c2011aec6b200256e89801ccb9ef299b46414dd581b926e94cda320a6eac0dc8f1001021ad190537545da83e6533441f30368008a1ad190537540048cc2b83e401b85cf700d2171fc087105d9052a3c29853676414a8f0a614c83001018d6b748da0c994cd88d662cd634addb219288ca1a0025635add1aa831401530d80fd294c9ecdd6850a136002abf3dc04065ce76cf487861dd87545e183e8e113614fb694cfa43c30eec3aa2f0c1f47089b0a7db001e21bd21e187761d517860fa3844d8594cfa43c30eec3aa2f0c1f47089b0a006a86398040da8e6023b2e3b829f58d780da53684e12388606e648847c91e247b5f56002031ad0f299c06d29c24710c0dcc9f82f90bd501b404d014beac005c635a0c01950de07dac0dc6d11b052993d80159fb04c3b2c8ca0b0991c22e9e070f00059ab04c3b2c8ca0b0a1000fd99e707c803ccb9eed9e90f0c3bb2ad4a67d21e1933800490c6364f417e85e2435a1d594cc110d6000bbf7a0bf42f14a64f720280121c8f70ea803d4b9e601a46af487861dd87545e183e8e113614fb694cfa43c30eec3aa2f0c1f47089b0a7db001e21bd21e187761d517860fa3844d8594cfa43c30eec3aa2f0c1f47089b0a006a86398040da8e6023b6359dc0eae5c77,
    0x18261d36185fe178900680b5fa182cc2e06e64841e8275aa354ff1424425f288f000920b64c52731490501d404c004d2e7bb6420f413ad606e4c092fa4c1400ba5c7782cc20f413ad51aa7f8a12212f94478004905149876619985648280ea026002e973ddb2107a09d6b037260497d260a005d2e3980631da10872a0b22fa9b0c98125f49829ddc007972ec4c092fa4c1500685160b31097c8bc4777000c9cbb12f9398a0a600193742c01f45ce7026e31afb12f9829a0fa43350413ed5a2817f606e4be40060cc6782cf625f305341f4866a0827dac164ce00726aa05fd82c99e06e4be4008ccc6700db1721e0304c3a6c30bfc2f1200d016bf4305985c0dd01f1169458515d36999211246c90b2408bea00412e779c1a00b82e43805bd9a107a09d6a8d53fc5091097ca23c002482d93149cc5241407501300134b9eed9083d04eb581b93024be9305002e971de0b3083d04eb546a9fe284884be511e00124145261d9866615920a03a809800ba5cf76c841e8275ac0dc98125f498280174b8e6018c768421ca82c8bea6c3260497d260a777001e5cbb13024be9305401a14582cc425f22f11ddc003272ec4be4e6282980064dd0b007d1739e0211242c903220c165ef037260497d260a00812e438161d8d7d897cc14d07d219a8209f6ad140bfb03725f200306633c167b12f9829a0fa43350413ed60b267003935502fec164cf03725f200466633c07c45a51614574da66484491b242c9022fa80104b9de706802e19a11242c903220c165ef037260497d260a0081635a1c066e5c87,
    0x603614dd668c87109c3a94544452625000b973ecc76634d0ff0beaae1c82f3000598d62b00339744cd4a0092336063f592817845a1352a61e98a40098c6b8980240b9dec9c100682cf80bba6c31c1c98125ec9829ef4006a76e07da9ef2619000c58d70317b60b390e2138751e247b4007e5c8788ec82a60a500121742e0381f8a6c323c48f6800fcb8dee1d9054c14a00242e73b24010dd3f14d0931f52c287960b2eb8c8021ba7e29a1263ea5850f2c084006b82dbae0b34430b07c9b0a00302e43c93d0140bb30c2a4ea00302e37bf3401e22e89812298d7d9054c1f4d16865e9862e16863b000598d6b781b800eecc6364e9200c5d3016bf432671d730592fc27490062e980b5fa19338eb9345800d305b2fc166d18fd398400485d0b4a2a22d18fd39864810019173ecc7600ea31afb11e11764d8236158fd398648100351744c06965c7f88c06c29bacd190e21387528a888a4c4a00172e7d98ecc69a1fe17d55c3905e6000b31ac5600672e899a94012466c0c7eb2502f08b426a54c3d314801318d7130048173be22212c4cbcd19087091c4b1c331a457059843848e258e1a0b22b002431ac572ad0034a28c6c91017f592202fe9a946c2800cd8d74430a00142e8980298b9de706807fcb8fe044366e08034167c05dd3618e0e4c092f64c14f7a00353b703ed4f7930c80062c6b818bdb059c87109c3a8f123da003f2e43c476415305280090ba1701c0fc536191e247b4007e5c6f70ec82a60a500121739d920086e9f8a68498fa96143cb05975c64010dd3f14d0931f52c287960420035c16dd7059a218583e4d8500181721e49e80a05d986152750018171bdf9a00f11744e221927e9e8a81d4165ee7dcc05303723d48f123da009d2e3f815458d7d9054c1f4d16865e9862e16863b000598d6b781b800eecc6364e9200c5d3016bf432671d730592fc27490062e980b5fa19338eb9345800d305b2fc166d18fd398400485d0b4a2a22d18fd39864810019173ecc7600ea31afb11e11764d8236158fd398648100351744e22212c4cbcd19087091c4b1c331a457059843848e258e1a0b22b002431ac572ad0034a28c6c91017f592202fe9a946c2800cd8d74430a00142e8980298b9de706807fd9a1927e9e8a81d4165ee7dcc05303723d48f123da009d6359fc0c5e5c7f,
    0xe879cf400021b9cf063414d054cab4c69b9059b80007762db1a7d21cd872527500191744cdaa3608d850064171fe221249d49f928582cc44082fdac5fc00327633c1552ad1b4c6c31b5288f0039d9ba1e73d000086e73c18d05341532ad447641532ad1b0cc9d248d8974d0182cdc8b38d0517a40062ec83831a55a36a8d82361401aec6be9246c4ba680c166e459c6828bd200317641b1a6270631b55053415200df2e89808c0b8fe02d1635dc82cdc0003bb16d8d3e90e6c39293a800c8ba266d51b046c2c442493a93f250b059888105fb58bf80064ec6782aa55a3698d8636a401b2cdd9054cab46c33274923625d34060b3722ce34145e90018bb20e0c69568daa3608d85006bb1afa491b12e9a03059b91671a0a2f4800c5d906c6989c18c6d5414d0548037cba2602306359fc08325c7f,
    0x108920647d91e647591c4fcd6c84490323ec8f323ac8e282c9f9a006b6358ac5d9,
    0x1c88a6a182c6915b672229a8608bc400326358ac5d9,
    0x7c1a1c681437329320bb209f83438d0286e591e4014009c6072db1a5feea9f83438d0286e65264176413f06871a050dcb23c80280138c0e5b634bfc01ccd8b77b2420f413ad4e293674d113214fce3f18fd93de4c0a87904c20f413ad4e293674d113214fce3f18fd53f46412870055981cef01f22c501b3f4401c26358add3e0d0e340a1b9949905d904fc1a1c6814372c8f200a004e30396d8d2ff754fc1a1c681437329320bb209f83438d0286e591e4014009c6072db1a5fe00e66c5bbc5ea010733420f413ad4e293674d113214fce3f18fd93de4c0a87904c20f413ad4e293674d113214fce3f18fd53f46412870055981cef01f22c501b3f442f5007418d62b,
    0x484400210e2e3888da66c4bccfc698b90623cb8eee3478d023029ee0327e8931a4bd916245698d28747aa49a41664123aca2f25b634bfdd53211000843d18f3a3af9d52f33f1a62e4188e163758d1e3408c0a7b80c9fa24c692f6458915a634a1d1ea92690599048d9a8bc96d8d2ff00dab62ddec9f07989d4a70c9b1a86718150e98d25f51793bc07c8b1406cfd1003398d62b74908800421c5c7111b4cd89799f8d31720c47971ddc68f1a046053dc064fd1263497b22c48ad31a50e8f5493482cc82475945e4b6c697fbaa6422001087a31e7475f3aa5e67e34c5c8311c2c6eb1a3c6811814f70193f4498d25ec8b122b4c6943a3d524d20b32091b351792db1a5fe01b56c5bbc5ea01d6337c1e627529c326c6a19c60543a63497d45e4ef01f22c501b3f442f5003718d62b,
    0x884bd52f170884bd52f145880064d5108b1000598d67f,
    0x703f54fd13de593d21c587061bd86e61b547a45e13029de03e80c9fa2005531ad1701c0fd53f44f790018b37a438b0e0c37b0dcc36a8f48bc26053bc07d0193f4498b002e18d68b,
    0x1e90c2a602ea9f486153010012362de697e8bbae19e44bc45d1001231acfee9e90c2a602ea9f486153010012362de697e8bba8b300299c37c89788ba28b3000c98d67f,
    0x4081200210d128fa8c92634bfce328938da26c4bccf3a3c98ea2754c081200210d128fa8c92634bfcf4a8958eba754bcce223838d8a0067b62d6e7eb1f947bca1e486718150682f405c2f73fc493f24dcfd70ba2c693fa62c981261a984a60af39884c253054c040064d5020480084344a3ea32498d2ff38ca24e3689b12f33ce8f263a89d53020480084344a3ea32498d2ff3d2a2563ae9d52f33888e0e3628019ed8b5b9fac7e51ef2879219c60541a62c981260a93f24dc82f0bdd0173fc4fd70ba2f393f80b798d67f,
    0x11097ea5f297aa5e2e91097aa5e28b3000c9c371097ea5f28b3000c98d67f,
    0x1c0fb93ed4fb13eb4fa974e07d89f5a7d48bd4003f755f03ee4fad3ea45ea001fb62f81f727da9f622f5000fd8d62b,
    0x72229a860b1a50f17d1d552ccca1aea9e445350c1634a1e2fa364a591941400e4d8b7ba08a7dcbaa79114d43058d2878be8eaa966650d754f2229a860b1a50f17d1b252c8ca0a00726c5bbd03d3ec40268d8be440d4fa9001231ac56f9c88a6a182c6943c5f47554b33286baa79114d43058d2878be8d9296465050039362dee8229f722f900509d57c88a6a182c6943c5f47554b33286baa79114d43058d2878be8d9296465050039362dde81e9f622f900509b17c881a9f522f9000c98d62b,
    0x32426b054b867042630528008d9a16688990b01083ad4e293674d113215316002eb374418505d4015b3d11e917850460019181ce68b722b505943c07d0193f25ce98b004118d68b,
    0x884c3614e84ca14970cbbd26e634bee222130d853a1328525c32ef49ba26e4c145e5004731afe18d22b000f173ed305,
    0x1048fc63ed8fa63e547e5c3e44cb0ec8008d8d67f45661d9,
    0x3e429b0ed3f25ce8a6a182c6915c0dad9d82f1000599be429b0ed3f25ce8a6a1822f10018d8d62b,
    0x1f20357ea6030414b1f73865e68ad31a5f6e1820a58fb9c32f3634bed162002eb57c8994002ac6b3f8045df96f784f901abf530ef000c60b0414b1f73865e68ad31a5f6e1820a58fb9c32f3634bed162002eb57c8994002ac6b3fc3bc01257e5bde1c9,
    0x683986412389a2f25b634bfdc332110008441690463f59f92e747aa63e3ce8eee43c90c63ae8eae38c8c0a5f70cbce2464c692f6458915a634a1e412366a2f25b634bfc035eccef64f9132c3b301f406cfc973801558d62b74d0730c82471345e4b6c697fb8664220010882d208c7eb3f25ce8f54c7c79d1ddc879218c75d1d5c7191814bee1979c48c98d25ec8b122b4c6943c8246cd45e4b6c697f806bd99de2f5009259be44cb0ecc07d01b3f25ce2f50018d8d62b,
    0x1f112cb1a616e1977b27c876515a0011b1ad1701f112cb1a616e1977a62c005066f90eca2b498b000c58d68b,
    0x4123fd70cc0128147d4d0a347591630298c00caccef79c96d8d30b3ad4e29367592091f8c7d31f2c4acf398247e31f4c7cb0e500105b90f01f4064fc9738038d8d68b808247fae198025028fa9a1468eb22c605318019599def392db1a61675a9c526cea62c010f668247e31f4c7cb12b3ce6091f8c7d31f2c39400416e43c07d0193f25ce98b003c58d68b,
    0x444164cf0a54264e19f901abf530c3367a0bc28af44ca00326359fe265005031ae166cec07c80d5fa98619b3905d145780048c6b3f98ecc69859d6a7149b3a98b003820b7f114d89958d30b7e4bdd316002eb722d309,
    0x1d098b467425ea2eaa2c5178801020ba1151179800485ceb7e4b9d8d28787861558325c33e88ae8bcd0c343cb2511a24683446838c8d12341800626072db867d130117861da17840080ccf370ce498865956405c338261d96458fd0018b33bc0122cc8700fcb1ae0711d098b467425ea2eaa2c5178801020ba1151179800485ceb7e4b9d8d287878615583263860090b86fd115d179a18687964a23448d0688d07191a24683000c4c0e5b70cfa26022f0c3b42f08010199e6e19c9310cb2ac80b86704c3b2c8b1fa0031667780245990f1c30081d8d703,
    0x3e130579c9fe1d9852a13284e603a80da03d7e4b9d8d22b8ca930d70cc0130d17b4004ac6bf84c15e727f876614a84ca13980ea03680f5f92e770cc0d8d22b00681740d30d,
    0x2212fd4be52f54bc5d2212f54bc516689940080e1bf9178c4ca00236359fe265,
    0x1048fc63e98f9516d3cf5f92e7634a1e1d6888247e31f4c7ca8b69e7afc973b1a50f1109136c07d01b3f25cec691580178b9ee01037e8489b603e80d9f92e76348ae1d60036173de1dd,
    0x7c45a515d634a2e03e22d28aea62c0031635a2d2f9,
    0xec3a64e0d3604c0a8364f44c045e14579faa40d4fa93c74c0a83004031afb0e993834d8164f44c045e14579faa40d4fa93c7400d4c6b418032cc0e83]) (by decide +kernel) suffix98

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem suffix62 : safe (starts.drop 62) :=
  attach (ns := [0x7c45d517145b4d863468d028bc96d8d3f117545c516d84c991e645800b65cff3759a321c226a50008d9a0012102006891a1464731a5f67ed1f8c7913ce56e7591d4c756a51c93523f4fd731a4f68bd223c8b6a0bd0a31b546c343ac2f145e60012102006891a1464731a5f67ed1f8c7913ce56e7591d4c756a51c93523f4fd731a4f682f45e4568bd223c8baa2e28b6c28c6d51b0d0eb006fdb8566eb3478428a7088b44d940bc200142e3fc04325259484004af3b85c5e721c2200152e2d804218d6ff0267173bd93b20a583e9a3d21cd87261c584ca03a80ca06e003533703ef4fb98bcc212893444c8517d50d643190428bcda0b430369cc310921ac86300171a8ee00f66e3780520b8ced109064b244c8131fa84944c30eac07501900218b9fef39ec82a60a58b6800645ce7019531afb20a583e9a3e22e28b69b0c2ff0bcd0370016d98ced10038845ee17685dd956920545e4d1a340a2f25b004eb1ae2068c991a8af447880c5fa57cb11acb1a62f194476afab000898d76865e986200242e37802e5e76f74578023317b881a32646c47880c5fa57cb11acb1a62f194476afab000898d76865e986200242e37802e5e76f70085c5ecfe015f6e3fa2da03012e7f8123cb916e9f117545c516d3618d1a340a2f25b634fc45d517145b61326479916002d973fcdd668c87089a940023668004840801a24685191cc697d9fb47e31e44f395b9d647531d5a94724d48fd3f5cc693da2f488f22da82f428c6d51b0d0eb0bc51798004840801a24685191cc697d9fb47e31e44f395b9d647531d5a94724d48fd3f5cc693da0bd17915a2f488f22ea8b8a2db0a31b546c343ac01bf6e159bacd1e10a29c222d136502f080050b8ff010c94965210012bcee17179c870880054b8b60108635bfc099c5cef74fc8b3632a78a05d18a780044ec67688048051f93ce9e72e74305035634a1e2f3b236d79cb9d0c140d58d287002ebf4024028fc9e74f3973a18281ac5e7646daf3973a18281a8011df90e00da635a1c03fc5cef3604054c5c8b0486b376414b07d347a439b0e4c38b099407501940dc006a66e07de9f73179842512688990a2faa1ac8632085179b4168606d398621243590c6002e351dc01ecdc6f00a41719da2120c9648990263f509289861d580ea0320043173fde73d9054c14b16d000c8b9cee9f9168c59a2f4c0dc93745e7f22d18b345e981b926e00273f7e45a31668bd303745e7f22d18b345e981b80080fc870057b321c03265c8b0273b1afb20a583e9a3e22e28b69b0c2ff0bcd0370016d98ced10038845ee17685dd956920545e4d1a340a2f25b004eb1ae2068c991a8af447880c5fa57cb11acb1a62f194476afab000898d76865e986200242e37802e5e76f74578023317b881a32646c47880c5fa57cb11acb1a62f194476afab000898d76865e986200242e37802e5e76f70085c5ecfe015f6e3fa2da03012e7fba7e459b1953c502e8c53c00227633b44024028fc9e74f3973a18281ab1a50f179d91b6bce5ce860a06ac694380175fa0120147e4f3a79cb9d0c140d62f3b236d79cb9d0c140d4008efc87006d31ad0e01fe2e779b0202a666fc8b462cd17a606e49ba2f3f9168c59a2f4c0dc93700139fbf22d18b345e981ba2f3f9168c59a2f4c0dc00407e43802bd990e0193635a2c12205c8b,
    0x40235979ce03694da13848e628085f95002db741e06e64b463d629e3878e124019e2011ac8005cba0ef398087751ed8a78e1e3849006788087745a281b603a80c8009c5d07006a37441a95067414d16d45eac6981bce620d4a833a0a68b6a2f5002731ae0600e62e7380a458d7d897cc14d14f1c3c7091c1a005c2e43be40235979ce03694da13848e628085f95002db741e06e7ce8830a0ba82ca0aac9e0f39819c24f1f870900059dbc1e7303388a2d9001d3519cdd50066973bce0d00a21721c043acd68c7ac53c70f1c248033c402359000b9741de73010eea3db14f1c3c709200cf1010ee8b45036c07501900138ba0e00d46e88352a0ce829a2da8bd58d30379cc41a95067414d16d45ea004e635c0c01cc5ce77ca05f181b8e0d4be9c3d206e4be80048dd40be298343cb0371c1a6c080169991600ff2e4380ee98d7d897cc14d14f1c3c7091c1af9d10614175059415593c1e73033849e3f0e12000b3b783ce60671145b2003a6a339baa00cd2e779c1a014466a05f181b8e0d4be9c3d206e4be80048dd40be298343cb0371c1a6c080169991600ff635a1c05ce5c87,
    0x1f8984a4fa2f50b44fab31a5070940ba200142e7ba0bc82340420fcd17d4d123418c76634c4cebd17f58d27b7cfc8be629d634c0c00745d17007dbd1bde73f868298f282f208c2fb0bd42f6801a8b9e66d51b0c6d09bacd1d10594154d4a0018b3440da53464c8d17985e1375a13568a05e1398a0217e55b288ed45e635280060cd13004c31ae06f39881b4a68c991a2f30bc26eb426af398180205aa81784e628085f956ca23b51798d4a00183344de7303005731ae0602ae2e77b240206e3888e0e49f8fd23dea22011aec6b200252e83be7a0bc28233c683ae4eb53ac5a3b05d9000b3318c00e2cd008d7635900129744c01fa5c6f79cc00e2117b4fc63ed8d123408eee79cc443ca84949230214064004e2e8bc678947649143c4da181b8e22383800d25c5b634e482a45a20011973fdd2011e93838e1d00191721e22883e45d9424a491810a032002d1741df3d05e14119e3a20aa8229fa47e31e84f39ec82a4002c5cf368ec1764002ccc63006933789246405810a032001f9744c02f05c6b0227b77a24ea2f0a355063414d05480170b9ce06c6635c2105988493053448d0232498d390dd582a400465cff74fc8b353097d598d27b7cc86eac15270e800c4ba0e00a37243be42105988493053448d0232498d390dd582a400465cff4a18017aedf9166a612fab31a4f6f990dd582a4e1d00189741d2860058b921d275019d971fe533f8984a4fa2f50b44fab31a5070940ba200142e7ba0bc82340420fcd17d4d123418c76634c4cebd17f58d27b7cfc8be629d634c0c00745d17007dbd1bde73f868298f282f208c2fb0bd42f6801a8b9e66d51b0c6d09bacd1d10594154d4a0018b3440da53464c8d17985e1375a13568a05e1398a0217e55b288ed45e635280060cd13004c31ae06f39881b4a68c991a2f30bc26eb426af398180205aa81784e628085f956ca23b51798d4a00183344de7303005731ae0602ae2e77ca67a20c282ea0b282ab24224f293a9c24f1f870900059da1127949d40048d4673754017a5cef383402685c7f039cb340206e3888e0e49f8fd23dea22011aec6b200252e83be7a0bc28233c683ae4eb53ac5a3b05d9000b3318c00e2cd008d7635900129744c01fa5c6f79cc00e2117b4fc63ed8d123408eee79cc443ca84949230214064004e2e8bc678947649143c4da181b8e22383800d25c5b634e482a45a20011973fdd2011e93838e1d00191721e22883e45d9424a491810a032002d1741df3d05e14119e3a20aa8229fa47e31e84f39ec82a4002c5cf368ec1764002ccc63006933789246405810a032001f9744c02f05c6b0227b77a24ea2f0a355063414d05480170b9cf299a05fd17e606e4789c3d206e47880048dd40bfa2fcc0dce1e903700059b9060070664180454b8fe080a635c2105988493053448d0232498d390dd582a400465cff74fc8b353097d598d27b7cc86eac15270e800c4ba0e00a37243be42105988493053448d0232498d390dd582a400465cff4a18017aedf9166a612fab31a4f6f990dd582a4e1d00189741d2860058b921d27594cf4418505d4165055648449e52753849e3f0e12000b3b4224f293a80091a8ce6ea802f4b9de706804d19a817f45f981b91e270f481b91e2001237502fe8bf3037387a40dc00166e41801c1990601156359fc0ba25c7f,
    0x140bc2777404afccbce744042fca8b4400316e85c0dcc9083f34f413ad45f536193064be91aa84884be4d82447800650540bba7314c4b01d4044f39a05dd398a13900183742c01565cf76cb46464d4983e8f2a79cda32326a4c1f474f00101bad191935245de81b400805d0b0084171edf3d206e3698d4a4c092fa3b08e9e3ae4eee00433cee817664424164e62001f375a31ea8033c7e1a0a63ca0bcf172619963591a63e8007ec6b7fa1b2777427a00ca79dfa23d28ae8bfc2f11cc509c80171ba1601922e73816098d7d897c9b046d2c1f4d180d813b08e9e3ae5f560026b1acdef39ec4be4d8236960fa68f44c061d287761d9875603a80ca0417d58010cc6b35803d5ba817545d14c1a1e58ca05d517453068338007cd5d897c8005999df0368038cba1682c80ba8b90f0140bc2777404afccbce744042fca8b4400316e85c0dd010817d5e730817d4002edd081798002e5d0b923606e3834d8100629721c0336cd083f34f413ad45f536193064be91aa84884be4d82447800650540bba7314c4b01d4044f39a05dd398a13900183742c01565cf76cb46464d4983e8f2a79cda32326a4c1f474f00101bad191935245de81b400805d0b0084171edf3d206e3698d4a4c092fa3b08e9e3ae4eee00433cee817664424164e62001f375a31ea8033c7e1a0a63ca0bcf172619963591a63e8007ec6b7fa1b2777427a00ca79dfa23d28ae8bfc2f11cc509c80171ba1601922e73c0502f48b432671914c6984490b24080094b9f705933b45893f58d2fb0015973bd2fa70f481b92fa001237502f48b432671914c6984490b24080094b9f705933b45893f58d2fb0015973bdc3d206e000b3722c027acc8b01579721c10b6c6bec4be4d8236960fa68c06c09d8474f1d72fab001358d66f79cf625f26c11b4b07d347a26030e943bb0ecc3ab01d4065020beac00866359ac01eadd40baa2e8a60d0f2c6502ea8ba2983419c003e6aec4be4002cccef81b401c65d0b416602102fabce6102fa8005dba102f30005cba17246c0dc7069b0200c566a05e916864ce32298d30892164810012973ee0b26768b127eb1a5f6002b2e77a5f4e1e903725f400246ea05e916864ce32298d30892164810012973ee0b26768b127eb1a5f6002b2e77b87a40dc00166e45804f5991602af635a1c0d4c5c87,
    0xec82a5fe26cec82a4002c5ce779cf6415200162e79b4784374002a5c6364f086ea1a28d5418d0534152005b2e89b1a7d21dd411632a4c350dd41460b25b634f6415200162e87c2648b660a941364424a2927a002dc16cdef39ec82a4002c5cf336199321c4270e9bab054c884945447623c26c14c3cf39ec4784d8200123345e6250049973ecc76009331afb11e1829a0a900191744c06685c7f888620bb2ad1914c69884b1200172e81c1662130d4c140048c6b37bce6212c48005cba2e6d53244258d9624004a5cef383511e00c833764152ff13676415200162e73bce7b20a9000b173cda3c21ba00152e31b27843750d146aa0c6829a0a9002d9744e22212c6cb1303723c4e1e903723c400246e884b1b2c4c0dce1e903700059b906007366418046cb8fe02b2635fa43ba822c654986a1ba828c164b6c69ec82a4002c5d0f84c916cc152826c88494524f4005b82d9bde73d905480058b9e66c332643884e1d37560a9910928a88ec4784d829879e73d88f09b040024668bcc4a00932e7d98ec0126635f623c3053415200322e89c443105d9568c8a634c42589000b9740e0b310986a60a00246359bde73109624002e5d1736a992212c6cb1200252e779c1a018266884b1b2c4c0dc8f1387a40dc8f100091ba212c6cb13037387a40dc00166e41801cd9906011b6359fc0c325c7f,
    0x1008d6606e64808bd6269877603a7f88eee70e07ea9fa27e69c3c7091cc4005b6ed9314cb3b288a35517ac075013001a4ba0f059ec4be4e0e46aa1dd80ea02a83e9a301b4a709260497d260a004d2e3bc167b12f938385de81b45a281b400b85d0700b6395a2582c851bad17945b517ab1a606d968960b2146eb45e516d45eb1b5001a98d70300859739c0844c6bc06d29b42707345a31a606d968c82800598d7037d5800e2c6b3bc166d1911634c0db2d1911000b31ae06fab31a4de009572b46445909634c0db2d19116425905001931ae06009b2e839d6202572e43be40235981b9f341d7a75c9d6a758800fcb90e008e66808bd6269877603a7f88eee70e07ea9fa27e69c3c7091cc4005b6ed9314cb3b288a35517ac075013001a4ba0f059ec4be4e0e46aa1dd80ea02a83e9a301b4a709260497d260a004d2e3bc167b12f938385de81b45a281b400b85d0700b6395a2582c851bad17945b517ab1a606d968960b2146eb45e516d45eb1b5001a98d70300859739df2082f5476d202c7f31fac165ef037260497d260a009d2e43813a58d780da53684e0e68b4634c0db2d1905000b31ae06fab001c58d67782cda3222c6981b65a32220016635c0df566349bc012ae568c88b212c6981b65a3222c84b20a0032635c0c01365d073ac5f341d7a75c9d6a758800fd9a082f5476d202c7f31fac165ef037260497d260a009d635a1c06f65c87]) (by decide +kernel) suffix68

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem suffix56 : safe (starts.drop 56) :=
  attach (ns := [0x8047751d917985e983e92fd49c4dd670cc023ba8ec9a94003266e447645d13f28fae6349edc3911d91744fca3eb90d6002731acf6777387a43b309938660719e90ecc2651c5000c9c3703004d973fdd2e1a0a6d31b046ce9c6ce19f487665e636a80064cd44bca2f30bd200302e79a5fa9388044cb8b602e3635e83ad51aa831993c0d859875271642990d00271719e47d70cf61d327069b0297d1865238801718d7038cd075aa35506332781b0b30ea4e2c85321a004e2e33c8fb1c500315c37d874c9c1a6c0a5f461948e31c5001a98d70301619743dc33008f4a3c286b21a486ca19ae1943c04023d28f0a1ac86921b286680171c368749b52c28cc06d29b3a8f723c4e19b4642606e4be40064cc6770cc023ca8f0800919a1123ec8f323ac8e200412e87a46c015b8a8a3214c868c042f30bd261948e2c6981c645190a643460217985e930ca4718e2800f2c6b81b867e225989540048cd0f00be1739c0866c6ba05d18ed8eb13894d0d3205f2817b5f5643058d28384b11f2c6b2c7a800c4b9f6c69e443058d28389a800745d170085391be32817463b63ac4e253434c813d3800d0fd40bdafab2182c6941c2588f9635963d400625cfb634f22182c6941c4d4003a2e8b9e9c011872379e6a035f2e3bc24023ba8ec8bcc2f4c1f497ea4e26eb3866011dd4764d4a0019337223b22e89f947d731a4f6e1c88ec8ba27e51f5c86b001398d67b3bb9c3d21d984c9c33038cf487661328e280064e1b818026cb9fee970d053698d823674e3670cfa43b32f31b54003266a25e517985e90018173cd2fd49c402265c5b0171b1af41d6a8d5418cc9e06c2cc3a938b214c8680138b8cf23eb867b0e993834d814be8c3291c400b8c6b81c6683ad51aa831993c0d859875271642990d00271719e47d8e28018ae1bec3a64e0d36052fa30ca4718e2800d4c6b8180b0cba1f0940ba31db1d627129a1a640be703f050c643058d340ba2c6300088b907090c942650594064cd0020973ed8d30c942650594064fd00209745c02bae46f8ca05d18ed8eb13894d0d3204f4e00343f703f050c643058d340ba2c6300088b907090c942650594064cd0020973ed8d30c942650594064fd00209745cf4e00b5b91bcf350202971dc15cae1b8047a51e143590d243650cd70ca1e02011e947850d643490d9433400b8e1b43a4da96146603694d9d47b91e270cda321303725f200326633b866011e547840048cd0891f647991d647100209743d23600adc545190a643460217985e930ca471634c0e3228c85321a3010bcc2f49865238c7140079635c0dc33f112cc4aa00246687805f0b9cf09c0fbd4a2a23a05d53f08fae7cb9280c8ea6834a0319500135e8b6c69a05ed000a1745cf4e70864a13280c9fa00332e7da3dc016586821d627129a1a640be588f96359634c5c6010023b91be32087589c4a68699027a70013dfac47cb1acb1a62e3009e9c005572379e6a01a72e73a5e203802e3b81f758d740ba31db1d627129a1a640be740baa7e11f5cf97250191d4d06940632a0026bd16de2817b45a100111739d0c1634d02ee8baa2e8b18c003e2e41b1a6817b45a1634da197a61880090b90600752e8bc2502e8c99a61947cb1acb1a62e00622e7d80a81c8df1940ba31db1d627129a1a6409e9c00687ee81754fc23eb9f2e4a0323a9a0d280c654004d7a2dbc502f68b4200222e73a182c69a05dd17545d16318007c5c83634d02f68b42c69b432f4c3100121720c00ea5d1784a05d19334c328f96359634c5c00c45cfb3d38055ce46f3cd40d165c77,
    0x603694e1290385f217a909280c5fa5875a06e64a05d98618fb93cb4ea14249f3c219a8030008dea08480821a2d169190cc697d9fb47df1d74c831c446eb0c042f725150651b052c922cc8d54a66d18fd000b171de40a80ea02e83e9a341d7a75c98ecc69a2211175a0a600181742d28a49b801585c7b7ce880b612c4c2b2c4c9fac7ac6d51b346e2c697fc058985658993f58f58daa3668dc62f2003bb1adff16c804ce0a0e01732e7bbe648d962d9646990280ea02e83e90ce7cf017d85de81b400645cf70069971bc0a20f3be8830a0bb1790be42f521250a4be74418505d8bc85f217a85f53bb800d2f3bb463d4e620012373dc027c5ce7039631afc10cd1774e22383916e459917168c88b722cc8bea2e2f19214684da1494a2a0ca00269744c016ccc6394cf8219a2ee9c4470722dc8b322e32993180201ab222dc8b322fa8b8bc64851a136852528a8328009a5d1394c98c0198cc63016f1722db301b4a709481c2f90bd48494062fd2c3ad037367c45e517145b4e1e68f417da18687361c98714009c5cef3604018a5c8b00c133502ecc30c7dc9e5a750a124f9e10cd40180046f504240410d168b48c86634becfda3ef8eba6418e22375860217b928a8328d82964916646aa53368c7e80058b8ef205407501741f4d1a0ebd3ae4c76634d11088bad053000c0ba1694524dc00ac2e3dbe74405b096261596264fd63d636a8d9a371634bfe02c4c2b2c4c9fac7ac6d51b346e3179001dd8d6ff8b640267050700b9973ddf3246cb16cb234c81407501741f48673e780bec2ef40da00322e7b8034cb8de051079df4418505d8bc85f217a90928525f3a20c282ec5e42f90bd42fa9ddc006979dda31ea73100091b9ee013e2e73b640240a8fcb843105d3f44d1532262f23a98e1e641990279cbae121882e9fa268a99131791d4c70f320cc814074009579dbae18600b7b71edf3a2072802a2cd299c87069baa93722cc003f7ee881ca00b299c87069baa937000c5f8fe0083763fa2e2014979df440e5005459a53390e0d375526e4598007efde1915852a13284d4007eec7f45c4020a5ce740d408c25c8b05dbb1afc10cd1774e22383916e459917168c88b722cc8bea2e2f19214684da1494a2a0ca00269744c016ccc6394cf8219a2ee9c4470722dc8b322e32993180201ab222dc8b322fa8b8bc64851a136852528a8328009a5d1394c98c0198cc636cf88bca2e28b69c3cd1e82fb430d0e6c3930e280138b9de6c0803159a0120547e5c21882e9fa268a99131791d4c70f320cc813ce5d7090c4174fd13454c898bc8ea63879906640a03a004abcedd70c3005bdb8f6f9d1039401516694ce43834dd549b9166001fbf7440e500594ce43834dd549b80062fc7f0041bb1fd17100a4bcefa2072802a2cd299c87069baa93722cc003f7ef0c8ac295099426a003f763fa2e201052e73a06a0461635a2c10985c8b,
    0x7e1a0a63cb18c6eb34643844d4a0011b37a0bec2f11bacd190e1130c80046c6b7f80210b9dec9d9052c1f4d1e10a2c0dc002466c06d29b43052b18c003f2e33c076415305280090b9eed9d106168844a14002ccc67002a971bde73d9054c14a00242e73b45a31fa84944c30eac0750193ce5ce00722e7f80a198d7d9052c1f4d10c3684d153224eba3aba1c5179a5330c3684d153224eba3aba1c594c8ac00e6e42b81b80236cc6768f03844d8568a05d94a19fb2001831acef299f88bca2e28b6c26470880135aa817652867ec80060c6b3b80534b9fe68298f202fc2e45ba7e1a0a63cb18c6eb34643844d4a0011b37a0bec2f11bacd190e1130c80046c6b7f80210b9dee9f9166c654f1f117945c516d84c9f21124cc92ac8b000cd8d6b78a78015eec6768fc17a5a288ed629e001131ae88ed400285cff004a173bcd8100e49722c063acdd9052c1f4d1e10a2c0dc002466c06d29b43052b18c003f2e33c076415305280090b9eed9d106168844a14002ccc67002a971bde73d9054c14a00242e73b45a31fa84944c30eac0750193ce5ce00722e7fba7c44aac6985c0dc9374041206e49b8004afd08d1f112ab1a616945482200482e77801e9990e012a2e4580f698d7d9052c1f4d10c3684d153224eba3aba1c5179a5330c3684d153224eba3aba1c594c8ac00e6e42b81b80236cc6768f03844d8568a05d94a19fb2001831acef299f88bca2e28b6c26470880135aa817652867ec80060c6b3b80534b9fe68298f2e9f9166c654f1f117945c516d84c9f21124cc92ac8b000cd8d6b78a78015eec6768fc17a5a288ed629e001131ae88ed400285cff004a173bcd8100e4b37c44aac6985c0dc9374041206e49b8004afd08d1f112ab1a616945482200482e77801e9990e012a635a2c0c6e5c8b,
    0x190e1d361a533e08209c2470e800c9d8568494062fd2c3ad037325a223ac814074ff13ce6189468bf26d11b0d299358015dbad111d640a12d111d640a03a00193cedd600852e7ba124f9e10cd40180046f568c7ea00d200cb5d01d405d07d347624da6d5405d07d1b046c2a2cd01d08eea0ad017000c8ba2690280350b8f6f9d1016c2646405a3b20a9829606d990a61e002731adfee9f9168c59a00242e3f803820a2601202e7bca67a0be50170bdd07d219cf9e226143190cd0018973dc01505c6f01c4bcefa20ab019213582a40046d4ff17aa533d105580c909ac15200236a7fca645600787615a1250a4be78219a6c28bf47e30b44e940bd200142e3fc045263d98e4004ac6b89ca67c44c2863219a00312e3780501e77f117945d516d85190cd84c90cd375a0ca82a80126dcf701a71739c119ac6b841f9a7a09d6a2fa9a0501687bc9dda7308b4268b1a04005c2e2db1a6817c45a17f85f5579cda1ef27769cc2619001018d713369401805cff387516694cc0206e3888e0e45980082fd083f34f413ad45f5340a02d0f793bb4e611684d16340800b85c5b634d02f88b42ff0beaaf39b43de4eed3984c32002031ae266d280300b9fe70eca66010371c44707000cdf8fe0234763fa2ea04ab2e45b6643874d8694cf820827091c3a00327615a125018bf4b0eb40dcd9e90e6c3932ad4a67d21c9933800490c6364a21d6861a1cd87261c50026173bc01f65c8b00f7b35a223ac814074ff13ce6189468bf26d11b0d299358015dbad111d640a12d111d640a03a00193cedd600852e7ba124f9e10cd40180046f568c7ea00d200cb5d01d405d07d347624da6d5405d07d1b046c2a2cd01d08eea0ad017000c8ba2690280350b8f6f9d1016c2646405a3b20a9829606d990a61e002731adfee9f9168c59a00242e3f803820a2601202e7bca67a0be50170bdd07d219cf9e226143190cd0018973dc01505c6f01c4bcefa20ab019213582a40046d4ff17aa533d105580c909ac15200236a7fca645600787615a1250a4be78219a6c28bf47e30b44e940bd200142e3fc045263d98e4004ac6b89ca67c44c2863219a00312e3780501e77f117945d516d85190cd84c90cd375a0ca82a80126dcf701a71739db3d21cd87261c5178606e3834d8149ba533e90e6c3930e28bc30371c1a6c0a4dc007886f487361c987145e181b8e0d3606533e90e6c3930e28bc30371c1a6c0801aa190e01036643808ecb9160b32635c20fcd3d04eb517d4d0280b43de4eed39845a13458d02002e1716d8d340be22d0bfc2faabce6d0f793bb4e6130c80080c6b899b4a00c02e7f9c3a8b34a66010371c4470722cc00417e841f9a7a09d6a2fa9a0501687bc9dda7308b4268b1a04005c2e2db1a6817c45a17f85f5579cda1ef27769cc2619001018d713369401805cff38765330081b8e2238380066fc7f011a3b1fd1756cf487361c9956a533e90e4c99c00248631b2510eb430d0e6c3930e280130b9de00fb66f487361c987145e181b8e0d360526e94cfa439b0e4c38a2f0c0dc7069b02937001e21bd21cd87261c5178606e3834d8194cfa439b0e4c38a2f0c0dc7069b02006a86438040d990e023b635a2c10525c8b,
    0x7a40dcc9143f64f4d3b0655a45e58d38259184c51790018973ed09270a20ca9568da63608d853525092003435450fd93d34ec19569179634e0964613145e400625cfb70a20ca9568da63608d85352400b4d47b0099971ede2212c8a2f273144a2c698bb644259145e4e6289466260027b1ae2f0c30038de77109645179398a251634c5db2212c8a2f273144a33130013d8d71779cc21bad065415400326e7b804d8b9ce04fc635c023fa8fcb1a4f6e1008fea3f286b000c98d67b433401525c8b6cf481b9b3e22ea8b8a2da70f34646404e218518daa9644d8696451793524010a5cef360401f85c8b009e33450fd93d34ec19569179634e0964613145e400625cfb4249c28832a55a3698d823614d49424800d0d5143f64f4d3b0655a45e58d38259184c51790018973edc28832a55a3698d823614d49002d351ec02665c7b78884b228bc9cc5128b1a62ed9109645179398a2519898009ec6b8bc30c00e379dc4259145e4e6289458d3176c884b228bc9cc5128cc4c004f635c5de73086eb4195055000c9b9ee01362e73b64405fd369993d05fe861a1cd87261c50027173bd26e8bcc1206e49b8004afd1017f4da664f1018c3ad0c3439b0e4c38a005b2e779c1a00b8664380740b91606f6635c023fa8fcb1a4f6e1008fea3f286b000c98d67b4335b3e22ea8b8a2da70f34646404e218518daa9644d8696451793524010a5cef360401f8cd1017f4da664f417fa18687361c98714009c5cef49ba2f30481b926e0012bf4405fd369993c40630eb430d0e6c3930e28016cb9de706802e1990e01d0635a2c077a5c8b,
    0xc8708997d299c870880054b8b6c9089214002e5cef648247fb1fca2db1951c447071c22006b2e45b1a721c2261946b2c6985bce721c2261946b2f39858011d8d70b829993a48028b6a125130c3ab01d4064f3973801fd8d7d103940d640145b4007e5c8b00eb173fdd321c2265f4a6721c2200152e2db1a721c2261946b2c6985bce721c2261946b2f39858011d8d70b0061173fd9211242b1a5fe002d2e77ba7e41f470f1c2471080100b916021966e9200a2da84944c30eac0750193ce5cf14f3a502e88b43299f889558d30f00164321e0ca383a1358a79a3246ca7071c2314f000fd8d740ba22d0ca67e2255634c3c00590c878328e0e84d5a3246ca7071c220031635bfc020e5cff01219722c05f4c6b8247fb1fca2db1951c447071c22e9f907d1c3c7091c42004066a05d11686533f112ab1a61e002c8643c194707426b14f34648d94e0e384629e001fb1ae817445a194cfc44aac6987800b2190f0651c1d09ab4648d94e0e38440062c6b7f8041cb9fe0243635a2c066c5c8b]) (by decide +kernel) suffix62

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem suffix50 : safe (starts.drop 50) :=
  attach (ns := [0x3d21e1877593b20c1176400485c638fba3b6634c123e98f94004a5d0370cd893f58f5921a476968a5330893c80058b8c71db3866c49fac7ac90d23b4b452998449e4002c5c6370cc1c01505d07634c123f18fa63e500199740c03b2cd048fc63ed8fa63e50020973cda301b4a6ccc26310923dc8ef1864c69858beb010c3f445f93458d0294c9fe02817f400285cb730c98d3073ac4e2536645f14a1927e49e402365c6f70d87a49e8a7a0a355134c075015001a4b9eed9003ab4e2117b517e4559179410a533003ab4e2117b517e455917994c9dc00e6d477417402365c8b8c861e8a717223d01f1134800598d71394ce494cc444e30f2c0847d74914004e823580210b8ef0a3427509ac262e1981805e4b9ce054d635f61d327068bb294324fc93ca46a79742761d327068bb294324fc93ca46a797001e20bb0e9938345d94a1927e49e52350035371bd9304c3b0989fb27a69b426a4a58493f48248f723c42f90bc42f2beac81a8039d8d67f94cf61d327068bb294324fc93ca46a79742761d327068bb294324fc93ca46a797001e20bb0e9938345d94a1927e49e52350035371be5327f00d9b36098761313f64f4d3684d494b0927e90491ee47885f217885e57d5903594c9fc01fac6b3f816c0b8f6f9048fa63e583e9a2086ccc26310923dc8ef1864c69858beb0192621965613582a629e30c98d30736645f14a1927e49e4016e5c6f70c9310cb2b09ac1527a69e928d544d301d405400932e7bb66838d915645e504294ce838d915645e6532770023b51dd05d00619722e32187a29c5c88f407c44d20016635c4e5339253311138c3cb0211f5d2450013a08d600842e3bc28d09d426b0988058cb9ce0499635ec3cb4eb63a7a1341d7275a8008da8cec98261d84c4fd93d34da147b91e217c85e21795f5640d4015ec6b3fca6761e5a75b1d3d09a0eb93ad40046d46794c9fc0128cd8261d84c4fd93d34da147b91e217c85e21795f5640d65327f0062b1acfe03022e3dbe76415b054c0db0ef43950f0c6686415b3c21826a50008d9a0ef9048fc63ed8f963b53434009e5c87634bfc01e315624718f952c28cd0c82b6784304d4a0011b341df2091f8c7db1f2c76a6868013cb90e00db8a7f804d98d6ff01659740c1616e1bf487861dd64ec83045d900121718e3ee8ed9c33624fd63d648691da5a294cc224f200162e31c76ce19b127eb1eb24348ed2d14a6611279000b1718dc330700541741c02eecd048fc63ed0012973cda3e22a28a6ca66107e69e8310924f26891a04005d862d802bcb8f6f90101cbf5ac8ec3bd0e543c319718f98fa9f2d109163ea5a694c99e47d8fc400c85c8770cbfc018f150101cbf5ac8ec3bd0e543c319718f98fa9f2d109163ea5a694c99e47d8fc400c85c870058c53fc026ee1b7f80a88ba060617635c023b31349864c6985c043250994064fd4174fd14379fa617458d28b4a1927e49e401725c6f872a32d18f546aa0397eb61ca0027434023b31349864c6985c043250994064fd4174fd14379fa617458d28b4a1927e49e401725c6f8cb463d51aa80e5fad0020433dc032ae4f7878406da5d03,
    0x8047d51e94b0a32011f547a5236001945502f68bd296143cb0154642247591c602a0019c5502f68bd296143cb190891d64710012c53ac011aeceb00a79739dc33d119d000088a73800e8ba1ec69d879c9e6a796b2502ecbf3d109000c18d68b8cd879c9e6a796a5f4643465a3242e1987800b0b9f68b0802c58d7b0f393cd4f2d64a05d97e780044c6b45c65a3242e1987800b18d6fb458401d65cfb458405045c7784d879c9e6a796c6609876591941606e4be526d002db3603694da136763304c3b2c8ca0a00316677a4da009a2e77a4dae19864a13282ca0327e80104b9e6803007d5aa011f547a52c28c8047d51e948d800651540bda2f4a5850f2c055190891d647180a800671540bda2f4a5850f2c642247591c4004b14eb0046bb3ac029e5ce770cf446740002229ce003a2e87c2703f14fb94a2a23c21b28bd22bc8b0c16506005586d879c9e6a796a5f519624fd91c627247b51610026b1adf68f6a2c200d72e73a5e201ae2e3b810dd8d7b0f393cd4f2d64a05d97e7a212001831ad1719b0f393cd4f2d4be8c868cb46485c330f0016173ed1610058b1af61e7279a9e5ac940bb2fcf000898d68b8cb46485c330f001631adf68b0803acb9f68b0c26c3ce4f353cb63304c3b2c8ca0b03725f29368016d9b01b4a6d09b3b198261d96465050018b33bd26d004d173bd26d70cc32509941650193f400825cf300f3b5703f14fb94a2a23c21b28bd22bc8b0c16506005586d879c9e6a796a5f519624fd91c627247b51610026b1adf68f6a2c200d72e73a5e201ae6359dc0cbe5c77,
    0x7c448319a0ebd000ab940c5ea168a0b340bda2f480088b8cf07d34784364e124788f7a74f086cb44043bb0370009198ce777001c5cad1235375a13582a603680a800b85d0382cfa40dc8f523c400322e45c6740bd49614642247591c4004b1541e9c8d543ba00307281c166021dd478800485c6784d60a900959739c060ac6b881d7a6d29a32646c0dc74c9b02c9e903723d48f1000c98d67f88881d7a6d29a32646c0dc74c9b028bd001e59bd206e47a91e245e80080c6b3f80734b8eee198047751d98774cbe986636e89ca21268b868c80054b8ef059b489ca212410800645c5b008c31aec48e296131a5f719c23fd8dc62e5873602a7ed98d27770cc2d28a30ca471634bec018f15624714b0a33847fb1b8c5cb0e6c054fdb31a4eee1985a51461948e200b18a7d803f98d6fb01231743e12011dd47661dd32fa6198dba0b25b63d627288498d3624714b098d2fb8cb1238a585139000c58d6fb004c9743e12d19198848c7682cc3250994161860019b721d8d30c942650594064fd00209742cd9d80b1120b1a6166cec99d09a0ebd3ae40046ec674a28014505b864a13282ca0327ec30c94500175b90e02592e3bb866817b45e94b098d2fb8ca05ed17a52c289c8007cc6b7dc24431a5f71980da53684d9d478a0397eb400b70d144788c9289a93050020b1adf601022e3b8077cb9e605f56af086c9c248f11ef4e9e10d96880877606e00123319ceee0038b95a246a6eb426b054c06d01500170ba07059f481b91ea478800645c8b8ce817a92c28c8448eb238800962a83d391aa87740060e50382cc043ba8f100090b8cf09ac152012b2e73b86629310cc3b30ccc2ae14235506332502ec80050b8cf23e801b9c370382cc01f7400162e45c06d0153f6c014d2e87c25a3233267424224ea001682b446a511d00123319dc3368c80a35288e8bb42fa80138ba067e29e7305945c67a23d30e543cb0f0c39b015467a260293a9f7501522f4004e82f447a61ca87961e1873633d130149d4fba0019413ac0154eceb80e4034a5ce7476514d019d971dc0fccc6b881d7a7189a32646c8846cf1b0c6d49b4a6c0b27a40dc8f523c400326359fe222075e9c6268c991b2211b3c6c31b526d29b028bd0028d9bd206e47a91e245e80080c6b3fc25a323310918ed059864a13282c30c00336e43b1a619284ca0b280c9fa00412e859b3b0162241634c2cd9d933a1341d7a75c8008dd8ce9450028a0b70c942650594064fd861928a002eb721dc3310c697dc6603694da136751e280e5fad002dc34511e2324a26a4c140082c6b7d80408b9e6038a6ab464664ce848449d4002d05688d4a23a00246633b866d190146a511d17685f500271740cfc53ce60b28b8cf447a61ca87961e1873602a8cf44c052753eea02a45e8009d05e88f4c3950f2c3c30e6c67a260293a9f7400328275802a9d9d701c80694b9ce8eca29a033b6359dc125c5c77,
    0x2091f4c7cb1dac194c9008f6a3d200242e33b8661123ec8eb238c194c9008f680058b8c600816687c054ff14644258d962614a84c992011ed47a400485c6770cc4259596365897c884b130a500095c36f30043b343c028a5ce7634f03ef4fb9634a1e0381f7a7dca5140031635a1d26d0053971de1381f7a7dcb1a50f01c0fbd3ee528a0018b1ad0e936a00c00b56a8247d31f2c76b065324023da8f480090b8cee198448fb23ac8e3065324023da00162e31802059a1f0153fc519109636589852a132648047b51e900121719dc3310965658d9625f2212c4c294002570dbcc010ecd0f00a29739e1381f7a7dca51493524da004d2e3b80d058d7c0fbd3ee58d28780e07de9f72945000c58d68749b4014e5c77,
    0x2011b2c6bb1acc99c75c9c5a6d09a2a644a354c90c3ae4e2d3684d1532245f946a800d6c6b8046cb1aec6b32671d727169b4268a991200872e41b866c4c2b238b1ea8d49ddd12b406d0154654c698047951e146a4eee895a03680a800d45d0370cc023658d7635900199743dc2011e5478400485c8b8c8046cb1aec6b200332e73808ad8d7008f2a3c28eea3b200402e3bc24023658d763599338eb938b4da13454c8946a9921875c9c5a6d09a2a6448bf28d5001ad8d7008d9635d8d664ce3ae4e2d3684d153224010e5c8384884b2b2c8cb1b2c4c4247a71e6479eba5863d58d2ff3d38f363cf62120031b97c45651554475d3912654764fae3d38f363cf62120035391ec018ac6b3d807a4b8ee03e270dd8985647163d51a93bba25680da02a8ca98d3008f2a3c28d49ddd12b406d015001a8ba06e198046cb1aec6b200332e87b84023ca8f080090b91719008d9635d8d6400665ce784f08669e6c79e9e6298346442595964658d9625d2212cacb232c6cb1286d44c2005d70d9ee261006d9739d1d9453402dc5c7701e1b1ae011e547851dd476612212cacb232c6cb131091e9c7991e7ae9618f5634bfcf4e3cd8f3d884800c6e5f1159455511d74e449951d93eb8f4e3cd8f3d884800d4e47b0062b1acf601e970df84334f363cf4f314c1a32212cacb232c6cb12e91096565919636589436a261002eb86cf71308036cb9ce8eca29a016e6359dc07c85c77,
    0x1a0ebd646990e8ca98d3a0ebd646990e00189743cdd670cf623c22f10bb42d0cab468d1a1c7a7385c8fa4f3d18085da8bb991a643800d25cfb4a2927e79c96d8d340bcaff0bf6c8bd31a4e6c8d321c00702e879a9401ea66861d727169b4268a99122d13ce6d18d30f3ae4e2d87385a2002b374023ba8ec8bc4f392db1a61e75c9c5a6d080220b85601832e79b45a3202c7cb1eb01b3fc47bd3a430eb938b45f943390d13f28fae47a91e247c51a93bb80162e5008d9635d8d661e26ca05d9000a171ce03680a801365cfb79ce484d60a97f88f7a74c06ceb44023da8d48009198ce777001c5ca81764dd684d60a9001f173ddc33048fc63e98f961ca80da02a002e9743c037adde10d54345a2011ed47a40048cc6770cf843550d1688047b4002ccc630031b37c24f2f39f449d4002cdc7345ea03680a8010a5d0f00d09722e33c0ebe8fd4e9e8fd603680a99266429921375a13582a5c3368960a46a6a54263052801399a1e012d2e7381ba18d740bbb195261a9409a246851a2a65ebce4b6c69d075a9bace19821f926873ce4b6c6987b24c6a5001b599de00bf2e899d7a7189b4ac90891f647991d647189b9e730891f647591c61e20020b71ce0427f89d3845cb12cc39b0214054004d2e73805498d67f88a05dd8ca930d4a04d123428d1532f5e725b634e83ad4dd670cc10fc93439e725b634c3d926352800daccef005f9744cebd38c4da545e80364cd0891f647991d647189b9e730891f647591c61e20020b71ce0427f89d3845cb12cc39b0214054004d2e73a2f401606359fc0cfe5c7784d075eb234c874654c69d075eb234c87000c4ba1e6eb3867b11e117885da168655a3468d0e3d39c2e47d279e8c042ed45dcc8d321c00692e7da51493f3ce4b6c69a05e57f85fb645e98d273646990e00381743cd4a00f533430eb938b4da13454c891689e7368c69879d72716c39c2d100159ba011dd47645e279c96d8d30f3ae4e2d368401105c2b00c1973ce12d18f5933a121127949d40049046770cd02e8c99d090893c8005a08c6006266f417e85e279cd88f96359634c2e1d60023b721e03d05fa178928a00193ceec47cb1acb1a6170eb251400556e43805a4b9e602852e3b81c45aad190163e58f580d9fe23de9d21875c9c5a2fca19c8689f947d723d48f123e28d49ddc00b1728046cb1aec6b30f136502ec80050b8e701b4054009b2e7dbce72426b054bfc47bd3a603675a2011ed46a40048cc673bb800e2e540bb26eb426b054800f8b9eee198247e31f4c7cb0e5406d01500174ba1e01bd6ef086aa1a2d1008f6a3d200246633b867c21aa868b44023da001666318018d9be127979cfa24ea00166e39a2f501b405400852e8780684b91719e075f47ea74f47eb01b4054c933214c909bad09ac152e19b44b05235352a1318294009ccd0f00969739e1200fba3eb8fc93f0515217e85da17d62123ef4f3179cf60bf42ed0beb0c31f7279680171b917191097aa5827a71e6c869219cf392db1a619284ca0b280c9fa00412e899d7a7189b4a8bd22ac0128868a47fc79e9d8475946d2986c29470941532673866182fc8005d9a00fba3eb8fc93f051524789e730c0004b70ac01285d0f94064fd00d21739c08785c7705a731ae8177632a4c352813448d0a3454cbd79c96d8d3a0eb53759c33043f24d0e79c96d8d30f6498d4a0036b33bc017e5d133af4e313695921123ec8f323ac8e31373ce61123ec8eb238c3c400416e39c084ff13a708b96259873604280a8009a5ce700a931acff1140bbb195261a9409a246851a2a65ebce4b6c69d075a9bace19821f926873ce4b6c6987b24c6a5001b599de00bf2e899d7a7189b4a8bd006c99a1123ec8f323ac8e31373ce61123ec8eb238c3c400416e39c084ff13a708b96259873604280a8009a5ce745e802c0c6b3fc25a31eb267424224f293a8009208cee19a05d1933a1211279000b4118c00c4cde82fd0bc4f39b11f2c6b2c6985c3ac00476e43c07a0bf42f12514003279dd88f96359634c2e1d64a2800aadc8700b4973cc050ad5007dd1f5c7e49f828a90bf42ed0beb1091f7a798bce7b05fa17685f58618fb93cb400b8dc8b8c884bd52c13d38f3643490ce79c96d8d30c942650594064fd00209744cebd38c4da545e91560094434523fe3cf4ec23aca3694c3614a384a0a99339c330c17e4002ecd007dd1f5c7e49f828a923c4f398600025b85600942e87ca0327e80690b9ce043c6359dc1b105c77]) (by decide +kernel) suffix56

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem suffix46 : safe (starts.drop 46) :=
  attach (ns := [0x7843150c132498d3048fd592664280066607819814ced190e0d32498d31096658d30f646990a8c884b33297000958d70f004e981e0660531804299a19280c9fb19e10c5430633c218a860c643250193f61e60019b70ac0101050c94064fd8cf0862a182301000c609ee00806e159814ce017c6a883244c831814b72974a0c0057635c0c048060779b443250193f633e0bec2f1464123f98fd615a0019b519cc0a7b64f04bf4e1245585f6178a33e0bec2f1464123f98fd615a0019b519c0100cc7b007c181cf601bd6a819815ce0222635f843150c18cf0862a1823010bcc6057980155abe22bac693d8bfc2f3467c45750f20011b1acf660577802bd98ced1e10c54304c920018b1afe226989958d31738d5d3e2269899662e001931ae2f30e9c6b19a0eb53ac40046ccef3835921898cca0d280c9fb1940bb27e500089d9ce008d6359ee33e226989958d31738d5d3e2269899662e001931ae2f30e9c6b19a0eb53ac40046ccef38350f2009733431319941a50193f63281764fca00113b39d0f2004db1acf603ed303c0c0baa6073bbc7843150c132498d3048fd592664280066607819814ced190e0d32498d31096658d30f646990a8c884b33297000958d70f004e981e0660531804299a19280c9fb19e10c5430633c218a860c643250193f61e60019b70ac0101050c94064fd8cf0862a182301000c609ee00806e159814ce017c6a883244c831814b72974a0c0057635c0c048060779bc4023da8f4c64023da8f4c64023da8f4c64123f98fd632091fac674406b012c82d1fd00101ba2600817673803418d62b0091c54023da8f4c64123f98fd632091fac674406b012c82d1fd00101ba2600817673803422856011e6358acc0b030161bd761b028752194848c062fd2c82d1ff1d6290523dd0eec6502e8cab268ca4148f743bb1c5001a18d703302bfc02baec6768881a32646a3e475b1d442ff0bcc2fcc714605779c447071c3a6d5003559a206c1447622aa8649b04003286ec45550c9368a59100203318cd4938da0a96405a2d0e1e3758e0d8cf131ac17b018bf4b28f4a0c005b8a2dc9fac7a8034d8d79190138d4e0d180a3b500269740e32206c1447622aa8649b04003286ec45550c9368a59100203318cd4938da0a964063320c0400152e818050daad0e1e3758e0d8cf131ac17b018bf4b28f4a0c005b8a2dc9fac7ac6450e3536a4c8e8c864a02c7f482c00337e1580240ba06018d635c425e2c931c3c6eb1c6a7109c1b190c94058fe634c0e4160024bf0ac01ba5d03033d181de60c1e3039dc211ad50c94064fd8cf82fb0bc519048fe63f585680066d4673029ed93c12fd384915617d85e28cf82fb0bc519048fe63f585680066d4670040331ec01f06073d806f5aa0660573bc4313193684d1532245f943a90ca8c8626326d09a2a6448bf2875219519e10e94324da2361a33e13053ed8d12340a32e48ea7a09a04879219519f09829f6c6891a046d5219531a801a9fa1e00e186e07e4c64445fb19e2635000abf43c00ab0c63004a3518cc0b0301073d16d8d30c4c650e93688d8618085ee002e981e2603088a35b678426b098c1f2c814678426b098c1f2c8146683ad4eb18c8046bb1acc82c00337e3780201c9d600ea8a8046bb1acc6683ad4eb18c8046bb1acc82c00337e378020229d600cf7275808f0c0ef70304371fe022098e9e9275e8bfa6d51b4c6d09a928af22ac7db40502f68bd2605799f6c00467e88263a7a49d7a2fe9b546d31b426a4a2bc8ab40502f68bd260579800e1f8e600f76a39a1e402317ea05e13cf8f223af8ea23ac603c213584c633f0d0531e45e93688dd68d945ed856a13247c801290d0700713f451152808a22fa878800958d71798850f180c6320879e9d631db1d631c50bdaf1e8980a3d48d5000c9d8ce00b96a79805e1a8e71940bc279f1e4475f1d44758c67c31a6170ad000b1a8e600b082f084d61318cfc3414c7917a4da2375a36517b615a84c91f2004a4341e32090ad0005da8e601237e8a22a5011445f50f10012b1ae2f310a1e3018c67c31a616001e8239c7fb19043cf4eb18ed8eb18e285ed78f44c051ea46a80064ec673f68018ed4f300ee351cc0e046077384060c0e770934b1af01b426a49f6c79f1e447a0b1a6d0cbd30c60ce43260aa43245f617a85ed302bccda2361801706073fc0603684d4984c633c12fd361a5068e28c7e002731ae2600ae303bdcea288e079f1e447a4b1a50f11008d763598cf88a6c4cb198213136a4da58bf8e1d47c800b70cb730296c017cc6b8580448c0ef73a88032d0580da13524fb63cf8f223d058d36865e9863067219305521922fb0bd42f69815e66d11b0c00b83039fe0301b426a4c26319e097e9b0d283471463f001398d7130057181def11c0f3e3c88f49634a1e22011aec6b319f114d899633042626d49b4b17f1c3a8f90016e196e6052d802f98d70b0089181dee0188823580f59b8d6758c67843150c18cf0862a1823010bcc6057980155abe22bac693d8bfc2f3467c45750f20011b1acf660577802bd98ced1e10c54304c920018b1afe226989958d31738d5d3e2269899662e001931ae2f30e9c6b19a0eb53ac40046ccef3835921898cca0d280c9fb1940bb27e500089d9ce008d6359ee33e226989958d31738d5d3e2269899662e001931ae2f30e9c6b19a0eb53ac40046ccef38350f2009733431319941a50193f63281764fca00113b39d0f2004db1acf603ed303c0c0baaf5008f6a3d319008f6a3d319008f6a3d319048fe63f58c8247eb19d101ac04b20b47f400406e8980205d9ce00d06358ac024715008f6a3d319048fe63f58c8247eb19d101ac04b20b47f400406e8980205d9ce00d08a15804798d62b302c0c0586f5d86c0a1d48652123018bf4b20b47fc758a4148f743bb1940ba32ac9a3290523dd0eec7140068635c0cc0aff00aebb19da22068c991a8f91d6c7510bfc2f30bf31c51815de7111c1c70e9b5400d566881b0511d88aaa1926c1000ca1bb11554324da296440080cc633524e3682a590168b43878dd6383633c4c6b05ec062fd2ca3d2830016e28b727eb1ea00d3635e46404e3538346028ed4009a5d038c881b0511d88aaa1926c1000ca1bb11554324da296440080cc633524e3682a59018cc830100054ba0601436ab43878dd6383633c4c6b05ec062fd2ca3d2830016e28b727eb1eb191438d4da9323a3219280b1fd20b000cdf85600902e81806358d710978b24c70f1bac71a9c42706c643250163f98d30390580092fc2b006e9740c0cf46077983079aa1898c9b4268a99122fca1d4865464313193684d1532245f943a90ca8cf0874a1926d11b0d19f09829f6c6891a0519724753d04d0243c90ca8cf84c14fb63448d0236a90ca98d400d4fd0f0070c3703f2632222fd8cf131a80055fa1e0055863180251a8c66058180839e8b6c698626328749b446c30c042f700174c0f130184451adb3c213584c60f9640a33c213584c60f9640a3341d6a758c640235d8d664160019bf1bc0100e4eb00754540235d8d663341d6a758c640235d8d664160019bf1bc010114eb0067b93ac04786077b81821b8ff01104c74f493af45fd36a8da63684d4945791563eda02817b45e9302bccfb600233f44131d3d24ebd17f4daa3698da1352515e455a02817b45e9302bcc0070fc73007bb51cd0f20118bf502f09e7c7911d7c7511d6301e109ac26319f868298f22f49b446eb46ca2f6c2b509923e40094868380389fa288a94045117d43c4004ac6b8bcc42878c06319043cf4eb18ed8eb18e285ed78f44c051ea46a80064ec67005cb53cc02f0d4738ca05e13cf8f223af8ea23ac633e18d30b85680058d47300584178426b098c67e1a0a63c8bd26d11bad1b28bdb0ad42648f9002521a0f19048568002ed4730091bf451152808a22fa878800958d71798850f180c633e18d30b000f411ce3fd8c821e7a758c76c758c7142f6bc7a26028f52354003276339fb400c76a7980771a8e60702303b9c2030c6b3b8a96cc0e77,
    0x1f88b2a355134bf5cc69d87a080054b8ef2d34a6761e927a29e8200312e31b1a60f0534654e198238660800096677c654004f635fe22ca8d544d2fd731a761e8200152e3bcb4d299d87a49e8a7a0800c4b8c6c6983c14ce198238660800096677801058d70300c59740d92d206e3838e626c801e726891a0482f2074619001758d6ff17a5d32426b054c8846ce9a226429e8479d1e8a00852e3fc05a32126eb426b05480100ba26e19f487761d981b8d824339092002e337c4482982a2c28d543bb01d405c006a2e83ca66213014be50d2433800805c7374f043490ce375a13582a5c33e90eec3b20024668380284b9ce042d635f64153052a5f307d346484d60a970cc4419b0f344cc63b001018d7077d592f10059b1acf6d9d9054c14a97cc1f486900139ab2426b054b866220cd879a26631d80080c6b83beac978a1a400c16359ec04f25c877cfc45951aa89a5fae634ec3d04002a5c77969a533b0f493d14f4100189718d8d307829a32a70cc11c33040004b33be32a0027b1aff116546aa2697eb98d3b0f41000a971de5a694cec3d24f453d0400625c63634c1e0a670cc11c33040004b33bc0082c6b818062cba06f9b0f493d14f4100189721c074ccd690371c1c73136400f393448d02417903a30c800bac6b7f8bd2e99213582a64423674d113214f423ce8f450042971fe02d1909375a13582a400805d1370cfa43bb0ecc0dc6c1219c849001719be22414c1516146aa1dd80ea02e00351741e53310980a5f2869219c00402e39ba7821a48671bad09ac152e19f487761d900123341c01425ce77cf4434603181b93024be9305002e1721c0966c6bec82a60a54be60fa68c909ac152e198883361e68998c76002031ae0efab25e200b36359edb3b20a982952f983e90d20027356484d60a970cc4419b0f344cc63b001018d7077d592f143480182c6b3dbe6c3d24f453d040062cde8868c063037260497d260a005c635a1c069c5c87,
    0x10093d24fa8ef23c296131a6011dd476527a49f400805c7b8c884c151de47858d27b48d800ad15f916cc5a3166a4fa9614670922590d70cbfdd2011e1000b1722e04280a8012b04e7634c023ba8eca4f493ea46a004e2e3dc29201982e7bb67a41f4d90893ca4ea00242e3d80191aa0127a49f51de47852c28c884c151de47852360020457e45b3168c59a93ea58519c24896435c32ff74804784002c5c8b810a02a004ac139c021a5cf76ca05f1168621247b4c76634f423ba8a88bad0c343cb0f080170ba2675e9c626d2a085299a05f1168621247b4c76634f423ba8a88bad0c343cb0f080170ba2675e9c626d2ca64ee01176a3ba0ba02632e3d811ad8d7008eea3b293d24fa93aa46ad90893ca4ea00246aa05f1168621247b4c76634f423ba8a88bad0c343cb0f080170ba2675e9c626d2a085299a05f1168621247b4c76634f423ba8a88bad0c343cb0f080170ba2675e9c626d2ca64ee01176a3ba0ba02636359ec06565c7b,
    0x2091f4c7cb07d344123e98f95f560019b1ae11269499400485c7b70cc123f18fb5f56634a0d91d848247e31f6c76a00332e7bb64224d293280090b8dee1048fc63ed00129744da211269499400485c7b94cc224d293280090b8b601f2635c123f18fb63e98f9400825d037c8247d31f2c1f4d1048fa63e57d580066c6b8449a52650012171edf3b20ad82a606d879a1ca876613c218a860a12261947cb299c1098c14ac7ec8251f747eb1f8c7cb1da9a1a00932e3fb1a5fe012582f0862a1828d5427843150c14244c328f965338213182958fd904a3ee8fd63f18f963b5343401265c7f0087c13fc02d4c6b7f80cccba06042f70dc123f18fb5f56634a0d91d848247e31f6c76a00332e7bb64224d293280090b8dee1048fc63ed00129744da211269499400485c7b94cc224d293280090b8b6f9083f34f413448d02343511e89961d980f889a626500123d404072fd6b23b0ef43950f2c3b2006a7289ca67a20c282ea124fd331a516c92c4cd12344d30f343950eec3b32430034e0ad10ce42490c5430400805c5b8f9405665d030267b1ae091f8c7db1f4c7caf9d9056c153036c3cd0e543b309e10c5430509130ca3e594ce084c60a563f64128fba3f58fc63e58ed4d0d0049971fd8d2ff0092c17843150c146aa13c218a860a12261947cb299c1098c14ac7ec8251f747eb1f8c7cb1da9a1a00932e3f8043e09fe016a635bfc0666e1b841f9a7a09a246811a1a88f44cb0ecc07c44d313280091ea020397eb591d877a1ca87961d900353944e533d106141750927e998d28b6496266891a269879a1ca87761d9921801a705688672124862a18200402e2dc7ca02b3635c0c0ce85d03]) (by decide +kernel) suffix50

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem suffix45 : safe (starts.drop 45) :=
  attach (ns := [0xec4be51551764e1e3848eb23ab8eb53698d828ce071b428509b46450f4d3b04da6360917e0027c17c45550f20011bf39cc0ab7634f038da14284da3381c6d0a1426d19143d34ec13698d8245f8009f05f115543c80046fce7007331ad6e0146303adc04ecc6b3b9815070990daa3028ae0a68d9a32a64ec8294002c6073db1a61ef990daa3028ae0a68d9a32a64ec8294002c6073dca3c00a8635c3dfb6634c023da6d31c1c2f90bdd19008f68be42f7464324fd82fa5ba0019b318c011f1590e1d36aa5918cc870ec6643874daa0011c31ec00c4fcef005eb318c03ba6073f9815e6d110966613284d648a91da485634c3e03e8099f2212ccc26509ac91523b490b01f404d28f0021d8d70f833992d18f539865ba3698d8236163321c3a6c11b0a7e71f6d19e06c29f9c7db1e9d242c07d013464313193454c893d38f223f38fb63af90f243a8012add030094bd0ac0340fdd897c9c1a6c0a1d486546781b0a7e71f6c7a7490b01f404d190c4c64d153224f4e3c88fce3ed8ebe43c90ea004ab740c0252fc2b00d0bd0ac07c06073f9815ce0578635c023da8d49d647571d8275a9b4c6c11b0b1990e1d36185fe17aa3300c042f50008e2b21c3a6d50008da8c660577803799a105fe17aa32105fe17aa32011aec6b3196261589059266478007ec6b878024d98f600e186d075a9d6319008d763598cb130ac482c93323c003f635c3c01270c7b0070331ecc0ae7011f31acfe03ea3039dc1ad705008da636582aa0c1966a59296758d30f7c8046d31b2c155060cb352c94b3b28f001e58d70f8569a304c3ac7ec28509b41f32cd4b252ceb1a61ef98261d63f614284da0f9966a592967651e0042b1ae1f1940bb30940bba2ec8008998f71940bb319d897c9c1a6c08c042ef0013998f6008c86a05dd176633b12f93834d8118085de0027431ec0134cc7b3029fc03bf05441f3036a2aa71b320cc81404d19008d763596419902809a52e002eb1ae1e6053d80429f9ce046d635f625f28aa9b046c2cc3a760c7eb19008d763590012b34425f3191097cc67825fa6d5426507c80101dbc12fd361633e4c73133448d17d45b4004d7a2db1a56e00b12e41c81c01587e37bf3401a66359edf2d191964540048c6b87c67625f28aa9b046c2cc3a760c7eb19008d763590012b34425f3191097cc67825fa6d5426507c80101dbc12fd361633e4c73133448d17d45b4004d7a2db1a56e00b12e41c81c01587e37bf3401a66359ee33b12f93834d81432a32d19198ca20f981b5fe17d562fa8b4a366649991a0042433ec0188e45b009731ae1e03da7eb464659158cec4be4e0d36050ca8cb4646632883e606d7f85f558bea2d28d99926646801090cfb00623916c025cfd0f00be31ae1e086e3039dc1cbe6077bb64023658ca60aa830659a964a59d634c3df2011b2c65305541832cd4b252ceca3c0079635c3e3321b5460515c14d1b34654c9d905280058c0e7b634c3df321b5460515c14d1b34654c9d905280058c0e7b94780150c6b87bf6cc698047b4da638385f217ba32011ed17c85ee8c8649fb05f4b74003366318023e2b21c3a6d54b231990e1d8cc870e9b540023863d80189f9de00bd663180774c0e7f01d3413dcc0af36c8047b51e98c8047b51e98c8047b51e98c8247f31fac64123f596e8004ae4e7003a31ac5600c78a8047b51e98c8247f31fac64123f596e8004ae4e7003a450ac0184c6b15981606020b7a33b4683ad4e0e78ec4be45d93af8eae3ad51fa47b8e0e003c3b7625f22ec9d7c70f1d5c75a8017198ce6d5005219b21c4270ec15297cc3cac80a3d31980d4938d9a32320270e9b5400316677801f99b849131fea52d0f0c07d0153f3400696359edf30414a8648c050ed430d0f0c3ba006966d11b49a126d54b352c94b3a005b635c3e3321c4270ec15297cc3cac80a3d3199190138760ce3608007ecd08934a4ca2f10bda8fd44d49829a2468318ec0094635c3e3304c3ac9906028d9a32a0018b1ae1f1980d4938d80046d5a0eb53ac4daa0018b33bc0218cdc24898ff5296878603e80a9f9a8cec82a632817b45e51784fce3eb8f3e002d3939e33d11e91784fce3cf9296878603e80a9f9a83380128cc6300ac3343c03d6c6b3d8130dfbd05f6861a1e147a633b12f964ec82a632817b45e51784fce3eb8f3e002d3939c0134c6b3d8037dfa1f19d88648c050ed430d0f0c3bb1968c7cb1eb0ed430d0f0c3bb067001a9fa1e00f066318098d9b446d26849b552cd4b252cec64224d29328bc42f6a3f5135260a6891a0c63b46603604d498cf487761d98caa3301b026a4c67a43b2c7f3203190017b52968bea2d27ed98d27398b400e6ed070067bf20c02390cfb00bc3916c038acc7b0141bf43c0610c6b87834ccc0ef3088e181cee165a6af08649b4c6c124150940bb30940bba2ec8008998f71940bb319d897c9c1a6c08c042ef0013998f6008c86a05dd176633b12f93834d8118085de0027431ec0134cc7b00e4981dee6053fc07c455520a84a20f981b515538d9906640a0268c8046bb1acb20cc81404d297001758d70f007a181dee6053d80571fb04c3ac7ec28509b42b32cd4b252ceb1a61ef98261d63f614284da159966a592967651e0042b1ae1f19c0e36850a1368ce071b428509b324c003f635adcc0a83005ac344259984ca135922a47692158d30f80fa0267c884b33099426b24548ed242c07d0134a3c0087635c3e0ce64b463d4e6196e8da63608d858cc870e9b046c29f9c7db46781b0a7e71f6c7a7490b01f404d190c4c64d153224f4e3c88fce3ed8ebe43c90ea004ab740c0252f42b00d03f7625f27069b02875219519e06c29f9c7db1e9d242c07d013464313193454c893d38f223f38fb63af90f243a8012add030094bf0ac0342f42b01f0181cfe0562827b81e6cc0ee76cec4be4e0d36045d93cf8f223d04ec23af8eb53ac50ea432a33d21e1877604280f8c0afb002b394023658d7635982fa0a681b591e640a33f22f98b462cd64799028ce07e49b446c30bfc2ed0bba93f46510368bba94b45f2c8f320520b001a1f8de00fb7275805ce2b24c431b2c17d05340dac8f320519c0fc93688d8617f85da177527e8ca206d17752968be591e640a41600343f1bc01f714eb00c7393acc0af701e9b71fe0219280c9fa98c8bf30f31815de8af22ac8b0a1e4009d7ef04bf613284d632e1a2a2f70bc263b000fd8d70b80f0862a1227571d6a003f7eec3834d81432a1341d6a7588008d9a19280c9fa00252e3da18b0ad1c226c2803d5a8e719e097ec26509ac65c34545ee1784c76001fb1ae1719920a9324a2418bea2da634c2e33d21d9178632e1a2a6849d7c75723f48d518ec0069635c2cdaa0065333cc02aed4730110c17843150913ab8eb58c8242b400176a3980201fbb0e0d36050ca84d075a9d62002366864a0327e80094b8f6862c2b47089b0b19920a9324a2418bea2da634c2e33d21d9178632e1a2a6849d7c75723f48d518ec0069635c2cdaa0065333cc02af05048568002efc730153351cc0f746077383724c0e770cc231ae112796348adb21127949d40048c6b159816266d29a326469d5d11e90eec3b319f89849f5c70f1c2460515b1a7f215a3878e120019181c5600bc635c0cc0b073ab80266fd0893cb1a456d90893ca4ea00246358acc0b133694d19323623d21dd876633f13093eb8e1e3848c0a2b634fe42b470f1c2400323038ac0178c6b8198160e01257e3580839e8d675ac67625f28aa8bb270f1c247591d5c75a9b4c6c1241509008f6a3527591d5c7609d6a6d31b046c2c6643874d8617f85ea8cc03010bd400238ac870e9b5400236a319815de00de668417f85ea8c8417f85ea8c8046bb1acc6589856241649991e001fb1ae1e0093663d803861b41d6a758c640235d8d6632c4c2b120b24cc8f000fd8d70f0049c31ec01c0cc7b302b9c047cc6b3f80faa0bb12f94554d82361661d3b063f58c8046bb1ac800959a212f98c884be633c12fd36aa13283e40080ede097e9b0b19f2639899a2468bea2da0026bd16d8d2b700589720e40e00ac3f1bdf9a00d331acf6f968c8cb22a0024635c3e33b12f94554d82361661d3b063f58c8046bb1ac800959a212f98c884be633c12fd36aa13283e40080ede097e9b0b19f2639899a2468bea2da0026bd16d8d2b700589720e40e00ac3f1bdf9a00d331acf719d897c9c1a6c0a1951968c8cc65107cc0daff0beab17d45a51b3324cc8d0021219f600c4722d804b98d70f01ed3f5a3232c8ac67625f27069b02865465a323319441f3036bfc2faac5f516946ccc9332340084867d80311c8b6012e7e87805f18d70f0437181dee0d426e8047b51e98c8047b51e98c8047b51e98c8247f31fac64123f596e8004ae4e7003a31ac5600c78a8047b51e98c8247f31fac64123f596e8004ae4e7003a450ac0184c6b15981606020b7a33b4683ad4e0e78ec4be45d93af8eae3ad51fa47b8e0e003c3b7625f22ec9d7c70f1d5c75a8017198ce6d5005219b21c4270ec15297cc3cac80a3d31980d4938d9a32320270e9b5400316677801f99b849131fea52d0f0c07d0153f3400696359edf30414a8648c050ed430d0f0c3ba006966d11b49a126d54b352c94b3a005b635c3e3321c4270ec15297cc3cac80a3d3199190138760ce3608007ecd08934a4ca2f10bda8fd44d49829a2468318ec0094635c3e3304c3ac9906028d9a32a0018b1ae1f1980d4938d80046d5a0eb53ac4daa0018b33bc0218cdc24898ff5296878603e80a9f9a8cec82a632817b45e51784fce3eb8f3e002d3939e33d11e91784fce3cf9296878603e80a9f9a83380128cc6300ac3343c03d6c6b3d8130dfbd05f6861a1e147a633b12f964ec82a632817b45e51784fce3eb8f3e002d3939c0134c6b3d8037dfa1f19d88648c050ed430d0f0c3bb1968c7cb1eb0ed430d0f0c3bb067001a9fa1e00f066318098d9b446d26849b552cd4b252cec64224d29328bc42f6a3f5135260a6891a0c63b46603604d498cf487761d98caa3301b026a4c67a43b2c7f3203190017b52968bea2d27ed98d27398b400e6ed070067bf20c02390cfb00bc3916c038acc7b0141bf43c0610c6b87834ccc0ef3088e357625f27069b022ec9e7c7911e827611d7c75a9d62875219519e90f0c3bb021407c6057d80159ca011b2c6bb1acc17d05340dac8f320519f917cc5a3166b23cc8146703f24da236185fe17685dd49fa32881b45dd4a5a2f96479902905800d0fc6f007db93ac02e715926218d960be829a06d64799028ce07e49b446c30bfc2ed0bba93f46510368bba94b45f2c8f320520b001a1f8de00fb8a7580639c9d66057b80f4db8ff010c94064fd4c645f98798c0aef457915645850f2004ebf7825fb099426b1970d1517b85e131d8007ec6b85c07843150913ab8eb5001fbf761c1a6c0a19509a0eb53ac40046cd0c94064fd0012971ed0c58568e11361401ead4738cf04bf613284d632e1a2a2f70bc263b000fd8d70b8cc90549925120c5f516d31a61719e90ec8bc31970d153424ebe3ab91fa46a8c760034b1ae166d50032999e601576a39808860bc218a8489d5c75ac641215a000bb51cc0100fdd87069b0286542683ad4eb10011b343250193f4004a5c7b431615a3844d858cc90549925120c5f516d31a61719e90ec8bc31970d153424ebe3ab91fa46a8c760034b1ae166d50032999e60157828242b400177e3980a99a8e607ba303b9c1b92c6b3b8c39cc0e77]) (by decide +kernel) suffix46

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem suffix44 : safe (starts.drop 44) :=
  attach (ns := [0x108936c66084c60a549b4fb53d3a59d92163381f6a7610008dba0e60575b86084c60a549b4fb53d39c2d18f5000b3741e3304263052a4da7da9e9d2cec90b19c0fb53b080046dd07005b393ac02da60775809a1f90709002f71f947db1f9b19c0fb58c80261a90523c400337a15801c9fb81f6a8fd23c519004c3520a47880066fc2b00473d0ac0306607739814fec698449a526543590d98ca25e580fa0268b6a29e8b462cd7cc12c8c14a9369d7a6d4a1e5130ca3c0077635c3e12180009635ade328979603e809a2da8a7a2d18b35f304b23052a4da75e9b5287944c328f001dd8d70f8c8449a50d69478c92002031ad6e017d868a4c4a649323d2974a3c004f635adcc0ae701b831acfe03df3039de02d18f596e8c0aef3698d828c84490b240ca5d28118156ec698649fb1908921648194ba5020020b1ad6e0087303adc0224c6b3b9814f601ad7ef931cb2331fd47fb2414885242b1a5ff01f263964663fa8ff6482910a4858bc800eec6b7fc5b2f9008d76359903a3fa8ff659a964a59d003cb1ae1f19f263964663fa8ff6482910a485634bfe03e4c72c8cc7f51fec905221490b179001dd8d6ff8b663324c42c80c6d51b345e516945b3139384224da934a4ca6813c4224d293280091c8b719c8978a3b27e51f6c2fb0bb42eec67e45b31908936a4d268146502ee8bb268f1a04003e82fc8b6641600123f1ac01aedd03008bbd5a31fb13900091c8b601e86359dc054a6073d80d2d8d70f0256bf40235d8d6640e8fea3fd966a59296763324c42c80c6d51b345e516945b3139384224da934a4ca6813c4224d293280091c8b719c8978a3b27e51f6c2fb0bb42eec67e45b31908936a4d268146502ee8bb268f1a04003e82fc8b6641600123f1ac01aedd03008bbd5a31fb13900091c8b601e86359dc054a6073d80d2dfa1e03ee635c3c157c6077bb64324fd8798c0af36cf086aa1a319e10d543463200602000b31ac5660581801f9e8ced1e10d536a80046cde10d5180a18687661d564d06d54b352c94b3a003f635c3e33c21aa301430d0ecc3ab2970016d9b41b552cd4b252ceca5c004d635c3c03566077980b84c0e7701a5b56084c60a549b4fb53d3a59d92163381f6a7610008dba0e60575b86084c60a549b4fb53d39c2d18f5000b3741e3304263052a4da7da9e9d2cec90b19c0fb53b080046dd07005b393ac02da607759814ff0108921648194ba502302add8d30c93f63211242c9032974a040041635adc010e6075b9814f601287eec829606d64899023029be59d80da0268ca206d49b45dd45fa2f18994c0a6f810a0360046394023598c80324c0017635adcc0a6b0039b741c03846077bbe643884e0d3754d8636a4d814599152457526e43a90d643650d18cf086ca1a294b000c5cb21c427069baa8b322a48aea1d486b21b26d31b0c6d49b0294b0032d990e020a303a0e13847fa7e68c042ed41f319d101cb24c002472e11fe9f9a3010bb507cb24c005b6e5b9815ee6053f804ee0be226589862418b4a2d9634c3df3e226589862418b4a2d9947800b8c6b87c6400bdc7e51f6c7e6c6703ed63200986a4148f1000cde85600727ee07daa3f48f14640130d48291e20019bf0ac011cf42b3029fc0333050c93f63218c930005d8d6b73029ec00e6fcf7019f181dced980da1352527649b92793f28fb63f363301b426c29a927071c6a7089e947911e7a7db1d6c7571d7a758c6683ac4ead3f6800630580da13614d493d28f223cf4eb63ab8ebd3878e0e38d4e113f680196d47301053f20e1321c1a6eaa3c48d523ba7e51f6c7e6c66c18085fe302bec0072e54252c93724d287521ac86cc64224da9349e447a0c66484d520a64799028338009acc2b005bc54224da934a1ac86cc66484d520a64799028338009b142b005bb30acc0af70110b71fc062905008d4be5a23527071bad16c9c6b19104c74da60012b33cce110055b51cceae808046a4eae00123f402352f9688d49c1c6eb45b271ac644131d3698004accf338440156d473808046a4002cfc6b0095bd1acebd8ca05ed17945e13ac8eae3af4fda00344178428309ac26320b00101fbf115280fc4594002cc6b7fc5b319104c74da60012b33cce118c8242b400177e398041da8e604a4303b9c15566073b85e118d77213e116143565ba3468d020027181cb660585b1a6817e45a17f85f558ca1fe17d5592630296c008cc6b85802ccc0f033aba03b126d87863381f6a7d69f526891a050940ba2001430396c0120c6b8198160e7570041dfae427c22c286acb7468d1a04004e30396cc0b0b634d02fc8b42ff0beab1943fc2faab24c6052d801198d70b0059981e0701d8936c3c319c0fb53eb4fa93448d0284a05d1000a181cb60090635c0cc0b07007cbf1ac0548f46b3af6321126949950d64366328979603e809a2da8a7a2d18b35f304b23052a4da75e9b5287944c328f001dd8d70f8486000258d6b78ca25e580fa0268b6a29e8b462cd7cc12c8c14a9369d7a6d4a1e5130ca3c0077635c3e3211269435a51e32480080c6b5b805f61a293129924c8f4a5d28f0013d8d6b7302b9c06e0c6b3fc0781f6b1fecb74605779b4c6c121e400727ef03ed4d8596463fd3af45dd8cf03ed4d8596463fd3af45dd32498d2fb0040391edf2d191964540048c6b87c6781f6a6c2cb231fe9d7a2eec64224da934a4ca6813c4224d293280091c8b6008e635c3e32d1919634c3e33c0fb536165918ff4ebd177652e324800f0c6b7d8034dc8f602167eb464659158c8449b52694994d02788449a526500123916e32d191989c80048e47b006e3f43c0254c6b8781384c0ef704bd377843550d18cf086aa1a31900301000598d62b302c0c00fcf46768f086a9b54002366f086a8c050c343b30eab26836aa59a964a59d001fb1ae1f19e10d5180a18687661d594b800b6cda0daa966a592967652e0026b1ae1e01ab303bcc05c2d580da1352527649b92793f28fb63f363301b426c29a927071c6a7089e947911e7a7db1d6c7571d7a758c6683ac4ead3f6800630580da13614d493d28f223cf4eb63ab8ebd3878e0e38d4e113f680196d47301053f20e1321c1a6eaa3c48d523ba7e51f6c7e6c66c18085fe302bec0072e54252c93724d287521ac86cc64224da9349e447a0c66484d520a64799028338009acc2b005bc54224da934a1ac86cc66484d520a64799028338009b142b005bb30acc0af70110b71fc062905008d4be5a23527071bad16c9c6b19104c74da60012b33cce110055b51cceae808046a4eae00123f402352f9688d49c1c6eb45b271ac644131d3698004accf338440156d473808046a4002cfc6b0095bd1acebd8ca05ed17945e13ac8eae3af4fda00344178428309ac26320b00101fbf115280fc4594002cc6b7fc5b319104c74da60012b33cce118c8242b400177e398041da8e604a4303b9c1556c6b3b873c8c0e77]) (by decide +kernel) suffix45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exhaustive : safe starts :=
  attach (ns := [0x321c527129d547569d4a75099f5110885692714794cfa0020c14111f985692714794cfa0027bf6438a4e253aa8ead3a94ea1888442b4938a3ca0033828223f30ad24e28f280105f8be01126a2f9a2b19a0ea93a94ea13248007f15d104d41250458ce47ea5fa58ce8824a08b19c8fd4bf4b190c4c650f20012bf3bc00e6cc6f00603940c021cf45b00b4c37a208a7509a3509722b501aba7a208a7509a3509722cc004e6ae84598002cc47f45563321c5a712a2cc8a922aa004d7685c64325059405fa67e89fb18ce84599152455638a3f68009ced0b0063bd16c04f305010a8c18b190131e80059abb120a000b3320d1dd476632e1a2a688b46c3cc4f2d0011b320c00e10d078ce47ea5fa5788448f323a80095da0720b00205e8b601f47ef033e51e68315f3c0cf947e80048d5d88fd0005999068eec67623f48f123bb2511f9c004e768047851dd00123940d0518ce47ea5fa58ce8824a08b19c8fd4bf4b190c4c650f20012bf3bc00e6cc6f00603940c021d0d0c94165017e99fa27ec633a116645491558e28fda00273b42c018f05c8fd4bf4af10891e64750012bb40e4160040bf16c0864f45b,
    0xf487250453a8615a45650cd33ea23e41828a8a29b25119f4004d82884c2641633e80064fde90e4a08a7509a3523ac7d319084c5602089888005df8be93f0019a29e68aca19a01086a2f9a2b19a0ea93a94ea18ce1316ba683a94ea18c8098f60c60012331bc00e2e50300583d16e5ba008cc574413504941163391fad7ea652e00193d16c011b0d008dc636d8da632e47d3096a4e28669a2b19d097aa4d400248a7fba7c260a001672398036dda166490051a0b646db0e49e6a7989b1d23c9b4b1970d153445a301b426ce8008d990600708683c6723f5afd4bc42247991d4004aed038cd90e49e6b1c520a27e2c67498c637685680062d5f112cc4a3067000c9990600f3868380641e8b602bd7ef128e9a2a8654062866c67880c50cd833926d4784f26002db940d0513f163384c5ae9a0ea53a86320263d83180048cc6f0038b940e5ba005f45723f5afd4ca5c003286e47eb5fa9788448f323a80095da0719b21c93cd638a4144fc58ce9318c6ed0ad000c5abe225989460ce00193320c01e70d0700c83f16c0794f45b,
    0xf8898632011f94774c7e00192f42d92225b94c2930d7ed9265476400b8bc7380f8898632011f94774c7e00192f42cfce004033444b72985261afdb24ca8ec9f9c006a5e399f6b199250980da01e4776321126536380048cde90e4c2b467d000c98a26718c674406b191445f50f18ce880d615a00123517c00e6c5130059bb7898d61d680da01e80e633d10d1810a0364774e360027357c3f6c93d24cc6d5001019a26011e6e3580bea2ac19126429902761000fdeb21c5a7149c4b19d101ac645117d43c633a203585680048d45f0039b144c0167146b00873b440e3136963324b7400156a88263a00176689cb1a646c6440c8d833926e0019c55c3454d1134340062fcf7457633c4c6b0eb406d00f407319e8868c08501b23ba71b00139abe1fb649e926636a80080cd13008f451ac055adc6b,
    0x324a1301b403d018c67c458515545451ea49f926649d4d8e003bb344ce31346622c1912642990200317ac87169c52712800c5da207189b4b19104c74002ed5104c74002ecd139624d198cc12c8c7da6d0c19c81ea2ac005b827ba4ea8f48054db8d719a23698714e369426036807a0318ce84545fb649e92663a88e36002e3540130d78e8454626580c61e64574009cdc6b8ce845461d980c4ec28da63381f5319c21417ed80046bc7f0031413ec01b4e46300c9b3583214c8178c87149c4a002376359a3c007e628980cca2ac191264299031960c853204e369426036807800b7146b8e280188f590e2d38a4e258ce880c62fe0012451ac00feed1038c4da58c88263a00176a88263a00176689cb1268cc66096463ed36860ce40f5156002dc13dd27547a633e2269899659280da01e80c633a201d96e8e31369633a201d8c803668d8e41980064f4ef0039331fc01b904f700b1451ac05bedc6b,
    0x381f631bf4b7463f44703ec4c7e0011c14023d294b44404c7a00168681c82c8fc98fc008e7ee07d8c6fd2dd44703ec4002b05008f4a52d110131e8005a1a0720b23f200807e2d80425e8b6644c67422a28629c5d23e9c1471ac8fa712c6744062001676884c24daa89280064e46b871632288bea1e293324ea71b0013dabe130570f889561e60012371ae321127d49d52f289c8ec200273918c01b8cd90e293894eaa3478007ec513016bc56438b4e29389633a20318cc8712a2fc0023827f8018e28d600be76e90ef36748744002ad5d897ca2aa864800c998ee81ac644131d36990ea43080082ccfb8c881b4a8bf406d00f464426132dd1b540032667d8027628d601df72881c626d2c644131d000bb544131d000bb344e58934661e649d51e98ce880c5a3e2255000b3344e1e60032451ac02d4dc6b,
    0x1008108e0a78b11ac991afdb206a7d4a2c48a722fa8ae9c14009376804084f1623593235fb640d4fa9458914e45f515d0042bb19c018cc467386633a428b05ca3c281acb7475ec67098b63fd850a33a206a7931e7a761000fdba26009a6a2f8047e2ba207a81ac643215a000bb517c00c90de10a0c27b19b0f3d41090353ec8007eed90e0931e8c893ab8007edd0b347801e705b0f413cf503e419504140d63384c5b1fec28519d10353c98f3d3b08007edd13004d4543215a000bc317c029ed45f,
    0x684a5a1e180fa38a3829e20879ec27b1909320c3c317f000ca29d67050023ddb4252d0f0c07d1c53c410f3d84f6321264187862fe0019453ac0102ec6700753119ce198cf0850613d8cc900e9c331c51c426ca9d5c005b6e899a3c00b78ae881ea06b19e90ecc2b400246a2f801c61a212f94bd4c7a32263598cf04bf5a36427a7a4c19c00316639801c5da1675ac67a43a319e92511d6a833000c9ea1098a9d6a7ed000cdd9e600be6a2f8077e0b61e8279ea07c832a08281ac67a43b30ad000921bd21d18cf49288eb541980064f5084c54eb53f680066ecf3005f4117c0300d45f,
    0xb0644990a8f923da8f49c14f1008f6a3d2705000c9da2131989c8e0a001939703ea64898ff4c858bf8d9148291f247b51e90049b119e32121558325d3e0e1936340048e509136c16c00246643c2ab1914856915e8538eae0020b744e322130945fa02011b0c6b200257e79cb7400816a2f8074e2ba207281ac67a43bb0ecc67440e503543c80062fd0f003fb517c01990dd88aaa19281f43bd0e943c319144a552094bfa1e6411903a40d593a12f5000b311cc0156ed0b3ad63341d629874b727ed4053245467225e28a6a1827a51e3c7909d64757467420727d69e4299125ed25100171d90e00fe8a798060da8be02ec8288191b0ad22b26d11b1c6c89d5d116258993f635a8c8047a4e0a387527e0020453cd1593ab8016efd10323622c4b1327ec6b400317e35c64023d27051c3a93f1d64004e8a79a2b200f87a359d6b1910984a2fd01008d863590012bf3ce5ba0040c57a43bb0ecc67440e503543c80062fd0f003fc3683ac530e96e4fda80a648a8ce44bc514d4304f4a3c78f213ac8eae8ce840e4fad3c853224bda4a2002e3b21c01fd14f300c1c117c0a94d45f,
    0x160c8932151f247b51e93829e2011ed47a4e0a00193b4123f589c8e0a0019b9583224c8578f88108002ce46748291f247b51e9004db119e3304a3d0982505000abd7e261293ea3e2003276319b1b2dd1e9275ec67a43b32dd00091a8be01258af085361494bf633c12fd000b357625f281e9f620032663da18319d103940d40046fd0f8cf487761d98cd075a9d62879000c5fa1e007f6a2f807061bc214d85252fd8cc870e9c32791000c5ca1675ac67a43bb25100091a8be00e982f487761d98cb887500055f9e6938a2b31980d91363612110ad0005e08be761001ca2bc10cd345a58d9288c853b0800b905e90eec3b319710ea000abf3cd2714564ec20046bf1ac046cd45f,
    0xfc3644d0531e4f36895633c218a860c4c2866800fddbe0f4e000b391bcf3d,
    0x410d993434c817ce8431503967cf2218281a80091790713500215c8df19043664d0d3204f4e0020bf74218a81cb3e7910c140d40048bc8389a8f4e0049b91bcf35,
    0x1008d8635d8d65169848046c31aec6b28b4a0bd246801759f7d251992340046bc77411648d,
    0x11436a4d1d32463f63664d0d3204f4e9214f3e9214f45,
    0x74218acf9e44304002cbc8389a8f328c861b4268a9912799001061ba10c567cf2218200165e41c4d5190c3684d15322400670c6f0063391bcf41,
    0x2287a6c67a260293a9d44003286f44c052753aea6259664009cdc6b9664eb5,
    0x3d11e987192757cf449d51e90012391be33d11e987192753d380080fda0ebd3ae4eb50018b91bcf35,
    0xf44114e15988648d3d35166899602208bc8005dab21c1a7049c0b3109e9a004d67dc4e589,
    0x7098b651592261428546149851626a49e626289c5279,
    0x74946648d856a146854614d852626a49e626289c5279,
    0x643824e059654e158cc87049c0b2cac4e482f00135ea221e585662720019393ee261,
    0x1e10d567cc40e3167cb9ce9138140092bc7f853623c21aa8bd0008d9f71038c59f2e73a44e0545e800aebc7f853515d,
    0x78219a8f344d4799467c260a93c9e64003286f043351e63d3a26a4c15279002e391bcf41,
    0xfc3f04f35387a322070f0005e2b81f8a7e09f7a003182fc3f04f358cf049c51e500124119e59500403b19ce2d,
    0xfc3f04f35387a2381f8a7e09f7a003182fc3f04f3538ca50991f4009cec679424e35,
    0x6491f62fe8b6916584c87189c5a714800c5ab248fb17f45b48b2a0bc004d67d9dd045,
    0x324a1323ec5b519d104140f50390018c37440f50398bd8e36942647d002db53fe2f9,
    0x3f0f359468e1e84841c3c001782fc3cd651a38ba59591f4009cec679654e35,
    0x3f0fc13cd4e1e8c881c3c00178afc3f04f3538da59591f4009cec6791f4e2d,
    0x2287ec9e9b19143f64f4d38d80066f59262196540046ec673896595,
    0x22871a9b5268e992279f467423ba8a8b3e4f713124f524f1e7c007282c9310cb2ad1e886899fd30ccb1a004067dc1ceb100503f1bcf45,
    0x3a207281ac91a820c2420f3e000bc17440e503592350413d1a485002dbf1bcf4d,
    0x7e24fb2d71c6470f1c4279f467823ca8aca19d13124f524f1e7c006a82fc49f65ae38c8e1e388633c11e545650ce898927a927800b9046f006a3f1bcf45,
    0x78428b0a0a4e3199262196540046f5143f64f4d38d80066ec673896595,
    0x3e22aa8a8a29af9f1155454514d4388007edde087100059abe229a8710008d9f67b,
    0x3e22b28aaa2a2f9e087100059abe22b28710008d9f7f115945551514388007ebc7b,
    0x3f22dd3eea3341d3a74c9d2a748800fe0bf0fda8b7a2f50019371ccfd1,
    0x3a2093246a0a309084a24002f05d104992350513f4a4890026b71ccfd9,
    0x1f11618758ea282b60217e562de8cf086ea1aa8bd000c60be22c30eb1d45056c042fcac67843750d545e8006304ff005b373fe2f5,
    0x7c21aa824a4f517cc07e25140016768047751d98bd51e500203921d281,
    0x10047d51693cea32011f547c51ed0019434011f545a632011f147b400490c6f0039bd1bcf41,
    0x848be626d9238fcd3d0622122f989b649e00193d683a74e993a54e91001fbb42cf41,
    0x1004349e3e22d28b0a1a4003176f84348002ce5f116945840046dc7b,
    0x1d22e9897648e7cf8435504900123921e03a45d312ec91c945000fdfbe10d5412528a00193921d281,
    0xf0cf941c704940c6f51c4a5028b746fb132c47867ca0e3824a0637a8e2528145e800e2fd0045e8002ef47f8995165]) (by decide +kernel) suffix44

theorem replay {R : Inc} (h : ValidInc 35 R) {g : Table} (sym : SymmI g)
    (sub : Admissible g (fun s x y => side R s x y = true))
    (member : (g.pt,g.ln) ∈ starts)
    (noClique : ∀ s, ¬ ∃ S : Finset V, S.card = 5 ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → distant (side R s) i j) : False :=
  exhaustive _ member R ⟨h,noClique,sub,sym,empty_ok _⟩

end Cage70.TwinSearch

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1.H2 := by
  apply Cage70.Twins.join_replay
  · exact fun _ h a => Cage70.Twins.has_start h a
  · intro k
    exact Cage70.TwinSearch.exhaustive (Cage70.Twins.packedSeed k)
      (List.mem_map.mpr ⟨k, by simp, rfl⟩)
