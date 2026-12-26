import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H1_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H1.R1.H3`

Proves that every `C_{2m}`-free bipartite graph `G` on `(2m, 2m)` (`m >= 5`) containing some cycle
`C_{2c}` with `c >= m + 1` has at most `2m^2 - 1` edges.

Self-contained proof on a longest cycle `C_{2c}` (`m + 1 <= c <= 2m`, `r = 2m - c`):
1. `bip_ham_no_C2m_bound`: `e(G[C]) <= c^2 / 2 - 1` (strong induction on `c`: if `C_{2(c-1)}`
   exists, shift-exclusion on `{x0, y0}` + `+1`-invariance kill for odd `c`; if no `C_{2(c-1)}`,
   2-chord Rules A/B + explicit 3-chord cycle for even `c >= 8`).
2. `bip_ore_ham_path`: every connected balanced bipartite graph on `(r, r)` (`r >= 2`) with
   `d(x) + d(y) >= r` for all non-adjacent `(x, y)` has a Hamiltonian path.
3. `bip_rem_ext_bound`: `e(G - C) + e(G - C, C) <= r * c + (r^2 + 1) / 2` (induction on `r`,
   splitting low-degree pairs, balanced disconnected components, and connected Ore components paired
   by `i |-> (i + r/2) mod r` along a Hamiltonian path with interval-sumset arc exclusion on `C`).
-/

namespace Erdos556EvenH1H3

private lemma add_mod_left_eq (a b c : ℕ) : (a % c + b) % c = (a + b) % c := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma add_mod_right_eq (a b c : ℕ) : (a + b % c) % c = (a + b) % c := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

open SimpleGraph Finset
open scoped Classical

private def IsBip {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) : Prop :=
  ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)

private noncomputable def bipEdges {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) : ℕ :=
  (Finset.univ.filter fun p : Fin a × Fin b =>
    G.Adj (Sum.inl p.1) (Sum.inr p.2)).card

/-! ### Section 1: Cycle / Alternating-sequence & Cyclic `Fin L` Combinatorics -/

private lemma cycleGraph_adj_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a b : Fin n) :
    (cycleGraph n).Adj a b ↔ (a - b = 1 ∨ b - a = 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro (h | h)
    · left; exact Fin.ext (by rw [h, h1])
    · right; exact Fin.ext (by rw [h, h1])
  · rintro (h | h)
    · left; rw [h, h1]
    · right; rw [h, h1]

private lemma cycle_of_alt {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (u : Fin k → V) (v : Fin k → V)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hdisj : ∀ i j : Fin k, u i ≠ v j)
    (h1 : ∀ i : Fin k, G.Adj (u i) (v i))
    (h2 : ∀ i : Fin k, G.Adj (v i) (u ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (2 * k) ⊑ G := by
  haveI : NeZero (2 * k) := ⟨by omega⟩
  let f : Fin (2 * k) → V := fun t =>
    if t.val % 2 = 0 then u ⟨t.val / 2, by omega⟩ else v ⟨t.val / 2, by omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab with ha hb hb
    · have h := hu hab; simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)
    · exact False.elim (hdisj _ _ hab)
    · exact False.elim (hdisj _ _ hab.symm)
    · have h := hv hab; simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)
  have hfadj : ∀ a b : Fin (2 * k), (cycleGraph (2 * k)).Adj a b → G.Adj (f a) (f b) := by
    intro a b hab
    have hstep : ∀ x y : Fin (2 * k), (y - x : Fin (2 * k)) = 1 → G.Adj (f x) (f y) := by
      intro x y hxy
      have hy : y.val = (x.val + 1) % (2 * k) := by
        have h1' : y = x + 1 := eq_add_of_sub_eq' hxy
        rw [h1']; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * k)]
      dsimp only [f]
      by_cases hx : x.val % 2 = 0
      · have hy_odd : y.val % 2 = 1 := by
          have hlt : x.val + 1 < 2 * k := by omega
          rw [hy, Nat.mod_eq_of_lt hlt]; omega
        rw [if_pos hx, if_neg (by omega)]
        have hdiv : y.val / 2 = x.val / 2 := by
          have hlt : x.val + 1 < 2 * k := by omega
          rw [hy, Nat.mod_eq_of_lt hlt]; omega
        have heq : (⟨y.val / 2, by omega⟩ : Fin k) = ⟨x.val / 2, by omega⟩ := Fin.ext hdiv
        rw [heq]; exact h1 _
      · have hy_even : y.val % 2 = 0 := by
          by_cases hlt : x.val + 1 < 2 * k
          · rw [hy, Nat.mod_eq_of_lt hlt]; omega
          · have : x.val + 1 = 2 * k := by omega
            rw [hy, this, Nat.mod_self]
        rw [if_neg hx, if_pos hy_even]
        have hdiv : y.val / 2 = (x.val / 2 + 1) % k := by
          by_cases hlt : x.val + 1 < 2 * k
          · rw [hy, Nat.mod_eq_of_lt hlt]
            have : x.val / 2 + 1 < k := by omega
            rw [Nat.mod_eq_of_lt this]; omega
          · have hlast : x.val + 1 = 2 * k := by omega
            rw [hy, hlast, Nat.mod_self]
            have : x.val / 2 + 1 = k := by omega
            rw [this, Nat.mod_self]
        have heq : (⟨y.val / 2, by omega⟩ : Fin k) = ⟨(x.val / 2 + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext hdiv
        rw [heq]; exact h2 ⟨x.val / 2, by omega⟩
    rw [cycleGraph_adj_iff (by omega)] at hab
    rcases hab with h1' | h2'
    · exact (hstep b a h1').symm
    · exact hstep a b h2'
  exact ⟨⟨⟨f, fun h => hfadj _ _ h⟩, hfinj⟩⟩

private lemma alt_of_cycle {a b k : ℕ} (hk : 3 ≤ k)
    (G : SimpleGraph (Fin a ⊕ Fin b)) (hbip : IsBip G)
    (hcyc : cycleGraph (2 * k) ⊑ G) :
    ∃ (ux : Fin k → Fin a) (vy : Fin k → Fin b),
      Function.Injective ux ∧ Function.Injective vy ∧
      (∀ i : Fin k, G.Adj (Sum.inl (ux i)) (Sum.inr (vy i))) ∧
      (∀ i : Fin k, G.Adj (Sum.inr (vy i)) (Sum.inl (ux ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩))) := by
  haveI : NeZero (2 * k) := ⟨by omega⟩
  obtain ⟨c⟩ := hcyc
  have hstep : ∀ t : Fin (2 * k), G.Adj (c.toHom t) (c.toHom (t + 1)) := fun t =>
    c.toHom.map_rel ((cycleGraph_adj_iff (by omega) t (t + 1)).mpr (Or.inr (add_sub_cancel_left t 1)))
  -- Shift by `0` or `1` so `p 0` is `Sum.inl _`!
  have hex_shift : ∃ p : Fin (2 * k) → Fin a ⊕ Fin b, Function.Injective p ∧
      (∃ x0 : Fin a, p ⟨0, by omega⟩ = Sum.inl x0) ∧
      (∀ t : Fin (2 * k), G.Adj (p t) (p (t + 1))) := by
    cases h0 : c.toHom ⟨0, by omega⟩ with
    | inl x0 => exact ⟨c.toHom, c.injective, ⟨x0, h0⟩, hstep⟩
    | inr y0 =>
      have hadj0 := hstep ⟨0, by omega⟩
      rw [h0] at hadj0
      have hbp := hbip _ _ hadj0
      rcases hbp with ⟨hL, _⟩ | ⟨_, hL⟩
      · simp at hL
      · cases h1 : c.toHom (⟨0, by omega⟩ + 1) with
        | inl x0 =>
          refine ⟨fun t => c.toHom (t + 1), fun t1 t2 ht => add_right_cancel (c.injective ht),
            ⟨x0, h1⟩, fun t => ?_⟩
          have : t + 1 + 1 = (t + 1) + 1 := rfl
          exact hstep (t + 1)
        | inr y1 => rw [h1] at hL; simp at hL
  obtain ⟨p, hpinj, ⟨x0, hp0⟩, hpadj⟩ := hex_shift
  have hpar : ∀ t : ℕ, ∀ ht : t < 2 * k,
      (t % 2 = 0 → ∃ x : Fin a, p ⟨t, ht⟩ = Sum.inl x) ∧
      (t % 2 = 1 → ∃ y : Fin b, p ⟨t, ht⟩ = Sum.inr y) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨fun _ => ⟨x0, hp0⟩, fun h => by omega⟩
    | succ j ihj =>
      intro ht
      have hprev := ihj (by omega)
      have hadj : G.Adj (p ⟨j, by omega⟩) (p ⟨j + 1, ht⟩) := by
        have h1 : (⟨j, by omega⟩ : Fin (2 * k)) + 1 = ⟨j + 1, ht⟩ := by
          apply Fin.ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * k)]
          dsimp; rw [Nat.mod_eq_of_lt ht]
        rw [← h1]; exact hpadj ⟨j, by omega⟩
      have hbp := hbip _ _ hadj
      constructor
      · intro hev
        obtain ⟨y, hy⟩ := hprev.2 (by omega)
        rw [hy] at hbp
        rcases hbp with ⟨hL, _⟩ | ⟨_, hL⟩
        · simp at hL
        · cases hpj : p ⟨j + 1, ht⟩ with
          | inl x => exact ⟨x, rfl⟩
          | inr y' => rw [hpj] at hL; simp at hL
      · intro hodd
        obtain ⟨x, hx⟩ := hprev.1 (by omega)
        rw [hx] at hbp
        rcases hbp with ⟨_, hR⟩ | ⟨hR, _⟩
        · cases hpj : p ⟨j + 1, ht⟩ with
          | inl x' => rw [hpj] at hR; simp at hR
          | inr y => exact ⟨y, rfl⟩
        · simp at hR
  let ux : Fin k → Fin a := fun i => (hpar (2 * i.val) (by have := i.isLt; omega)).1 (by omega) |>.choose
  let vy : Fin k → Fin b := fun i => (hpar (2 * i.val + 1) (by have := i.isLt; omega)).2 (by omega) |>.choose
  have hux : ∀ i : Fin k, p ⟨2 * i.val, by have := i.isLt; omega⟩ = Sum.inl (ux i) :=
    fun i => ((hpar (2 * i.val) (by have := i.isLt; omega)).1 (by omega)).choose_spec
  have hvy : ∀ i : Fin k, p ⟨2 * i.val + 1, by have := i.isLt; omega⟩ = Sum.inr (vy i) :=
    fun i => ((hpar (2 * i.val + 1) (by have := i.isLt; omega)).2 (by omega)).choose_spec
  refine ⟨ux, vy, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 := congrArg Fin.val (hpinj ((hux i).trans ((congrArg Sum.inl hij).trans (hux j).symm)))
    dsimp at h1; exact Fin.ext (by omega)
  · intro i j hij
    have h1 := congrArg Fin.val (hpinj ((hvy i).trans ((congrArg Sum.inr hij).trans (hvy j).symm)))
    dsimp at h1; exact Fin.ext (by omega)
  · intro i
    have hi := i.isLt
    have h1 : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) + 1 = ⟨2 * i.val + 1, by omega⟩ := by
      apply Fin.ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * k)]
      dsimp; rw [Nat.mod_eq_of_lt (by omega : 2 * i.val + 1 < 2 * k)]
    have hadj := hpadj ⟨2 * i.val, by omega⟩
    rw [h1, hux i, hvy i] at hadj; exact hadj
  · intro i
    have hi := i.isLt
    have h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) + 1 =
        ⟨2 * ((i.val + 1) % k), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < k); omega⟩ := by
      apply Fin.ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * k)]
      dsimp
      by_cases hil : i.val + 1 < k
      · rw [Nat.mod_eq_of_lt hil, Nat.mod_eq_of_lt (by omega : 2 * i.val + 1 + 1 < 2 * k)]; omega
      · have heq : i.val + 1 = k := by omega
        rw [heq, Nat.mod_self, show 2 * i.val + 1 + 1 = 2 * k by omega, Nat.mod_self]
    have hadj := hpadj ⟨2 * i.val + 1, by omega⟩
    rw [h1, hvy i, hux ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩] at hadj; exact hadj

private lemma fin_mod_invariant_eq_univ {L : ℕ} (hL : 1 ≤ L) (A : Finset (Fin L))
    (hne : A.Nonempty)
    (hinv : ∀ i ∈ A, (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ A) :
    A = Finset.univ := by
  obtain ⟨i0, hi0⟩ := hne
  have hstep : ∀ t : ℕ, (⟨(i0.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ A := by
    intro t
    induction t with
    | zero =>
      have : (⟨(i0.val + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i0 :=
        Fin.ext (by simp [Nat.mod_eq_of_lt i0.isLt])
      rw [this]; exact hi0
    | succ s ih =>
      have h1 := hinv _ ih
      have heq : (⟨((i0.val + s) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i0.val + (s + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp
        rw [add_mod_left_eq, add_assoc]
      rw [← heq]; exact h1
  ext j; simp only [Finset.mem_univ, iff_true]
  have hj := hstep (j.val + L - i0.val)
  have heq : (⟨(i0.val + (j.val + L - i0.val)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j := by
    apply Fin.ext; dsimp
    have h1 : i0.val + (j.val + L - i0.val) = j.val + L := by have := i0.isLt; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  rw [← heq]; exact hj

private lemma fin_shift_inj {L s : ℕ} (hL : 1 ≤ L) :
    Function.Injective (fun i : Fin L => (⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩ : Fin L)) := by
  intro a b hab
  have hv : (a.val + s) % L = (b.val + s) % L := congrArg Fin.val hab
  have h1 : (a.val + s) % L = (a.val + s % L) % L := (add_mod_right_eq a.val s L).symm
  have h2 : (b.val + s) % L = (b.val + s % L) % L := (add_mod_right_eq b.val s L).symm
  rw [h1, h2] at hv
  have ha := a.isLt; have hb := b.isLt; have hs := Nat.mod_lt s (by omega : 0 < L)
  have hmod : ∀ u : ℕ, u < 2 * L → u % L = if u < L then u else u - L := by
    intro u hu
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod (a.val + s % L) (by omega), hmod (b.val + s % L) (by omega)] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

private lemma fin_shift_disj_card_le {L s : ℕ} (hL : 2 ≤ L) (A : Finset (Fin L))
    (hdisj : ∀ i ∈ A, (⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ A) :
    2 * A.card ≤ L := by
  let f : Fin L → Fin L := fun i => ⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩
  have hfinj : Function.Injective f := fin_shift_inj (by omega)
  have hd : Disjoint A (A.image f) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
    exact hdisj i hi hx
  have hle : (A ∪ A.image f).card ≤ L := by
    calc (A ∪ A.image f).card ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
      _ = L := by simp
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective A hfinj] at hle
  omega

private lemma fin_interval_sumset_card {L k : ℕ} (hL : 2 ≤ L) (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (A B : Finset (Fin L)) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hforb : ∀ i ∈ A, ∀ t : ℕ, t < k → (⟨(i.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ B) :
    A.card + B.card + (k - 1) ≤ L := by
  let U : ℕ → Finset (Fin L) := fun r =>
    Finset.univ.filter (fun x => ∃ i ∈ A, ∃ t : ℕ, t < r ∧ x.val = (i.val + t) % L)
  have hgrow : ∀ r : ℕ, 1 ≤ r → min L (A.card + (r - 1)) ≤ (U r).card := by
    intro r
    induction r with
    | zero => intro h; omega
    | succ s ihs =>
      intro _
      by_cases hs0 : s = 0
      · subst hs0
        have hU1 : U 1 = A := by
          ext x; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, t, ht, hx⟩
            have ht0 : t = 0 := by omega
            subst ht0; rw [add_zero, Nat.mod_eq_of_lt i.isLt] at hx
            have : x = i := Fin.ext hx; rw [this]; exact hi
          · intro hx; exact ⟨x, hx, 0, by omega, by rw [add_zero, Nat.mod_eq_of_lt x.isLt]⟩
        rw [hU1]; simp
      · have ih := ihs (by omega)
        have hsub : U s ⊆ U (s + 1) := by
          intro x hx
          obtain ⟨i, hi, t, ht, hxv⟩ := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, t, by omega, hxv⟩
        by_cases hall : U s = Finset.univ
        · have hUsp : U (s + 1) = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) (by rw [← hall]; exact hsub)
          rw [hUsp]; simp
        · have hne : (U s).Nonempty := by
            obtain ⟨a, ha⟩ := hAne
            exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, 0, by omega, by rw [add_zero, Nat.mod_eq_of_lt a.isLt]⟩⟩
          have hex_esc : ∃ x ∈ U s, (⟨(x.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ U s := by
            by_contra hno; push Not at hno
            exact hall (fin_mod_invariant_eq_univ (by omega) (U s) hne hno)
          obtain ⟨x, hxUs, hx1not⟩ := hex_esc
          obtain ⟨i, hi, t, ht, hxv⟩ := (Finset.mem_filter.mp hxUs).2
          have hx1in : (⟨(x.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ U (s + 1) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, t + 1, by omega, ?_⟩
            dsimp; rw [hxv, add_mod_left_eq, add_assoc]
          have hssub : insert (⟨(x.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) (U s) ⊆ U (s + 1) :=
            Finset.insert_subset hx1in hsub
          have hcard := Finset.card_le_card hssub
          rw [Finset.card_insert_of_notMem hx1not] at hcard
          omega
  have hdisj : Disjoint (U k) B := by
    rw [Finset.disjoint_left]; intro x hxU hxB
    obtain ⟨i, hi, t, ht, hxv⟩ := (Finset.mem_filter.mp hxU).2
    have heq : x = ⟨(i.val + t) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext hxv
    rw [heq] at hxB
    exact hforb i hi t ht hxB
  have hsum : (U k).card + B.card ≤ L := by
    calc (U k).card + B.card = (U k ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
      _ = L := by simp
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hBne
  have hUk := hgrow k hk1
  omega

private lemma fin_even_alt_parity {c : ℕ} (hc : 2 ≤ c) (hev : c % 2 = 0)
    (A : Finset (Fin c)) (hcard : A.card = c / 2)
    (hdisj : ∀ i ∈ A, (⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) ∉ A) :
    (∀ i : Fin c, i.val % 2 = 0 → i ∈ A) ∨ (∀ i : Fin c, i.val % 2 = 1 → i ∈ A) := by
  let f : Fin c → Fin c := fun i => ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩
  have hfinj : Function.Injective f := fin_shift_inj (by omega)
  have hd : Disjoint A (A.image f) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
    exact hdisj i hi hx
  have huniv : A ∪ A.image f = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective A hfinj, hcard]
    simp; omega
  have hflip : ∀ i : Fin c, i ∈ A ↔ f i ∉ A := by
    intro i
    constructor
    · exact hdisj i
    · intro hni
      have hmem : f i ∈ A ∪ A.image f := by rw [huniv]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp hmem with h | h
      · exact False.elim (hni h)
      · obtain ⟨j, hj, hfj⟩ := Finset.mem_image.mp h
        rw [← hfinj hfj]; exact hj
  have hstep2 : ∀ i : Fin c, i ∈ A → (⟨(i.val + 2) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) ∈ A := by
    intro i hi
    have h1 : f i ∉ A := (hflip i).mp hi
    have h2 : f (f i) ∈ A := by
      by_contra hnot
      exact h1 ((hflip (f i)).mpr hnot)
    have heq : f (f i) = ⟨(i.val + 2) % c, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp [f]
      rw [add_mod_left_eq, add_assoc]
    rw [← heq]; exact h2
  by_cases h0 : (⟨0, by omega⟩ : Fin c) ∈ A
  · left
    have hgen : ∀ q : ℕ, ∀ hq : 2 * q < c, (⟨2 * q, hq⟩ : Fin c) ∈ A := by
      intro q
      induction q with
      | zero => intro _; exact h0
      | succ r ihr =>
        intro hr
        have h1 := hstep2 ⟨2 * r, by omega⟩ (ihr (by omega))
        have heq : (⟨(2 * r + 2) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = ⟨2 * (r + 1), hr⟩ :=
          Fin.ext (by dsimp; rw [show 2 * r + 2 = 2 * (r + 1) by omega, Nat.mod_eq_of_lt hr])
        rw [← heq]; exact h1
    intro i hi
    have heq : i = ⟨2 * (i.val / 2), by have := i.isLt; omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]; exact hgen (i.val / 2) (by have := i.isLt; omega)
  · right
    have h1in : (⟨1, by omega⟩ : Fin c) ∈ A := by
      have hmem : (⟨0, by omega⟩ : Fin c) ∉ A := h0
      have : f ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by dsimp [f]; exact Nat.mod_eq_of_lt (by omega))
      by_contra h1n
      rw [← this] at h1n
      exact hmem ((hflip ⟨0, by omega⟩).mpr h1n)
    have hgen : ∀ q : ℕ, ∀ hq : 2 * q + 1 < c, (⟨2 * q + 1, hq⟩ : Fin c) ∈ A := by
      intro q
      induction q with
      | zero => intro _; exact h1in
      | succ r ihr =>
        intro hr
        have h1 := hstep2 ⟨2 * r + 1, by omega⟩ (ihr (by omega))
        have heq : (⟨(2 * r + 1 + 2) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = ⟨2 * (r + 1) + 1, hr⟩ :=
          Fin.ext (by dsimp; rw [show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega, Nat.mod_eq_of_lt hr])
        rw [← heq]; exact h1
    intro i hi
    have heq : i = ⟨2 * (i.val / 2) + 1, by have := i.isLt; omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]; exact hgen (i.val / 2) (by have := i.isLt; omega)


/-! ### Section 2: Sharp Hamiltonian `C_{2m}`-free edge bound (`bip_ham_no_C2m_bound`) -/


private lemma ham_no_C_2cm1_3chord {c : ℕ} (hc8 : 8 ≤ c)
    (H : SimpleGraph (Fin c ⊕ Fin c))
    (hno : ¬ (cycleGraph (2 * (c - 1)) ⊑ H))
    (ux vy : Fin c → Fin c) (hux : Function.Injective ux) (hvy : Function.Injective vy)
    (h1 : ∀ i : Fin c, H.Adj (Sum.inl (ux i)) (Sum.inr (vy i)))
    (h2 : ∀ i : Fin c, H.Adj (Sum.inr (vy i)) (Sum.inl (ux ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)))
    (d : ℕ)
    (hch1 : H.Adj (Sum.inl (ux ⟨(d + (c - 4)) % c, Nat.mod_lt _ (by omega)⟩))
      (Sum.inr (vy ⟨(d + (c - 1)) % c, Nat.mod_lt _ (by omega)⟩)))
    (hch2 : H.Adj (Sum.inl (ux ⟨(d + (c - 1)) % c, Nat.mod_lt _ (by omega)⟩))
      (Sum.inr (vy ⟨(d + (c - 4)) % c, Nat.mod_lt _ (by omega)⟩)))
    (hch3 : H.Adj (Sum.inl (ux ⟨(d + 1) % c, Nat.mod_lt _ (by omega)⟩))
      (Sum.inr (vy ⟨(d + (c - 2)) % c, Nat.mod_lt _ (by omega)⟩))) : False := by
  have hmod_inj : ∀ (base a b : ℕ), a < c → b < c → (base + a) % c = (base + b) % c → a = b := by
    intro base a b ha hb h
    have h1' := @fin_shift_inj c base (by omega) ⟨a, ha⟩ ⟨b, hb⟩ (by
      apply Fin.ext; dsimp; rw [add_comm a base, add_comm b base]; exact h)
    exact congrArg Fin.val h1'
  let U : Fin (c - 1) → Fin c ⊕ Fin c := fun t =>
    if ht1 : t.val ≤ c - 5 then Sum.inl (ux ⟨(d + (t.val + 1)) % c, Nat.mod_lt _ (by omega)⟩)
    else if ht2 : t.val = c - 4 then Sum.inl (ux ⟨(d + (c - 1)) % c, Nat.mod_lt _ (by omega)⟩)
    else if ht3 : t.val = c - 3 then Sum.inl (ux ⟨(d + (c - 3)) % c, Nat.mod_lt _ (by omega)⟩)
    else Sum.inl (ux ⟨(d + (c - 2)) % c, Nat.mod_lt _ (by omega)⟩)
  let V : Fin (c - 1) → Fin c ⊕ Fin c := fun t =>
    if ht1 : t.val ≤ c - 6 then Sum.inr (vy ⟨(d + (t.val + 1)) % c, Nat.mod_lt _ (by omega)⟩)
    else if ht2 : t.val = c - 5 then Sum.inr (vy ⟨(d + (c - 1)) % c, Nat.mod_lt _ (by omega)⟩)
    else if ht3 : t.val = c - 4 then Sum.inr (vy ⟨(d + (c - 4)) % c, Nat.mod_lt _ (by omega)⟩)
    else if ht4 : t.val = c - 3 then Sum.inr (vy ⟨(d + (c - 3)) % c, Nat.mod_lt _ (by omega)⟩)
    else Sum.inr (vy ⟨(d + (c - 2)) % c, Nat.mod_lt _ (by omega)⟩)
  apply hno
  refine cycle_of_alt (by omega) U V ?_ ?_ (fun _ _ h => by dsimp only [U, V] at h; split_ifs at h <;> cases h) ?_ ?_
  · intro a b hab
    let uIdx : Fin (c - 1) → ℕ := fun t =>
      if t.val ≤ c - 5 then t.val + 1 else if t.val = c - 4 then c - 1 else if t.val = c - 3 then c - 3 else c - 2
    have huEq : ∀ t, U t = Sum.inl (ux ⟨(d + uIdx t) % c, Nat.mod_lt _ (by omega)⟩) := fun t => by
      dsimp only [U, uIdx]; split_ifs <;> rfl
    rw [huEq a, huEq b] at hab
    have h' := congrArg Fin.val (hux (Sum.inl.inj hab)); dsimp at h'
    have ha := a.isLt; have hb := b.isLt
    have huLt : ∀ t : Fin (c - 1), uIdx t < c := fun t => by have := t.isLt; dsimp only [uIdx]; split_ifs <;> omega
    have heq := hmod_inj d (uIdx a) (uIdx b) (huLt a) (huLt b) h'
    dsimp only [uIdx] at heq; split_ifs at heq <;> exact Fin.ext (by omega)
  · intro a b hab
    let vIdx : Fin (c - 1) → ℕ := fun t =>
      if t.val ≤ c - 6 then t.val + 1 else if t.val = c - 5 then c - 1 else if t.val = c - 4 then c - 4 else if t.val = c - 3 then c - 3 else c - 2
    have hvEq : ∀ t, V t = Sum.inr (vy ⟨(d + vIdx t) % c, Nat.mod_lt _ (by omega)⟩) := fun t => by
      dsimp only [V, vIdx]; split_ifs <;> rfl
    rw [hvEq a, hvEq b] at hab
    have h' := congrArg Fin.val (hvy (Sum.inr.inj hab)); dsimp at h'
    have ha := a.isLt; have hb := b.isLt
    have hvLt : ∀ t : Fin (c - 1), vIdx t < c := fun t => by have := t.isLt; dsimp only [vIdx]; split_ifs <;> omega
    have heq := hmod_inj d (vIdx a) (vIdx b) (hvLt a) (hvLt b) h'
    dsimp only [vIdx] at heq; split_ifs at heq <;> exact Fin.ext (by omega)
  · intro t; dsimp only [U, V]
    have htlt := t.isLt
    by_cases h1t : t.val ≤ c - 6
    · rw [dif_pos (by omega), dif_pos h1t]; exact h1 _
    · by_cases h2t : t.val = c - 5
      · rw [dif_pos (by omega), dif_neg h1t, dif_pos h2t]
        have hidx : (⟨(d + (t.val + 1)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
            ⟨(d + (c - 4)) % c, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; rw [h2t, show c - 5 + 1 = c - 4 by omega])
        rw [hidx]; exact hch1
      · by_cases h3t : t.val = c - 4
        · rw [dif_neg (by omega), dif_pos h3t, dif_neg h1t, dif_neg h2t, dif_pos h3t]; exact hch2
        · by_cases h4t : t.val = c - 3
          · rw [dif_neg (by omega), dif_neg h3t, dif_pos h4t, dif_neg h1t, dif_neg h2t, dif_neg h3t, dif_pos h4t]; exact h1 _
          · rw [dif_neg (by omega), dif_neg h3t, dif_neg h4t, dif_neg h1t, dif_neg h2t, dif_neg h3t, dif_neg h4t]; exact h1 _
  · intro t; dsimp only [U, V]
    have htlt := t.isLt
    by_cases h1t : t.val ≤ c - 6
    · rw [dif_pos h1t]
      have hmod : (t.val + 1) % (c - 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [dif_pos (by omega)]
      have hidx : (⟨(d + ((t.val + 1) % (c - 1) + 1)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
          ⟨((d + (t.val + 1)) % c + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [hmod, add_mod_left_eq]; exact congrArg (· % _) (by omega)
      rw [hidx]; exact h2 _
    · by_cases h2t : t.val = c - 5
      · rw [dif_neg h1t, dif_pos h2t]
        have hmod : (t.val + 1) % (c - 1) = c - 4 := by rw [h2t, show c - 5 + 1 = c - 4 by omega]; exact Nat.mod_eq_of_lt (by omega)
        rw [dif_neg (by omega), dif_pos hmod]; exact (h1 _).symm
      · by_cases h3t : t.val = c - 4
        · rw [dif_neg h1t, dif_neg h2t, dif_pos h3t]
          have hmod : (t.val + 1) % (c - 1) = c - 3 := by rw [h3t, show c - 4 + 1 = c - 3 by omega]; exact Nat.mod_eq_of_lt (by omega)
          rw [dif_neg (by omega), dif_neg (by omega), dif_pos hmod]
          have hidx : (⟨(d + (c - 3)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
              ⟨((d + (c - 4)) % c + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp; rw [add_mod_left_eq, show d + (c - 4) + 1 = d + (c - 3) by omega]
          rw [hidx]; exact h2 _
        · by_cases h4t : t.val = c - 3
          · rw [dif_neg h1t, dif_neg h2t, dif_neg h3t, dif_pos h4t]
            have hmod : (t.val + 1) % (c - 1) = c - 2 := by rw [h4t, show c - 3 + 1 = c - 2 by omega]; exact Nat.mod_eq_of_lt (by omega)
            rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            have hidx : (⟨(d + (c - 2)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
                ⟨((d + (c - 3)) % c + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; rw [add_mod_left_eq, show d + (c - 3) + 1 = d + (c - 2) by omega]
            rw [hidx]; exact h2 _
          · rw [dif_neg h1t, dif_neg h2t, dif_neg h3t, dif_neg h4t]
            have htl : t.val = c - 2 := by omega
            have hmod : (t.val + 1) % (c - 1) = 0 := by rw [htl, show c - 2 + 1 = c - 1 by omega, Nat.mod_self]
            rw [dif_pos (by omega)]
            have hidx : (⟨(d + ((t.val + 1) % (c - 1) + 1)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
                ⟨(d + 1) % c, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; rw [hmod])
            rw [hidx]; exact hch3.symm


private lemma ham_no_C_2cm1_ruleA {c : ℕ} (hc : 6 ≤ c)
    (H : SimpleGraph (Fin c ⊕ Fin c))
    (hno : ¬ (cycleGraph (2 * (c - 1)) ⊑ H))
    (ux vy : Fin c → Fin c) (hux : Function.Injective ux) (hvy : Function.Injective vy)
    (h1 : ∀ i : Fin c, H.Adj (Sum.inl (ux i)) (Sum.inr (vy i)))
    (h2 : ∀ i : Fin c, H.Adj (Sum.inr (vy i)) (Sum.inl (ux ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)))
    (s : Fin c) (hs2 : 2 ≤ s.val) (hsc : s.val ≤ c - 3)
    (i : Fin c)
    (hch1 : H.Adj (Sum.inl (ux i)) (Sum.inr (vy ⟨(i.val + s.val) % c, Nat.mod_lt _ (by omega)⟩)))
    (hch2_raw : H.Adj (Sum.inl (ux ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
      (Sum.inr (vy ⟨((i.val + 1) % c + s.val) % c, Nat.mod_lt _ (by omega)⟩))) : False := by
  have hmod_inj : ∀ (base a b : ℕ), a < c → b < c → (base + a) % c = (base + b) % c → a = b := by
    intro base a b ha hb h
    have h1' := @fin_shift_inj c base (by omega) ⟨a, ha⟩ ⟨b, hb⟩ (by
      apply Fin.ext; dsimp; rw [add_comm a base, add_comm b base]; exact h)
    exact congrArg Fin.val h1'
  have hch2 : H.Adj (Sum.inl (ux ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
      (Sum.inr (vy ⟨(i.val + s.val + 1) % c, Nat.mod_lt _ (by omega)⟩)) := by
    have h' := hch2_raw
    have hidx : (⟨((i.val + 1) % c + s.val) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
        ⟨(i.val + s.val + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp; rw [add_mod_left_eq]; ring_nf
    rw [hidx] at h'; exact h'
  let U : Fin (c - 1) → Fin c ⊕ Fin c := fun t =>
    if ht0 : t.val = 0 then Sum.inl (ux i)
    else if hts : t.val ≤ s.val then Sum.inl (ux ⟨(i.val + (s.val + 1 - t.val)) % c, Nat.mod_lt _ (by omega)⟩)
    else Sum.inl (ux ⟨(i.val + (t.val + 1)) % c, Nat.mod_lt _ (by omega)⟩)
  let V : Fin (c - 1) → Fin c ⊕ Fin c := fun t =>
    if hts : t.val < s.val then Sum.inr (vy ⟨(i.val + (s.val - t.val)) % c, Nat.mod_lt _ (by omega)⟩)
    else Sum.inr (vy ⟨(i.val + (t.val + 1)) % c, Nat.mod_lt _ (by omega)⟩)
  apply hno
  refine cycle_of_alt (by omega) U V ?_ ?_ (fun _ _ h => by dsimp only [U, V] at h; split_ifs at h <;> cases h) ?_ ?_
  · intro a b hab; dsimp only [U] at hab
    have ha := a.isLt; have hb := b.isLt
    have hx0 : (i.val + 0) % c = i.val := by rw [add_zero, Nat.mod_eq_of_lt i.isLt]
    split_ifs at hab with ha0 hb0 hbs has hb0' hbs' ha0' hbs''
    · exact Fin.ext (by omega)
    · have h' := congrArg Fin.val (hux (Sum.inl.inj hab)); dsimp at h'
      have := hmod_inj i.val 0 (s.val + 1 - b.val) (by omega) (by omega) (by rw [hx0]; exact h'); omega
    · have h' := congrArg Fin.val (hux (Sum.inl.inj hab)); dsimp at h'
      have := hmod_inj i.val 0 (b.val + 1) (by omega) (by omega) (by rw [hx0]; exact h'); omega
    · have h' := congrArg Fin.val (hux (Sum.inl.inj hab)); dsimp at h'
      have := hmod_inj i.val (s.val + 1 - a.val) 0 (by omega) (by omega) (by rw [hx0]; exact h'); omega
    · have h' := congrArg Fin.val (hux (Sum.inl.inj hab)); dsimp at h'
      have := hmod_inj i.val (s.val + 1 - a.val) (s.val + 1 - b.val) (by omega) (by omega) h'; exact Fin.ext (by omega)
    · have h' := congrArg Fin.val (hux (Sum.inl.inj hab)); dsimp at h'
      have := hmod_inj i.val (s.val + 1 - a.val) (b.val + 1) (by omega) (by omega) h'; omega
    · have h' := congrArg Fin.val (hux (Sum.inl.inj hab)); dsimp at h'
      have := hmod_inj i.val (a.val + 1) 0 (by omega) (by omega) (by rw [hx0]; exact h'); omega
    · have h' := congrArg Fin.val (hux (Sum.inl.inj hab)); dsimp at h'
      have := hmod_inj i.val (a.val + 1) (s.val + 1 - b.val) (by omega) (by omega) h'; omega
    · have h' := congrArg Fin.val (hux (Sum.inl.inj hab)); dsimp at h'
      have := hmod_inj i.val (a.val + 1) (b.val + 1) (by omega) (by omega) h'; exact Fin.ext (by omega)
  · intro a b hab; dsimp only [V] at hab
    have ha := a.isLt; have hb := b.isLt
    split_ifs at hab with ha' hb' hb'
    · have h' := congrArg Fin.val (hvy (Sum.inr.inj hab)); dsimp at h'
      have := hmod_inj i.val (s.val - a.val) (s.val - b.val) (by omega) (by omega) h'; exact Fin.ext (by omega)
    · have h' := congrArg Fin.val (hvy (Sum.inr.inj hab)); dsimp at h'
      have := hmod_inj i.val (s.val - a.val) (b.val + 1) (by omega) (by omega) h'; omega
    · have h' := congrArg Fin.val (hvy (Sum.inr.inj hab)); dsimp at h'
      have := hmod_inj i.val (a.val + 1) (s.val - b.val) (by omega) (by omega) h'; omega
    · have h' := congrArg Fin.val (hvy (Sum.inr.inj hab)); dsimp at h'
      have := hmod_inj i.val (a.val + 1) (b.val + 1) (by omega) (by omega) h'; exact Fin.ext (by omega)
  · intro t; dsimp only [U, V]
    have htlt := t.isLt
    by_cases ht0 : t.val = 0
    · rw [dif_pos ht0, dif_pos (by omega)]
      have hidx : (⟨(i.val + (s.val - t.val)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
          ⟨(i.val + s.val) % c, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; rw [ht0, Nat.sub_zero])
      rw [hidx]; exact hch1
    · by_cases hts1 : t.val < s.val
      · rw [dif_neg ht0, dif_pos (by omega), dif_pos hts1]
        have hidx : (⟨(i.val + (s.val + 1 - t.val)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
            ⟨((i.val + (s.val - t.val)) % c + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp
          rw [add_mod_left_eq, show i.val + (s.val - t.val) + 1 = i.val + (s.val + 1 - t.val) by omega]
        rw [hidx]; exact (h2 ⟨_, Nat.mod_lt _ (by omega)⟩).symm
      · by_cases hts2 : t.val = s.val
        · rw [dif_neg ht0, dif_pos (by omega), dif_neg hts1]
          have hidx1 : (⟨(i.val + (s.val + 1 - t.val)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
              ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; rw [hts2, Nat.add_sub_cancel_left])
          have hidx2 : (⟨(i.val + (t.val + 1)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
              ⟨(i.val + s.val + 1) % c, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; rw [hts2, add_assoc])
          rw [hidx1, hidx2]; exact hch2
        · rw [dif_neg ht0, dif_neg (by omega), dif_neg hts1]; exact h1 _
  · intro t; dsimp only [U, V]
    have htlt := t.isLt
    by_cases hts : t.val < s.val
    · rw [dif_pos hts]
      have hmod : (t.val + 1) % (c - 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [dif_neg (by omega), dif_pos (by omega)]
      have hidx : (⟨(i.val + (s.val + 1 - (t.val + 1) % (c - 1))) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
          ⟨(i.val + (s.val - t.val)) % c, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [hmod, show s.val + 1 - (t.val + 1) = s.val - t.val by omega]
      rw [hidx]; exact (h1 _).symm
    · by_cases htl : t.val = c - 2
      · rw [dif_neg hts]
        have hmod : (t.val + 1) % (c - 1) = 0 := by rw [htl, show c - 2 + 1 = c - 1 by omega, Nat.mod_self]
        rw [dif_pos hmod]
        have hidx : i = ⟨((i.val + (t.val + 1)) % c + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp
          rw [add_mod_left_eq, htl,
            show i.val + (c - 2 + 1) + 1 = i.val + c by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        conv_rhs => rw [hidx]
        exact h2 _
      · rw [dif_neg hts]
        have hmod : (t.val + 1) % (c - 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [dif_neg (by omega), dif_neg (by omega)]
        have hidx : (⟨(i.val + ((t.val + 1) % (c - 1) + 1)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
            ⟨((i.val + (t.val + 1)) % c + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [hmod, add_mod_left_eq]; exact congrArg (· % _) (by omega)
        rw [hidx]; exact h2 _


private lemma ham_no_C_2cm1_ruleB {c : ℕ} (hc : 6 ≤ c)
    (H : SimpleGraph (Fin c ⊕ Fin c))
    (hno : ¬ (cycleGraph (2 * (c - 1)) ⊑ H))
    (ux vy : Fin c → Fin c) (hux : Function.Injective ux) (hvy : Function.Injective vy)
    (h1 : ∀ i : Fin c, H.Adj (Sum.inl (ux i)) (Sum.inr (vy i)))
    (h2 : ∀ i : Fin c, H.Adj (Sum.inr (vy i)) (Sum.inl (ux ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)))
    (i : Fin c)
    (hch1 : H.Adj (Sum.inl (ux i)) (Sum.inr (vy ⟨(i.val + 3) % c, Nat.mod_lt _ (by omega)⟩)))
    (hch2_raw : H.Adj (Sum.inl (ux ⟨(i.val + 4) % c, Nat.mod_lt _ (by omega)⟩))
      (Sum.inr (vy ⟨((i.val + 4) % c + (c - 3)) % c, Nat.mod_lt _ (by omega)⟩))) : False := by
  have hmod_inj : ∀ (base a b : ℕ), a < c → b < c → (base + a) % c = (base + b) % c → a = b := by
    intro base a b ha hb h
    have h1' := @fin_shift_inj c base (by omega) ⟨a, ha⟩ ⟨b, hb⟩ (by
      apply Fin.ext; dsimp; rw [add_comm a base, add_comm b base]; exact h)
    exact congrArg Fin.val h1'
  have hch2 : H.Adj (Sum.inl (ux ⟨(i.val + 4) % c, Nat.mod_lt _ (by omega)⟩))
      (Sum.inr (vy ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)) := by
    have h' := hch2_raw
    have hidx : (⟨((i.val + 4) % c + (c - 3)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
        ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp
      rw [add_mod_left_eq,
        show i.val + 4 + (c - 3) = (i.val + 1) + c by omega, Nat.add_mod_right]
    rw [hidx] at h'; exact h'
  let U : Fin (c - 1) → Fin c ⊕ Fin c := fun t =>
    if ht0 : t.val = 0 then Sum.inl (ux i)
    else if ht1 : t.val = 1 then Sum.inl (ux ⟨(i.val + 3) % c, Nat.mod_lt _ (by omega)⟩)
    else if ht2 : t.val = 2 then Sum.inl (ux ⟨(i.val + 2) % c, Nat.mod_lt _ (by omega)⟩)
    else Sum.inl (ux ⟨(i.val + (t.val + 1)) % c, Nat.mod_lt _ (by omega)⟩)
  let V : Fin (c - 1) → Fin c ⊕ Fin c := fun t =>
    if ht0 : t.val = 0 then Sum.inr (vy ⟨(i.val + 3) % c, Nat.mod_lt _ (by omega)⟩)
    else if ht1 : t.val = 1 then Sum.inr (vy ⟨(i.val + 2) % c, Nat.mod_lt _ (by omega)⟩)
    else if ht2 : t.val = 2 then Sum.inr (vy ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)
    else Sum.inr (vy ⟨(i.val + (t.val + 1)) % c, Nat.mod_lt _ (by omega)⟩)
  apply hno
  refine cycle_of_alt (by omega) U V ?_ ?_ (fun _ _ h => by dsimp only [U, V] at h; split_ifs at h <;> cases h) ?_ ?_
  · intro a b hab; dsimp only [U] at hab
    have ha := a.isLt; have hb := b.isLt
    have hx0 : (i.val + 0) % c = i.val := by rw [add_zero, Nat.mod_eq_of_lt i.isLt]
    split_ifs at hab <;> first
      | exact Fin.ext (by omega)
      | (have h' := congrArg Fin.val (hux (Sum.inl.inj hab)); dsimp at h';
         first
           | (have := hmod_inj i.val 0 3 (by omega) (by omega) (by rw [hx0]; exact h'); omega)
           | (have := hmod_inj i.val 0 2 (by omega) (by omega) (by rw [hx0]; exact h'); omega)
           | (have := hmod_inj i.val 0 (b.val + 1) (by omega) (by omega) (by rw [hx0]; exact h'); omega)
           | (have := hmod_inj i.val 3 0 (by omega) (by omega) (by rw [hx0]; exact h'); omega)
           | (have := hmod_inj i.val 3 2 (by omega) (by omega) h'; omega)
           | (have := hmod_inj i.val 3 (b.val + 1) (by omega) (by omega) h'; omega)
           | (have := hmod_inj i.val 2 0 (by omega) (by omega) (by rw [hx0]; exact h'); omega)
           | (have := hmod_inj i.val 2 3 (by omega) (by omega) h'; omega)
           | (have := hmod_inj i.val 2 (b.val + 1) (by omega) (by omega) h'; omega)
           | (have := hmod_inj i.val (a.val + 1) 0 (by omega) (by omega) (by rw [hx0]; exact h'); omega)
           | (have := hmod_inj i.val (a.val + 1) 3 (by omega) (by omega) h'; omega)
           | (have := hmod_inj i.val (a.val + 1) 2 (by omega) (by omega) h'; omega)
           | (have := hmod_inj i.val (a.val + 1) (b.val + 1) (by omega) (by omega) h'; exact Fin.ext (by omega)))
  · intro a b hab; dsimp only [V] at hab
    have ha := a.isLt; have hb := b.isLt
    split_ifs at hab <;> first
      | exact Fin.ext (by omega)
      | (have h' := congrArg Fin.val (hvy (Sum.inr.inj hab)); dsimp at h';
         first
           | (have := hmod_inj i.val 3 2 (by omega) (by omega) h'; omega)
           | (have := hmod_inj i.val 3 1 (by omega) (by omega) h'; omega)
           | (have := hmod_inj i.val 3 (b.val + 1) (by omega) (by omega) h'; omega)
           | (have := hmod_inj i.val 2 3 (by omega) (by omega) h'; omega)
           | (have := hmod_inj i.val 2 1 (by omega) (by omega) h'; omega)
           | (have := hmod_inj i.val 2 (b.val + 1) (by omega) (by omega) h'; omega)
           | (have := hmod_inj i.val 1 3 (by omega) (by omega) h'; omega)
           | (have := hmod_inj i.val 1 2 (by omega) (by omega) h'; omega)
           | (have := hmod_inj i.val 1 (b.val + 1) (by omega) (by omega) h'; omega)
           | (have := hmod_inj i.val (a.val + 1) 3 (by omega) (by omega) h'; omega)
           | (have := hmod_inj i.val (a.val + 1) 2 (by omega) (by omega) h'; omega)
           | (have := hmod_inj i.val (a.val + 1) 1 (by omega) (by omega) h'; omega)
           | (have := hmod_inj i.val (a.val + 1) (b.val + 1) (by omega) (by omega) h'; exact Fin.ext (by omega)))
  · intro t; dsimp only [U, V]
    have htlt := t.isLt
    by_cases ht0 : t.val = 0
    · rw [dif_pos ht0, dif_pos ht0]; exact hch1
    · by_cases ht1 : t.val = 1
      · rw [dif_neg ht0, dif_pos ht1, dif_neg ht0, dif_pos ht1]
        have hidx : (⟨(i.val + 3) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
            ⟨((i.val + 2) % c + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [add_mod_left_eq]
        rw [hidx]; exact (h2 ⟨_, Nat.mod_lt _ (by omega)⟩).symm
      · by_cases ht2 : t.val = 2
        · rw [dif_neg ht0, dif_neg ht1, dif_pos ht2, dif_neg ht0, dif_neg ht1, dif_pos ht2]
          have hidx : (⟨(i.val + 2) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
              ⟨((i.val + 1) % c + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp; rw [add_mod_left_eq]
          rw [hidx]; exact (h2 ⟨_, Nat.mod_lt _ (by omega)⟩).symm
        · rw [dif_neg ht0, dif_neg ht1, dif_neg ht2, dif_neg ht0, dif_neg ht1, dif_neg ht2]; exact h1 _
  · intro t; dsimp only [U, V]
    have htlt := t.isLt
    by_cases ht0 : t.val = 0
    · rw [dif_pos ht0]
      have hmod : (t.val + 1) % (c - 1) = 1 := by rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
      rw [dif_neg (by omega), dif_pos hmod]; exact (h1 _).symm
    · by_cases ht1 : t.val = 1
      · rw [dif_neg ht0, dif_pos ht1]
        have hmod : (t.val + 1) % (c - 1) = 2 := by rw [ht1]; exact Nat.mod_eq_of_lt (by omega)
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos hmod]; exact (h1 _).symm
      · by_cases ht2 : t.val = 2
        · rw [dif_neg ht0, dif_neg ht1, dif_pos ht2]
          have hmod : (t.val + 1) % (c - 1) = 3 := by rw [ht2]; exact Nat.mod_eq_of_lt (by omega)
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          have hidx : (⟨(i.val + ((t.val + 1) % (c - 1) + 1)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
              ⟨(i.val + 4) % c, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; rw [hmod])
          rw [hidx]; exact hch2.symm
        · by_cases htl : t.val = c - 2
          · rw [dif_neg ht0, dif_neg ht1, dif_neg ht2]
            have hmod : (t.val + 1) % (c - 1) = 0 := by rw [htl, show c - 2 + 1 = c - 1 by omega, Nat.mod_self]
            rw [dif_pos hmod]
            have hidx : i = ⟨((i.val + (t.val + 1)) % c + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp
              rw [add_mod_left_eq, htl,
                show i.val + (c - 2 + 1) + 1 = i.val + c by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            conv_rhs => rw [hidx]
            exact h2 _
          · rw [dif_neg ht0, dif_neg ht1, dif_neg ht2]
            have hmod : (t.val + 1) % (c - 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            have hidx : (⟨(i.val + ((t.val + 1) % (c - 1) + 1)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
                ⟨((i.val + (t.val + 1)) % c + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; rw [hmod, add_mod_left_eq]; exact congrArg (· % _) (by omega)
            rw [hidx]; exact h2 _

private lemma ham_no_C_2cm1 {c : ℕ} (hc : 6 ≤ c)
    (H : SimpleGraph (Fin c ⊕ Fin c)) (hbip : IsBip H)
    (hham : cycleGraph (2 * c) ⊑ H)
    (hno : ¬ (cycleGraph (2 * (c - 1)) ⊑ H)) :
    bipEdges H ≤ c * c / 2 - 1 := by
  obtain ⟨ux, vy, hux, hvy, h1, h2⟩ := alt_of_cycle (by omega) H hbip hham
  -- Shift-sets `A s = {i : Fin c | H.Adj (inl (ux i)) (inr (vy ((i + s) % c)))}`
  let A : Fin c → Finset (Fin c) := fun s =>
    Finset.univ.filter (fun i : Fin c =>
      H.Adj (Sum.inl (ux i)) (Sum.inr (vy ⟨(i.val + s.val) % c, Nat.mod_lt _ (by omega)⟩)))
  -- Total edges = `∑ s : Fin c, (A s).card`
  have hed_sum : bipEdges H = ∑ s : Fin c, (A s).card := by
    unfold bipEdges
    have hbij : (Finset.univ.filter fun p : Fin c × Fin c => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
        (Finset.univ.filter fun p : Fin c × Fin c =>
          H.Adj (Sum.inl (ux p.1)) (Sum.inr (vy ⟨(p.1.val + p.2.val) % c, Nat.mod_lt _ (by omega)⟩))).card := by
      apply Finset.card_bij (fun p _ =>
        let i := (Finite.injective_iff_surjective.mp hux p.1).choose
        let j := (Finite.injective_iff_surjective.mp hvy p.2).choose
        (i, ⟨(j.val + c - i.val) % c, Nat.mod_lt _ (by omega)⟩))
      · intro ⟨x, y⟩ hp
        have hadj := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        set i := (Finite.injective_iff_surjective.mp hux x).choose
        set j := (Finite.injective_iff_surjective.mp hvy y).choose
        have hi : ux i = x := (Finite.injective_iff_surjective.mp hux x).choose_spec
        have hj : vy j = y := (Finite.injective_iff_surjective.mp hvy y).choose_spec
        have hidx : (⟨(i.val + (j.val + c - i.val) % c) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = j := by
          apply Fin.ext; dsimp
          rw [add_mod_right_eq,
            show i.val + (j.val + c - i.val) = j.val + c by have := i.isLt; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        rw [hi, hidx, hj]; exact hadj
      · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
        set i1 := (Finite.injective_iff_surjective.mp hux x1).choose
        set j1 := (Finite.injective_iff_surjective.mp hvy y1).choose
        set i2 := (Finite.injective_iff_surjective.mp hux x2).choose
        set j2 := (Finite.injective_iff_surjective.mp hvy y2).choose
        have hi1 : ux i1 = x1 := (Finite.injective_iff_surjective.mp hux x1).choose_spec
        have hj1 : vy j1 = y1 := (Finite.injective_iff_surjective.mp hvy y1).choose_spec
        have hi2 : ux i2 = x2 := (Finite.injective_iff_surjective.mp hux x2).choose_spec
        have hj2 : vy j2 = y2 := (Finite.injective_iff_surjective.mp hvy y2).choose_spec
        have hieq : i1 = i2 := congrArg Prod.fst heq
        have hseq : (j1.val + c - i1.val) % c = (j2.val + c - i2.val) % c := congrArg (fun p => p.2.val) heq
        rw [hieq] at hseq
        have hjeq : j1 = j2 := by
          have hj1' := congrArg (fun t => (i2.val + t) % c) hseq
          have hl : (i2.val + (j1.val + c - i2.val) % c) % c = j1.val := by
            rw [add_mod_right_eq,
              show i2.val + (j1.val + c - i2.val) = j1.val + c by have := i2.isLt; omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j1.isLt]
          have hr : (i2.val + (j2.val + c - i2.val) % c) % c = j2.val := by
            rw [add_mod_right_eq,
              show i2.val + (j2.val + c - i2.val) = j2.val + c by have := i2.isLt; omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j2.isLt]
          rw [hl, hr] at hj1'; exact Fin.ext hj1'
        rw [← hi1, ← hi2, ← hj1, ← hj2, hieq, hjeq]
      · intro ⟨i, s⟩ hq
        refine ⟨(ux i, vy ⟨(i.val + s.val) % c, Nat.mod_lt _ (by omega)⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, ?_⟩
        set i' := (Finite.injective_iff_surjective.mp hux (ux i)).choose
        set j' := (Finite.injective_iff_surjective.mp hvy (vy ⟨(i.val + s.val) % c, Nat.mod_lt _ (by omega)⟩)).choose
        have hi' : i' = i := hux (Finite.injective_iff_surjective.mp hux (ux i)).choose_spec
        have hj' : j' = ⟨(i.val + s.val) % c, Nat.mod_lt _ (by omega)⟩ :=
          hvy (Finite.injective_iff_surjective.mp hvy (vy ⟨(i.val + s.val) % c, Nat.mod_lt _ (by omega)⟩)).choose_spec
        apply Prod.ext
        · exact hi'
        · apply Fin.ext; dsimp; rw [hi', hj']; dsimp
          have h1' : (i.val + s.val) % c + c - i.val =
              if i.val + s.val < c then s.val + c else s.val := by
            have := i.isLt; have := s.isLt
            split_ifs with hlt
            · rw [Nat.mod_eq_of_lt hlt]; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          rw [h1']
          split_ifs
          · rw [Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
          · rw [Nat.mod_eq_of_lt s.isLt]
    rw [hbij]
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [A, Finset.card_filter]
  -- Helper: injectivity of `t |-> (base + t) % c` on `Fin (c - 1)` (actually any `a, b < c`, `(d + a) % c = (d + b) % c -> a = b`)
  have hmod_inj : ∀ (d a b : ℕ), a < c → b < c → (d + a) % c = (d + b) % c → a = b := by
    intro d a b ha hb h
    have h1 := @fin_shift_inj c d (by omega) ⟨a, ha⟩ ⟨b, hb⟩ (by
      apply Fin.ext; dsimp; rw [add_comm a d, add_comm b d]; exact h)
    exact congrArg Fin.val h1
  -- Rule 0a: `A 1 = ∅`
  have hA1 : (A ⟨1, by omega⟩).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hch : H.Adj (Sum.inl (ux i)) (Sum.inr (vy ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)) :=
      (Finset.mem_filter.mp hi).2
    let U : Fin (c - 1) → Fin c ⊕ Fin c := fun t => Sum.inl (ux ⟨(i.val + 2 + t.val) % c, Nat.mod_lt _ (by omega)⟩)
    let V : Fin (c - 1) → Fin c ⊕ Fin c := fun t =>
      if ht : t.val < c - 2 then Sum.inr (vy ⟨(i.val + 2 + t.val) % c, Nat.mod_lt _ (by omega)⟩)
      else Sum.inr (vy ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)
    apply hno
    refine cycle_of_alt (by omega) U V ?_ ?_ (fun _ _ h => by dsimp only [U, V] at h; split_ifs at h <;> cases h) ?_ ?_
    · intro a b hab
      have h' := congrArg Fin.val (hux (Sum.inl.inj hab)); dsimp at h'
      have ha := a.isLt; have hb := b.isLt
      exact Fin.ext (hmod_inj (i.val + 2) a.val b.val (by omega) (by omega) h')
    · intro a b hab; dsimp only [V] at hab
      have ha := a.isLt; have hb := b.isLt
      split_ifs at hab with ha' hb' hb'
      · have h' := congrArg Fin.val (hvy (Sum.inr.inj hab)); dsimp at h'
        exact Fin.ext (hmod_inj (i.val + 2) a.val b.val (by omega) (by omega) h')
      · have h' := congrArg Fin.val (hvy (Sum.inr.inj hab)); dsimp at h'
        have := hmod_inj (i.val + 1) (a.val + 1) 0 (by omega) (by omega) (by rw [add_zero, show i.val + 1 + (a.val + 1) = i.val + 2 + a.val by omega]; exact h')
        omega
      · have h' := congrArg Fin.val (hvy (Sum.inr.inj hab)); dsimp at h'
        have := hmod_inj (i.val + 1) 0 (b.val + 1) (by omega) (by omega) (by rw [add_zero, show i.val + 1 + (b.val + 1) = i.val + 2 + b.val by omega]; exact h')
        omega
      · exact Fin.ext (by omega)
    · intro t; dsimp only [U, V]
      have htlt := t.isLt
      split_ifs with ht
      · exact h1 _
      · have hteq : t.val = c - 2 := by omega
        have hidx : (⟨(i.val + 2 + t.val) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = i := by
          apply Fin.ext; dsimp; rw [hteq, show i.val + 2 + (c - 2) = i.val + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        rw [hidx]; exact hch
    · intro t; dsimp only [U, V]
      have htlt := t.isLt
      split_ifs with ht
      · have hmod : (t.val + 1) % (c - 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hidx : (⟨(i.val + 2 + (t.val + 1) % (c - 1)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
            ⟨((i.val + 2 + t.val) % c + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [hmod, add_mod_left_eq]; exact congrArg (· % _) (by omega)
        rw [hidx]; exact h2 _
      · have hteq : t.val = c - 2 := by omega
        have hmod : (t.val + 1) % (c - 1) = 0 := by rw [hteq, show c - 2 + 1 = c - 1 by omega, Nat.mod_self]
        have hidx : (⟨(i.val + 2 + (t.val + 1) % (c - 1)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
            ⟨((i.val + 1) % c + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [hmod, add_zero, add_mod_left_eq]
        rw [hidx]; exact h2 _
  -- Rule 0b: `A (c - 2) = ∅`
  have hAcm2 : (A ⟨c - 2, by omega⟩).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hch : H.Adj (Sum.inl (ux i)) (Sum.inr (vy ⟨(i.val + (c - 2)) % c, Nat.mod_lt _ (by omega)⟩)) :=
      (Finset.mem_filter.mp hi).2
    let U : Fin (c - 1) → Fin c ⊕ Fin c := fun t => Sum.inl (ux ⟨(i.val + t.val) % c, Nat.mod_lt _ (by omega)⟩)
    let V : Fin (c - 1) → Fin c ⊕ Fin c := fun t => Sum.inr (vy ⟨(i.val + t.val) % c, Nat.mod_lt _ (by omega)⟩)
    apply hno
    refine cycle_of_alt (by omega) U V ?_ ?_ (fun _ _ h => by cases h) (fun t => h1 _) ?_
    · intro a b hab
      have h' := congrArg Fin.val (hux (Sum.inl.inj hab)); dsimp at h'
      exact Fin.ext (hmod_inj i.val a.val b.val (by have := a.isLt; omega) (by have := b.isLt; omega) h')
    · intro a b hab
      have h' := congrArg Fin.val (hvy (Sum.inr.inj hab)); dsimp at h'
      exact Fin.ext (hmod_inj i.val a.val b.val (by have := a.isLt; omega) (by have := b.isLt; omega) h')
    · intro t; dsimp only [U, V]
      have htlt := t.isLt
      by_cases ht : t.val < c - 2
      · have hmod : (t.val + 1) % (c - 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hidx : (⟨(i.val + (t.val + 1) % (c - 1)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
            ⟨((i.val + t.val) % c + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [hmod, add_mod_left_eq]; exact congrArg (· % _) (by omega)
        rw [hidx]; exact h2 _
      · have hteq : t.val = c - 2 := by omega
        have hmod : (t.val + 1) % (c - 1) = 0 := by rw [hteq, show c - 2 + 1 = c - 1 by omega, Nat.mod_self]
        have hidx1 : (⟨(i.val + t.val) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = ⟨(i.val + (c - 2)) % c, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [hteq]
        have hidx2 : (⟨(i.val + (t.val + 1) % (c - 1)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = i := by
          apply Fin.ext; dsimp; rw [hmod, add_zero, Nat.mod_eq_of_lt i.isLt]
        rw [hidx1, hidx2]; exact hch.symm
  have hRuleA : ∀ (s : Fin c), 2 ≤ s.val → s.val ≤ c - 3 →
      ∀ i ∈ A s, (⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) ∉ A s :=
    fun s hs2 hsc i hi hi1 =>
      ham_no_C_2cm1_ruleA hc H hno ux vy hux hvy h1 h2 s hs2 hsc i
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi1).2
  -- Every mid shift `2 <= s <= c - 3` has `(A s).card <= c / 2`!
  have hmid_le : ∀ s : Fin c, 2 ≤ s.val → s.val ≤ c - 3 → (A s).card ≤ c / 2 := by
    intro s hs2 hsc
    have h2 := fin_shift_disj_card_le (by omega) (A s) (hRuleA s hs2 hsc)
    omega
  -- Sum bound: `bipEdges H <= 2 * c + (c - 4) * (c / 2)`!
  let mid : Finset (Fin c) := Finset.univ.filter (fun s : Fin c => 2 ≤ s.val ∧ s.val ≤ c - 3)
  have hmid_card : mid.card = c - 4 := by
    have hcomp : mid = Finset.univ \ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨c - 2, by omega⟩, ⟨c - 1, by omega⟩} : Finset (Fin c)) := by
      ext s; simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; have := s.isLt; omega
    have h4 : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨c - 2, by omega⟩, ⟨c - 1, by omega⟩} : Finset (Fin c)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
          Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
          Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega), Finset.card_singleton]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), h4]; simp
  have hsum_split : bipEdges H ≤ 2 * c + ∑ s ∈ mid, (A s).card := by
    rw [hed_sum]
    have hpart : ∑ s : Fin c, (A s).card =
        (∑ s ∈ mid, (A s).card) + (∑ s ∈ Finset.univ \ mid, (A s).card) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ mid), add_comm]
    rw [hpart]
    have hrest : Finset.univ \ mid = ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨c - 2, by omega⟩, ⟨c - 1, by omega⟩} : Finset (Fin c)) := by
      ext s; simp only [mid, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; have := s.isLt; omega
    rw [hrest, Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [Fin.ext_iff]; omega), Finset.sum_singleton, hA1, hAcm2]
    have h0 : (A ⟨0, by omega⟩).card ≤ c := by calc (A _).card ≤ (Finset.univ : Finset (Fin c)).card := Finset.card_le_univ _
                                                    _ = c := by simp
    have hcm1 : (A ⟨c - 1, by omega⟩).card ≤ c := by calc (A _).card ≤ (Finset.univ : Finset (Fin c)).card := Finset.card_le_univ _
                                                       _ = c := by simp
    omega
  -- Split by parity of `c`!
  by_cases hodd : c % 2 = 1
  · have hsum_mid : ∑ s ∈ mid, (A s).card ≤ (c - 4) * (c / 2) := by
      calc ∑ s ∈ mid, (A s).card ≤ ∑ _s ∈ mid, (c / 2) :=
            Finset.sum_le_sum (fun s hs => hmid_le s (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2)
        _ = (c - 4) * (c / 2) := by simp [hmid_card]
    have hcq : c = 2 * (c / 2) + 1 := by omega
    have hq : 3 ≤ c / 2 := by omega
    have hfin : 2 * c + (c - 4) * (c / 2) ≤ c * c / 2 - 1 := by
      set q := c / 2
      have hcc : c * c / 2 = 2 * q * q + 2 * q := by
        rw [hcq]; have : (2 * q + 1) * (2 * q + 1) = 2 * (2 * q * q + 2 * q) + 1 := by ring
        rw [this]; omega
      rw [hcc, hcq]
      zify [show 4 ≤ 2 * q + 1 by omega, show 1 ≤ 2 * q * q + 2 * q by nlinarith] at hq ⊢
      nlinarith only [hq]
    omega
  · -- `c >= 6` EVEN! If `bipEdges H >= c^2 / 2`, then EVERY `s ∈ mid` has `(A s).card = c / 2`!
    have hev : c % 2 = 0 := by omega
    have hq : 3 ≤ c / 2 := by omega
    have hcc : c * c / 2 = 2 * c + (c - 4) * (c / 2) := by
      set q := c / 2
      have hcq : c = 2 * q := by omega
      rw [hcq]
      have h1 : 2 * q * (2 * q) / 2 = 2 * q * q := by
        have : 2 * q * (2 * q) = 2 * (2 * q * q) := by ring
        rw [this]; omega
      rw [h1]
      zify [show 4 ≤ 2 * q by omega]
      ring
    by_contra hgt; push Not at hgt
    have hall_full : ∀ s ∈ mid, (A s).card = c / 2 := by
      intro s hs
      by_contra hne
      have hlt : (A s).card ≤ c / 2 - 1 := by
        have := hmid_le s (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2; omega
      have hsum_mid : ∑ t ∈ mid, (A t).card ≤ (c - 4) * (c / 2) - 1 := by
        rw [← Finset.add_sum_erase _ _ hs]
        have herase : ∑ t ∈ mid.erase s, (A t).card ≤ (c - 5) * (c / 2) := by
          calc ∑ t ∈ mid.erase s, (A t).card ≤ ∑ _t ∈ mid.erase s, (c / 2) :=
                Finset.sum_le_sum (fun t ht => hmid_le t (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht)).2.1
                  (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht)).2.2)
            _ = (mid.erase s).card * (c / 2) := by simp
            _ = (c - 5) * (c / 2) := by rw [Finset.card_erase_of_mem hs, hmid_card, show c - 4 - 1 = c - 5 by omega]
        have : (c - 4) * (c / 2) = (c - 5) * (c / 2) + c / 2 := by
          rw [show c - 4 = (c - 5) + 1 by omega, Nat.add_mul, one_mul]
        omega
      have hpos_mid : 1 ≤ (c - 4) * (c / 2) := Nat.mul_pos (by omega) (by omega)
      omega
    have hRuleB : ∀ i : Fin c, i ∈ A ⟨3, by omega⟩ →
        (⟨(i.val + 4) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) ∉ A ⟨c - 3, by omega⟩ :=
      fun i hi hi4 =>
        ham_no_C_2cm1_ruleB hc H hno ux vy hux hvy h1 h2 i
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi4).2
    -- Apply `fin_even_alt_parity` to `A 3` and `A (c - 3)`!
    have h3mid : (⟨3, by omega⟩ : Fin c) ∈ mid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    have hcm3mid : (⟨c - 3, by omega⟩ : Fin c) ∈ mid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    have hpar3 := fin_even_alt_parity (by omega) hev (A ⟨3, by omega⟩) (hall_full _ h3mid)
      (hRuleA ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    have hparcm3 := fin_even_alt_parity (by omega) hev (A ⟨c - 3, by omega⟩) (hall_full _ hcm3mid)
      (hRuleA ⟨c - 3, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    have h3chord : ∀ (hc8 : 8 ≤ c) (d : ℕ),
        (⟨(d + (c - 4)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) ∈ A ⟨3, by omega⟩ →
        (⟨(d + (c - 1)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) ∈ A ⟨c - 3, by omega⟩ →
        (⟨(d + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) ∈ A ⟨c - 3, by omega⟩ → False := by
      intro hc8 d h1c h2c h3c
      refine ham_no_C_2cm1_3chord hc8 H hno ux vy hux hvy h1 h2 d ?_ ?_ ?_
      · have h' := (Finset.mem_filter.mp h1c).2
        have hidx : (⟨((d + (c - 4)) % c + 3) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
            ⟨(d + (c - 1)) % c, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [add_mod_left_eq]; exact congrArg (· % c) (by omega)
        rw [hidx] at h'; exact h'
      · have h' := (Finset.mem_filter.mp h2c).2
        have hidx : (⟨((d + (c - 1)) % c + (c - 3)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
            ⟨(d + (c - 4)) % c, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [add_mod_left_eq,
            show d + (c - 1) + (c - 3) = (d + (c - 4)) + c by omega, Nat.add_mod_right]
        rw [hidx] at h'; exact h'
      · have h' := (Finset.mem_filter.mp h3c).2
        have hidx : (⟨((d + 1) % c + (c - 3)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
            ⟨(d + (c - 2)) % c, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [add_mod_left_eq]; exact congrArg (· % c) (by omega)
        rw [hidx] at h'; exact h'
    rcases hpar3 with h3E | h3O <;> rcases hparcm3 with hcm3E | hcm3O
    · exact hRuleB ⟨0, by omega⟩ (h3E ⟨0, by omega⟩ (by simp))
        (hcm3E ⟨(0 + 4) % c, Nat.mod_lt _ (by omega)⟩ (by dsimp; rw [Nat.mod_eq_of_lt (b := c) (by omega)]))
    · by_cases hc6 : c = 6
      · exact hRuleB ⟨0, by omega⟩ (h3E ⟨0, by omega⟩ (by simp))
          (by
            have h0eq : (⟨c - 3, by omega⟩ : Fin c) = ⟨3, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h0eq]; exact h3E _ (by dsimp; rw [Nat.mod_eq_of_lt (b := c) (by omega)]))
      · exact h3chord (by omega) 0
          (h3E _ (by dsimp; rw [Nat.mod_eq_of_lt (b := c) (by omega)]; omega))
          (hcm3O _ (by dsimp; rw [Nat.mod_eq_of_lt (b := c) (by omega)]; omega))
          (hcm3O _ (by dsimp; rw [Nat.mod_eq_of_lt (b := c) (by omega)]))
    · by_cases hc6 : c = 6
      · exact hRuleB ⟨1, by omega⟩ (h3O ⟨1, by omega⟩ (by simp))
          (by
            have h0eq : (⟨c - 3, by omega⟩ : Fin c) = ⟨3, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h0eq]; exact h3O _ (by dsimp; rw [Nat.mod_eq_of_lt (b := c) (by omega)]))
      · exact h3chord (by omega) 1
          (h3O _ (by dsimp; rw [Nat.mod_eq_of_lt (b := c) (by omega)]; omega))
          (hcm3E _ (by dsimp; rw [show 1 + (c - 1) = c by omega, Nat.mod_self]))
          (hcm3E _ (by dsimp; rw [Nat.mod_eq_of_lt (b := c) (by omega)]))
    · exact hRuleB ⟨1, by omega⟩ (h3O ⟨1, by omega⟩ (by simp))
        (hcm3O ⟨(1 + 4) % c, Nat.mod_lt _ (by omega)⟩ (by dsimp; rw [Nat.mod_eq_of_lt (b := c) (by omega)]))

/-- **Main Hamiltonian Bound (`bip_ham_no_C2m_bound`):**
Every Hamiltonian `C_{2m}`-free bipartite graph `H` on `(c, c)` (`5 <= m`, `m + 1 <= c`)
has at most `c^2 / 2 - 1` edges! -/
private lemma bip_ham_no_C2m_bound {m : ℕ} (hm : 5 ≤ m) :
    ∀ d : ℕ, ∀ H : SimpleGraph (Fin (m + 1 + d) ⊕ Fin (m + 1 + d)),
      IsBip H → cycleGraph (2 * (m + 1 + d)) ⊑ H → ¬ (cycleGraph (2 * m) ⊑ H) →
      bipEdges H ≤ (m + 1 + d) * (m + 1 + d) / 2 - 1 := by
  intro d
  induction d with
  | zero =>
    intro H hbip hham hno
    exact ham_no_C_2cm1 (by omega) H hbip hham (by simpa using hno)
  | succ k ih =>
    intro H hbip hham hno
    let c := m + 1 + (k + 1)
    let L := m + 1 + k
    have hcL : c = L + 1 := by omega
    by_cases hsub : cycleGraph (2 * L) ⊑ H
    · -- Case B: `H` contains a `C_{2L}` (`L = c - 1 >= m + 1 >= 6`)!
      obtain ⟨ux, vy, hux, hvy, h1, h2⟩ := alt_of_cycle (by omega) H hbip hsub
      -- Induced graph `H'` on `(Fin L ⊕ Fin L)` via `(ux, vy)`
      let H' : SimpleGraph (Fin L ⊕ Fin L) :=
        { Adj := fun u v => match u, v with
            | Sum.inl i, Sum.inr j => H.Adj (Sum.inl (ux i)) (Sum.inr (vy j))
            | Sum.inr j, Sum.inl i => H.Adj (Sum.inl (ux i)) (Sum.inr (vy j))
            | _, _ => False
          symm := ⟨fun u v h => by cases u <;> cases v <;> simpa using h⟩
          loopless := ⟨fun u h => by cases u <;> simp at h⟩ }
      have hbipH' : IsBip H' := by intro u v h; cases u <;> cases v <;> simp [H'] at h ⊢
      let emb : H' ↪g H :=
        { toFun := Sum.elim (fun i => Sum.inl (ux i)) (fun j => Sum.inr (vy j))
          inj' := by
            intro u v huv; cases u <;> cases v <;> simp at huv
            · exact congrArg Sum.inl (hux huv)
            · exact congrArg Sum.inr (hvy huv)
          map_rel_iff' := by
            intro u v; cases u <;> cases v
            · dsimp [H']; simp only [iff_false]; intro h; change H.Adj (Sum.inl _) (Sum.inl _) at h
              rcases hbip _ _ h with ⟨_, h2⟩ | ⟨h1, _⟩
              · simp at h2
              · simp at h1
            · dsimp [H']; rfl
            · dsimp [H']; exact H.adj_comm _ _
            · dsimp [H']; simp only [iff_false]; intro h; change H.Adj (Sum.inr _) (Sum.inr _) at h
              rcases hbip _ _ h with ⟨h1, _⟩ | ⟨_, h2⟩
              · simp at h1
              · simp at h2 }
      have hhamH' : cycleGraph (2 * L) ⊑ H' :=
        cycle_of_alt (by omega) (fun i => Sum.inl i) (fun i => Sum.inr i)
          Sum.inl_injective Sum.inr_injective (fun _ _ h => by cases h)
          (fun i => h1 i) (fun i => (h2 i).symm)
      have hnoH' : ¬ (cycleGraph (2 * m) ⊑ H') := fun hc => hno (hc.trans ⟨⟨emb.toHom, emb.injective⟩⟩)
      have hIH : bipEdges H' ≤ L * L / 2 - 1 := ih H' hbipH' hhamH' hnoH'
      -- Unique outside vertices `x0 ∉ range ux`, `y0 ∉ range vy`
      let imX : Finset (Fin c) := Finset.univ.image ux
      let imY : Finset (Fin c) := Finset.univ.image vy
      have himX : imX.card = L := by rw [Finset.card_image_of_injective _ hux]; simp
      have himY : imY.card = L := by rw [Finset.card_image_of_injective _ hvy]; simp
      have hex_x0 : (Finset.univ \ imX).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), himX]; simp; omega
      have hex_y0 : (Finset.univ \ imY).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), himY]; simp; omega
      obtain ⟨x0, hx0eq⟩ := Finset.card_eq_one.mp hex_x0
      obtain ⟨y0, hy0eq⟩ := Finset.card_eq_one.mp hex_y0
      have hx0not : ∀ i : Fin L, ux i ≠ x0 := by
        intro i h; have : x0 ∈ Finset.univ \ imX := by rw [hx0eq]; simp
        exact (Finset.mem_sdiff.mp this).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
      have hy0not : ∀ j : Fin L, vy j ≠ y0 := by
        intro j h; have : y0 ∈ Finset.univ \ imY := by rw [hy0eq]; simp
        exact (Finset.mem_sdiff.mp this).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
      have hx_cov : ∀ x : Fin c, x = x0 ∨ ∃ i : Fin L, ux i = x := by
        intro x
        by_cases h : x ∈ imX
        · right; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; exact ⟨i, hi⟩
        · left
          have : x ∈ Finset.univ \ imX := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩
          rw [hx0eq] at this; exact Finset.mem_singleton.mp this
      have hy_cov : ∀ y : Fin c, y = y0 ∨ ∃ j : Fin L, vy j = y := by
        intro y
        by_cases h : y ∈ imY
        · right; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; exact ⟨j, hj⟩
        · left
          have : y ∈ Finset.univ \ imY := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩
          rw [hy0eq] at this; exact Finset.mem_singleton.mp this
      let Ax : Finset (Fin L) := Finset.univ.filter (fun j : Fin L => H.Adj (Sum.inl x0) (Sum.inr (vy j)))
      let By : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => H.Adj (Sum.inl (ux i)) (Sum.inr y0))
      -- Decompose `bipEdges H = bipEdges H' + Ax.card + By.card + (if H.Adj (inl x0) (inr y0) then 1 else 0)`
      have hdecomp : bipEdges H ≤ bipEdges H' + Ax.card + By.card + (if H.Adj (Sum.inl x0) (Sum.inr y0) then 1 else 0) := by
        unfold bipEdges
        let E := Finset.univ.filter (fun p : Fin c × Fin c => H.Adj (Sum.inl p.1) (Sum.inr p.2))
        let E1 := E.filter (fun p => p.1 ∈ imX ∧ p.2 ∈ imY)
        let E2 := E.filter (fun p => p.1 = x0 ∧ p.2 ∈ imY)
        let E3 := E.filter (fun p => p.1 ∈ imX ∧ p.2 = y0)
        let E4 := E.filter (fun p => p.1 = x0 ∧ p.2 = y0)
        have hsubE : E ⊆ E1 ∪ E2 ∪ E3 ∪ E4 := by
          intro ⟨x, y⟩ hp
          rcases hx_cov x with rfl | ⟨i, rfl⟩ <;> rcases hy_cov y with rfl | ⟨j, rfl⟩
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, rfl, rfl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hp, rfl, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hp, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hp, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
                Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)))
        have hE1 : E1.card ≤ (Finset.univ.filter fun p : Fin L × Fin L => H'.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
          refine Finset.card_le_card_of_injOn (fun p =>
            if h : p.1 ∈ imX ∧ p.2 ∈ imY then
              ((Finset.mem_image.mp h.1).choose, (Finset.mem_image.mp h.2).choose)
            else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
          · intro ⟨x, y⟩ hp
            rw [Finset.mem_coe, Finset.mem_filter] at hp
            dsimp only
            rw [dif_pos hp.2]
            refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
            dsimp only [H']
            rw [(Finset.mem_image.mp hp.2.1).choose_spec.2, (Finset.mem_image.mp hp.2.2).choose_spec.2]
            exact (Finset.mem_filter.mp hp.1).2
          · intro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2 heq
            rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
            simp only [dif_pos hp1.2, dif_pos hp2.2, Prod.mk.injEq] at heq
            have hx1 := (Finset.mem_image.mp hp1.2.1).choose_spec.2
            have hx2 := (Finset.mem_image.mp hp2.2.1).choose_spec.2
            have hy1 := (Finset.mem_image.mp hp1.2.2).choose_spec.2
            have hy2 := (Finset.mem_image.mp hp2.2.2).choose_spec.2
            exact Prod.ext (by rw [← hx1, ← hx2, heq.1]) (by rw [← hy1, ← hy2, heq.2])
        have hE2 : E2.card ≤ Ax.card := by
          refine Finset.card_le_card_of_injOn (fun p =>
            if h : p.2 ∈ imY then (Finset.mem_image.mp h).choose else ⟨0, by omega⟩) ?_ ?_
          · intro ⟨x, y⟩ hp
            rw [Finset.mem_coe, Finset.mem_filter] at hp
            dsimp only
            rw [dif_pos hp.2.2]
            refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
            rw [(Finset.mem_image.mp hp.2.2).choose_spec.2, ← hp.2.1]; exact (Finset.mem_filter.mp hp.1).2
          · intro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2 heq
            rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
            simp only [dif_pos hp1.2.2, dif_pos hp2.2.2] at heq
            have hy1 := (Finset.mem_image.mp hp1.2.2).choose_spec.2
            have hy2 := (Finset.mem_image.mp hp2.2.2).choose_spec.2
            exact Prod.ext (hp1.2.1.trans hp2.2.1.symm) (by rw [← hy1, ← hy2, heq])
        have hE3 : E3.card ≤ By.card := by
          refine Finset.card_le_card_of_injOn (fun p =>
            if h : p.1 ∈ imX then (Finset.mem_image.mp h).choose else ⟨0, by omega⟩) ?_ ?_
          · intro ⟨x, y⟩ hp
            rw [Finset.mem_coe, Finset.mem_filter] at hp
            dsimp only
            rw [dif_pos hp.2.1]
            refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
            rw [(Finset.mem_image.mp hp.2.1).choose_spec.2, ← hp.2.2]; exact (Finset.mem_filter.mp hp.1).2
          · intro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2 heq
            rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
            simp only [dif_pos hp1.2.1, dif_pos hp2.2.1] at heq
            have hx1 := (Finset.mem_image.mp hp1.2.1).choose_spec.2
            have hx2 := (Finset.mem_image.mp hp2.2.1).choose_spec.2
            exact Prod.ext (by rw [← hx1, ← hx2, heq]) (hp1.2.2.trans hp2.2.2.symm)
        have hE4 : E4.card ≤ if H.Adj (Sum.inl x0) (Sum.inr y0) then 1 else 0 := by
          split_ifs with hxy
          · have hsub4 : E4 ⊆ {(x0, y0)} := by
              intro ⟨x, y⟩ hp; have h2 := (Finset.mem_filter.mp hp).2; rw [Finset.mem_singleton]; exact Prod.ext h2.1 h2.2
            exact le_trans (Finset.card_le_card hsub4) (by simp)
          · have hemp : E4 = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro ⟨x, y⟩ hp
              have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
              have h2' := (Finset.mem_filter.mp hp).2
              rw [h2'.1, h2'.2] at h1'; exact hxy h1'
            rw [hemp]; simp
        have hU := Finset.card_le_card hsubE
        have hU1 := Finset.card_union_le (E1 ∪ E2 ∪ E3) E4
        have hU2 := Finset.card_union_le (E1 ∪ E2) E3
        have hU3 := Finset.card_union_le E1 E2
        change E.card ≤ _
        omega
      -- Helper: `Ax` avoids shift `+(m - 1)` mod `L`!
      have hAx_forb : ∀ i ∈ Ax, (⟨(i.val + (m - 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ Ax := by
        intro i hi hi'
        have ha1 : H.Adj (Sum.inl x0) (Sum.inr (vy i)) := (Finset.mem_filter.mp hi).2
        have ha2 : H.Adj (Sum.inl x0) (Sum.inr (vy ⟨(i.val + (m - 1)) % L, Nat.mod_lt _ (by omega)⟩)) :=
          (Finset.mem_filter.mp hi').2
        let U : Fin m → Fin c ⊕ Fin c := fun t =>
          if ht0 : t.val = 0 then Sum.inl x0
          else Sum.inl (ux ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩)
        let V : Fin m → Fin c ⊕ Fin c := fun t =>
          Sum.inr (vy ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩)
        apply hno
        refine cycle_of_alt (by omega) U V ?_ ?_ (fun _ _ h => by dsimp only [U, V] at h; split_ifs at h <;> cases h) ?_ ?_
        · intro a b hab; dsimp only [U] at hab
          have ha := a.isLt; have hb := b.isLt
          split_ifs at hab with ha0 hb0 hb0
          · exact Fin.ext (by omega)
          · exact False.elim (hx0not _ (Sum.inl.inj hab).symm)
          · exact False.elim (hx0not _ (Sum.inl.inj hab))
          · have h' := congrArg Fin.val (hux (Sum.inl.inj hab)); dsimp at h'
            have h1' := @fin_shift_inj L i.val (by omega) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
              (Fin.ext (by dsimp; rw [add_comm a.val i.val, add_comm b.val i.val]; exact h'))
            exact Fin.ext (by simpa using congrArg Fin.val h1')
        · intro a b hab; dsimp only [V] at hab
          have ha := a.isLt; have hb := b.isLt
          have h' := congrArg Fin.val (hvy (Sum.inr.inj hab)); dsimp at h'
          have h1' := @fin_shift_inj L i.val (by omega) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
            (Fin.ext (by dsimp; rw [add_comm a.val i.val, add_comm b.val i.val]; exact h'))
          exact Fin.ext (by simpa using congrArg Fin.val h1')
        · intro t; dsimp only [U, V]
          split_ifs with ht0
          · have hidx : (⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i :=
              Fin.ext (by dsimp; rw [ht0, add_zero, Nat.mod_eq_of_lt i.isLt])
            rw [hidx]; exact ha1
          · exact h1 _
        · intro t; dsimp only [U, V]
          have htlt := t.isLt
          by_cases htl : t.val = m - 1
          · have hmod : (t.val + 1) % m = 0 := by rw [htl, show m - 1 + 1 = m by omega, Nat.mod_self]
            rw [dif_pos hmod]
            have hidx : (⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i.val + (m - 1)) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; rw [htl])
            rw [hidx]; exact ha2.symm
          · have hmod : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [dif_neg (by omega)]
            have hidx : (⟨(i.val + (t.val + 1) % m) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨((i.val + t.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; rw [hmod, add_mod_left_eq]; exact congrArg (· % _) (by omega)
            rw [hidx]; exact h2 _
      have hBy_forb : ∀ i ∈ By, (⟨(i.val + (m - 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ By := by
        intro i hi hi'
        have hb1 : H.Adj (Sum.inl (ux i)) (Sum.inr y0) := (Finset.mem_filter.mp hi).2
        have hb2 : H.Adj (Sum.inl (ux ⟨(i.val + (m - 1)) % L, Nat.mod_lt _ (by omega)⟩)) (Sum.inr y0) :=
          (Finset.mem_filter.mp hi').2
        let U : Fin m → Fin c ⊕ Fin c := fun t =>
          Sum.inl (ux ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩)
        let V : Fin m → Fin c ⊕ Fin c := fun t =>
          if htl : t.val = m - 1 then Sum.inr y0
          else Sum.inr (vy ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩)
        apply hno
        refine cycle_of_alt (by omega) U V ?_ ?_ (fun _ _ h => by dsimp only [U, V] at h; split_ifs at h <;> cases h) ?_ ?_
        · intro a b hab; dsimp only [U] at hab
          have ha := a.isLt; have hb := b.isLt
          have h' := congrArg Fin.val (hux (Sum.inl.inj hab)); dsimp at h'
          have h1' := @fin_shift_inj L i.val (by omega) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
            (Fin.ext (by dsimp; rw [add_comm a.val i.val, add_comm b.val i.val]; exact h'))
          exact Fin.ext (by simpa using congrArg Fin.val h1')
        · intro a b hab; dsimp only [V] at hab
          have ha := a.isLt; have hb := b.isLt
          split_ifs at hab with hal hbl hbl
          · exact Fin.ext (by omega)
          · exact False.elim (hy0not _ (Sum.inr.inj hab).symm)
          · exact False.elim (hy0not _ (Sum.inr.inj hab))
          · have h' := congrArg Fin.val (hvy (Sum.inr.inj hab)); dsimp at h'
            have h1' := @fin_shift_inj L i.val (by omega) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
              (Fin.ext (by dsimp; rw [add_comm a.val i.val, add_comm b.val i.val]; exact h'))
            exact Fin.ext (by simpa using congrArg Fin.val h1')
        · intro t; dsimp only [U, V]
          split_ifs with htl
          · have hidx : (⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i.val + (m - 1)) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; rw [htl])
            rw [hidx]; exact hb2
          · exact h1 _
        · intro t; dsimp only [U, V]
          have htlt := t.isLt
          split_ifs with htl
          · have hmod : (t.val + 1) % m = 0 := by rw [htl, show m - 1 + 1 = m by omega, Nat.mod_self]
            have hidx : (⟨(i.val + (t.val + 1) % m) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i :=
              Fin.ext (by dsimp; rw [hmod, add_zero, Nat.mod_eq_of_lt i.isLt])
            rw [hidx]; exact hb1.symm
          · have hmod : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hidx : (⟨(i.val + (t.val + 1) % m) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨((i.val + t.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; rw [hmod, add_mod_left_eq]; exact congrArg (· % _) (by omega)
            rw [hidx]; exact h2 _
      have hAx_le : 2 * Ax.card ≤ L := fin_shift_disj_card_le (by omega) Ax hAx_forb
      have hBy_le : 2 * By.card ≤ L := fin_shift_disj_card_le (by omega) By hBy_forb
      -- Arithmetic increment of `n^2 / 2` from `L` to `L + 1`:
      have hinc : (L + 1) * (L + 1) / 2 - L * L / 2 = if L % 2 = 0 then L else L + 1 := by
        have h1' : (L + 1) * (L + 1) = L * L + 2 * L + 1 := by ring
        rw [h1']
        by_cases hpar : L % 2 = 0
        · rw [if_pos hpar]
          have h2' : L * L % 2 = 0 := by
            obtain ⟨q, hq⟩ : ∃ q, L = 2 * q := ⟨L / 2, by omega⟩
            rw [hq]; have : (2 * q) * (2 * q) = 2 * (2 * q * q) := by ring
            rw [this]; omega
          omega
        · rw [if_neg hpar]
          have h2' : L * L % 2 = 1 := by
            obtain ⟨q, hq⟩ : ∃ q, L = 2 * q + 1 := ⟨L / 2, by omega⟩
            rw [hq]; have : (2 * q + 1) * (2 * q + 1) = 2 * (2 * q * q + 2 * q) + 1 := by ring
            rw [this]; omega
          omega
      have hLLpos : 1 ≤ L * L / 2 := by
        have hL6 : 6 ≤ L := by omega
        have : 36 ≤ L * L := by nlinarith
        omega
      by_cases hxy : H.Adj (Sum.inl x0) (Sum.inr y0)
      · -- `x0 ~ y0`: prove `Ax + (m - 1)` and `Ax - (m - 2)` are BOTH disjoint from `By`!
        have hdisj1 : ∀ i ∈ Ax, (⟨(i.val + (m - 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ By := by
          intro i hi hj
          have ha1 : H.Adj (Sum.inl x0) (Sum.inr (vy i)) := (Finset.mem_filter.mp hi).2
          have hb1 : H.Adj (Sum.inl (ux ⟨(i.val + (m - 1)) % L, Nat.mod_lt _ (by omega)⟩)) (Sum.inr y0) :=
            (Finset.mem_filter.mp hj).2
          -- `x0 - vy i - ux (i+1) - vy (i+1) - ... - vy (i+m-2) - ux (i+m-1) - y0 - x0`!
          let U : Fin m → Fin c ⊕ Fin c := fun t =>
            if ht0 : t.val = 0 then Sum.inl x0
            else Sum.inl (ux ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩)
          let V : Fin m → Fin c ⊕ Fin c := fun t =>
            if htl : t.val = m - 1 then Sum.inr y0
            else Sum.inr (vy ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩)
          apply hno
          refine cycle_of_alt (by omega) U V ?_ ?_ (fun _ _ h => by dsimp only [U, V] at h; split_ifs at h <;> cases h) ?_ ?_
          · intro a b hab; dsimp only [U] at hab
            have ha := a.isLt; have hb := b.isLt
            split_ifs at hab with ha0 hb0 hb0
            · exact Fin.ext (by omega)
            · exact False.elim (hx0not _ (Sum.inl.inj hab).symm)
            · exact False.elim (hx0not _ (Sum.inl.inj hab))
            · have h' := congrArg Fin.val (hux (Sum.inl.inj hab)); dsimp at h'
              have h1' := @fin_shift_inj L i.val (by omega) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
                (Fin.ext (by dsimp; rw [add_comm a.val i.val, add_comm b.val i.val]; exact h'))
              exact Fin.ext (by simpa using congrArg Fin.val h1')
          · intro a b hab; dsimp only [V] at hab
            have ha := a.isLt; have hb := b.isLt
            split_ifs at hab with hal hbl hbl
            · exact Fin.ext (by omega)
            · exact False.elim (hy0not _ (Sum.inr.inj hab).symm)
            · exact False.elim (hy0not _ (Sum.inr.inj hab))
            · have h' := congrArg Fin.val (hvy (Sum.inr.inj hab)); dsimp at h'
              have h1' := @fin_shift_inj L i.val (by omega) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
                (Fin.ext (by dsimp; rw [add_comm a.val i.val, add_comm b.val i.val]; exact h'))
              exact Fin.ext (by simpa using congrArg Fin.val h1')
          · intro t; dsimp only [U, V]
            by_cases ht0 : t.val = 0
            · rw [dif_pos ht0, dif_neg (by omega)]
              have hidx : (⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i :=
                Fin.ext (by dsimp; rw [ht0, add_zero, Nat.mod_eq_of_lt i.isLt])
              rw [hidx]; exact ha1
            · by_cases htl : t.val = m - 1
              · rw [dif_neg ht0, dif_pos htl]
                have hidx : (⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                    ⟨(i.val + (m - 1)) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; rw [htl])
                rw [hidx]; exact hb1
              · rw [dif_neg ht0, dif_neg htl]; exact h1 _
          · intro t; dsimp only [U, V]
            have htlt := t.isLt
            by_cases htl : t.val = m - 1
            · rw [dif_pos htl]
              have hmod : (t.val + 1) % m = 0 := by rw [htl, show m - 1 + 1 = m by omega, Nat.mod_self]
              rw [dif_pos hmod]; exact hxy.symm
            · rw [dif_neg htl]
              have hmod : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
              rw [dif_neg (by omega)]
              have hidx : (⟨(i.val + (t.val + 1) % m) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                  ⟨((i.val + t.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
                apply Fin.ext; dsimp; rw [hmod, add_mod_left_eq]; exact congrArg (· % _) (by omega)
              rw [hidx]; exact h2 _
        have hdisj2 : ∀ i ∈ Ax, (⟨(i.val + (L - (m - 2))) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ By := by
          intro i hi hj
          have ha1 : H.Adj (Sum.inl x0) (Sum.inr (vy i)) := (Finset.mem_filter.mp hi).2
          have hb1 : H.Adj (Sum.inl (ux ⟨(i.val + (L - (m - 2))) % L, Nat.mod_lt _ (by omega)⟩)) (Sum.inr y0) :=
            (Finset.mem_filter.mp hj).2
          set s := (i.val + (L - (m - 2))) % L
          -- `x0 - y0 - ux s - vy s - ux (s+1) - ... - ux (s+m-2) - vy (s+m-2) - x0` (note `(s + m - 2) % L = i`)!
          let U : Fin m → Fin c ⊕ Fin c := fun t =>
            if ht0 : t.val = 0 then Sum.inl x0
            else Sum.inl (ux ⟨(s + (t.val - 1)) % L, Nat.mod_lt _ (by omega)⟩)
          let V : Fin m → Fin c ⊕ Fin c := fun t =>
            if ht0 : t.val = 0 then Sum.inr y0
            else Sum.inr (vy ⟨(s + (t.val - 1)) % L, Nat.mod_lt _ (by omega)⟩)
          apply hno
          refine cycle_of_alt (by omega) U V ?_ ?_ (fun _ _ h => by dsimp only [U, V] at h; split_ifs at h <;> cases h) ?_ ?_
          · intro a b hab; dsimp only [U] at hab
            have ha := a.isLt; have hb := b.isLt
            split_ifs at hab with ha0 hb0 hb0
            · exact Fin.ext (by omega)
            · exact False.elim (hx0not _ (Sum.inl.inj hab).symm)
            · exact False.elim (hx0not _ (Sum.inl.inj hab))
            · have h' := congrArg Fin.val (hux (Sum.inl.inj hab)); dsimp at h'
              have h1' := @fin_shift_inj L s (by omega) ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
                (Fin.ext (by dsimp; rw [add_comm (a.val - 1) s, add_comm (b.val - 1) s]; exact h'))
              have := congrArg Fin.val h1'; dsimp at this; exact Fin.ext (by omega)
          · intro a b hab; dsimp only [V] at hab
            have ha := a.isLt; have hb := b.isLt
            split_ifs at hab with ha0 hb0 hb0
            · exact Fin.ext (by omega)
            · exact False.elim (hy0not _ (Sum.inr.inj hab).symm)
            · exact False.elim (hy0not _ (Sum.inr.inj hab))
            · have h' := congrArg Fin.val (hvy (Sum.inr.inj hab)); dsimp at h'
              have h1' := @fin_shift_inj L s (by omega) ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
                (Fin.ext (by dsimp; rw [add_comm (a.val - 1) s, add_comm (b.val - 1) s]; exact h'))
              have := congrArg Fin.val h1'; dsimp at this; exact Fin.ext (by omega)
          · intro t; dsimp only [U, V]
            split_ifs with ht0
            · exact hxy
            · exact h1 _
          · intro t; dsimp only [U, V]
            have htlt := t.isLt
            by_cases ht0 : t.val = 0
            · rw [dif_pos ht0]
              have hmod : (t.val + 1) % m = 1 := by rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
              rw [dif_neg (by omega)]
              have hidx : (⟨(s + ((t.val + 1) % m - 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                  ⟨s, Nat.mod_lt _ (by omega)⟩ := by
                apply Fin.ext; dsimp; rw [hmod, Nat.sub_self, add_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
              rw [hidx]; exact hb1.symm
            · by_cases htl : t.val = m - 1
              · rw [dif_neg ht0]
                have hmod : (t.val + 1) % m = 0 := by rw [htl, show m - 1 + 1 = m by omega, Nat.mod_self]
                rw [dif_pos hmod]
                have hidx : (⟨(s + (t.val - 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
                  apply Fin.ext; dsimp [s]
                  rw [htl, add_mod_left_eq,
                    show i.val + (L - (m - 2)) + (m - 1 - 1) = i.val + L by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
                rw [hidx]; exact ha1.symm
              · rw [dif_neg ht0]
                have hmod : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
                rw [dif_neg (by omega)]
                have hidx : (⟨(s + ((t.val + 1) % m - 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                    ⟨((s + (t.val - 1)) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
                  apply Fin.ext; dsimp; rw [hmod]; conv_rhs => rw [add_mod_left_eq]
                  exact congrArg (· % L) (by omega)
                rw [hidx]; exact h2 _
        let f1 : Fin L → Fin L := fun i => ⟨(i.val + (m - 1)) % L, Nat.mod_lt _ (by omega)⟩
        let f2 : Fin L → Fin L := fun i => ⟨(i.val + (L - (m - 2))) % L, Nat.mod_lt _ (by omega)⟩
        have hf1inj : Function.Injective f1 := fin_shift_inj (by omega)
        have hf2inj : Function.Injective f2 := fin_shift_inj (by omega)
        have hd1 : Disjoint (Ax.image f1) By := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy1; exact hdisj1 i hi hy2
        have hsum_le : Ax.card + By.card ≤ L := by
          calc Ax.card + By.card = (Ax.image f1).card + By.card := by rw [Finset.card_image_of_injective _ hf1inj]
            _ = (Ax.image f1 ∪ By).card := (Finset.card_union_of_disjoint hd1).symm
            _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
            _ = L := by simp
        rw [if_pos hxy] at hdecomp
        by_cases hLpar : L % 2 = 1
        · rw [if_neg (by omega)] at hinc
          change bipEdges H ≤ c * c / 2 - 1; rw [hcL]; omega
        · -- `L` even (`c` odd): rule out `Ax.card + By.card = L` via `+1`-invariance of `Ax`!
          have hLeven : L % 2 = 0 := by omega
          rw [if_pos hLeven] at hinc
          have hstrict : Ax.card + By.card ≤ L - 1 := by
            by_contra hge
            have heqL : Ax.card + By.card = L := by omega
            have hAeq : Ax.card = L / 2 := by omega
            have hBeq : By.card = L / 2 := by omega
            have hd2 : Disjoint (Ax.image f2) By := by
              rw [Finset.disjoint_left]; intro y hy1 hy2
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy1; exact hdisj2 i hi hy2
            have hun1 : Ax.image f1 ∪ By = Finset.univ := by
              apply Finset.eq_univ_of_card
              rw [Finset.card_union_of_disjoint hd1, Finset.card_image_of_injective _ hf1inj]; simp; omega
            have hun2 : Ax.image f2 ∪ By = Finset.univ := by
              apply Finset.eq_univ_of_card
              rw [Finset.card_union_of_disjoint hd2, Finset.card_image_of_injective _ hf2inj]; simp; omega
            have hdA : Disjoint Ax (Ax.image f1) := by
              rw [Finset.disjoint_left]; intro x hx hx'
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'; exact hAx_forb i hi hx
            have hunA : Ax ∪ Ax.image f1 = Finset.univ := by
              apply Finset.eq_univ_of_card
              rw [Finset.card_union_of_disjoint hdA, Finset.card_image_of_injective _ hf1inj]; simp; omega
            -- From `hun1` and `hun2`: `Ax.image f1 = Ax.image f2`!
            have hf12 : ∀ y : Fin L, y ∈ Ax.image f1 ↔ y ∈ Ax.image f2 := by
              intro y
              have h1' : y ∈ Ax.image f1 ↔ y ∉ By := by
                constructor
                · exact fun h hy => Finset.disjoint_left.mp hd1 h hy
                · intro hny
                  have : y ∈ Ax.image f1 ∪ By := by rw [hun1]; exact Finset.mem_univ _
                  exact (Finset.mem_union.mp this).resolve_right hny
              have h2' : y ∈ Ax.image f2 ↔ y ∉ By := by
                constructor
                · exact fun h hy => Finset.disjoint_left.mp hd2 h hy
                · intro hny
                  have : y ∈ Ax.image f2 ∪ By := by rw [hun2]; exact Finset.mem_univ _
                  exact (Finset.mem_union.mp this).resolve_right hny
              exact h1'.trans h2'.symm
            -- From `hunA`: `y ∈ Ax.image f1 ↔ y ∉ Ax`, hence `i ∈ Ax ↔ f1 (f1 i) ∈ Ax`!
            have hflipA : ∀ y : Fin L, y ∈ Ax.image f1 ↔ y ∉ Ax := by
              intro y
              constructor
              · exact fun h hy => Finset.disjoint_left.mp hdA hy h
              · intro hna
                have : y ∈ Ax ∪ Ax.image f1 := by rw [hunA]; exact Finset.mem_univ _
                exact (Finset.mem_union.mp this).resolve_left hna
            -- Prove `i ∈ Ax -> (i + 1) % L ∈ Ax`!
            -- Note: `f1 (f1 i) = i + 2m - 2`, while `f2 (i + 1) = (i + 1) + L - (m - 2) ≡ i + L - m + 3`.
            -- Better: `f2 (f1 i) = i + (m - 1) + (L - (m - 2)) ≡ i + 1 (mod L)`!!
            have hinv1 : ∀ i ∈ Ax, (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ Ax := by
              intro i hi
              -- `f1 i ∈ Ax.image f1`, so by `hf12`, `f1 i ∈ Ax.image f2` -> `∃ j ∈ Ax, f2 j = f1 i`!
              -- Even simpler: `f2 (f1 i) = i + 1`! Wait: `f1 i ∉ Ax`, so `f1 i ∈ Ax.image f1`,
              -- so `f1 (f1 i) ∈ Ax` (since `f1 i ∉ Ax`, wait: `f1 i ∈ Ax.image f1`, NOT `Ax`).
              -- Track directly: `i ∈ Ax -> f2 i ∈ Ax.image f2 = Ax.image f1`, so `f2 i ∉ Ax`!
              -- Wait: `f2 i ∈ Ax.image f1` means `∃ j ∈ Ax, f1 j = f2 i`!
              -- Then `f1 (f1 j) = f1 (f2 i) = i + (L - (m - 2)) + (m - 1) ≡ i + 1 (mod L)`!!
              -- AND since `j ∈ Ax`, `f1 j ∉ Ax`, so `f1 j ∉ Ax` implies `f1 (f1 j) ∈ Ax`!!
              have hf2i : f2 i ∈ Ax.image f1 := (hf12 (f2 i)).mpr (Finset.mem_image_of_mem f2 hi)
              obtain ⟨j, hj, hfj⟩ := Finset.mem_image.mp hf2i
              have hf1j_not : f1 j ∉ Ax := hAx_forb j hj
              have hf1f1j : f1 (f1 j) ∈ Ax := by
                by_contra hnot
                have := (hflipA (f1 (f1 j))).mpr hnot
                obtain ⟨z, hz, hfz⟩ := Finset.mem_image.mp this
                have := hf1inj hfz; rw [this] at hz; exact hf1j_not hz
              have heq : f1 (f1 j) = ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
                rw [hfj]; apply Fin.ext; dsimp [f1, f2]
                rw [add_mod_left_eq,
                  show i.val + (L - (m - 2)) + (m - 1) = (i.val + 1) + L by omega, Nat.add_mod_right]
              rw [← heq]; exact hf1f1j
            have hAne : Ax.Nonempty := Finset.card_pos.mp (by omega)
            have hAll := fin_mod_invariant_eq_univ (by omega) Ax hAne hinv1
            have : Ax.card = L := by rw [hAll]; simp
            omega
          change bipEdges H ≤ c * c / 2 - 1; rw [hcL]; omega
      · rw [if_neg hxy] at hdecomp
        have hsum_le : Ax.card + By.card ≤ L := by omega
        change bipEdges H ≤ c * c / 2 - 1; rw [hcL]
        split_ifs at hinc <;> omega
    · -- Case A: `H` has NO `C_{2(c - 1)}`!
      exact ham_no_C_2cm1 (by omega) H hbip hham (by simpa [c, L] using hsub)


/-! ### Section 3: Connected Balanced Bipartite Ore Hamiltonian Path (`bip_ore_ham_path`) -/

private lemma bip_ore_ham_path_aux {r : ℕ} (hr : 2 ≤ r)
    (R : SimpleGraph (Fin r ⊕ Fin r)) (hbip : IsBip R) (hconn : R.Connected)
    (hore : ∀ x y : Fin r, ¬ R.Adj (Sum.inl x) (Sum.inr y) →
      r ≤ (Finset.univ.filter (fun b : Fin r => R.Adj (Sum.inl x) (Sum.inr b))).card +
          (Finset.univ.filter (fun a : Fin r => R.Adj (Sum.inl a) (Sum.inr y))).card) :
    ∃ (ux : Fin r → Fin r) (vy : Fin r → Fin r),
      Function.Injective ux ∧ Function.Injective vy ∧
      (∀ i : Fin r, R.Adj (Sum.inl (ux i)) (Sum.inr (vy i))) ∧
      (∀ i : Fin (r - 1), R.Adj (Sum.inr (vy ⟨i.val, by have := i.isLt; omega⟩))
        (Sum.inl (ux ⟨i.val + 1, by have := i.isLt; omega⟩))) := by
  let HasPath : ℕ → Prop := fun L =>
    ∃ f : Fin (L + 1) → Fin r ⊕ Fin r, Function.Injective f ∧
      ∀ t : Fin L, R.Adj (f t.castSucc) (f t.succ)
  have hle_max : ∀ L, HasPath L → L < 2 * r := by
    intro L ⟨f, hfi, _⟩
    have h := Fintype.card_le_of_injective f hfi
    simp only [Fintype.card_fin, Fintype.card_sum] at h; omega
  let SP : Finset ℕ := (Finset.range (2 * r)).filter HasPath
  have h0in : 0 ∈ SP := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      fun _ => Sum.inl ⟨0, by omega⟩, fun a b _ => Fin.ext (by omega), fun t => Fin.elim0 t⟩
  let L := SP.max' ⟨0, h0in⟩
  have hLmem : HasPath L := (Finset.mem_filter.mp (Finset.max'_mem SP ⟨0, h0in⟩)).2
  have hLlt : L < 2 * r := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem SP ⟨0, h0in⟩)).1
  have hLmax : ∀ L', HasPath L' → L' ≤ L := fun L' hL' =>
    Finset.le_max' SP L' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_max L' hL'), hL'⟩)
  have hL1 : 1 ≤ L := by
    obtain ⟨w⟩ := hconn (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩)
    cases w with
    | cons hadj _ =>
      rename_i v _
      exact hLmax 1 ⟨fun t => if t.val = 0 then Sum.inl ⟨0, by omega⟩ else v,
        fun a b hab => by
          have ha := a.isLt; have hb := b.isLt; dsimp only at hab
          split_ifs at hab with ha0 hb0 hb0
          · exact Fin.ext (by omega)
          · exact False.elim (hadj.ne hab)
          · exact False.elim (hadj.ne hab.symm)
          · exact Fin.ext (by omega),
        fun t => by
          have ht : t.val = 0 := by omega
          simp [Fin.castSucc, Fin.succ, ht, hadj]⟩
  obtain ⟨f0, hf0inj, hf0adj⟩ := hLmem
  -- Helper: if `L < 2 * r - 1`, NO cycle of length `L + 1` can exist in `R` (by connectivity -> path `L + 1`)!
  have hno_cyc : L < 2 * r - 1 → ∀ g : Fin (L + 1) → Fin r ⊕ Fin r, Function.Injective g →
      (∀ t : Fin (L + 1), R.Adj (g t) (g ⟨(t.val + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩)) → False := by
    intro hLsmall g hginj hgadj
    let S : Finset (Fin r ⊕ Fin r) := Finset.univ.image g
    have hScard : S.card = L + 1 := by rw [Finset.card_image_of_injective _ hginj]; simp
    have hSlt : S.card < Fintype.card (Fin r ⊕ Fin r) := by simp [hScard]; omega
    have hex_out : ∃ w : Fin r ⊕ Fin r, w ∉ S := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset (Fin r ⊕ Fin r)) ⊆ S := fun w _ => hall w
      have := Finset.card_le_card hsub; rw [Finset.card_univ] at this; omega
    obtain ⟨wout, hwout⟩ := hex_out
    -- Walk from `g 0 ∈ S` to `wout ∉ S`; find first step leaving `S`!
    obtain ⟨p⟩ := hconn.preconnected (g ⟨0, by omega⟩) wout
    have hleave : ∀ {u v : Fin r ⊕ Fin r} (q : R.Walk u v), u ∈ S → v ∉ S →
        ∃ a ∈ S, ∃ b ∉ S, R.Adj a b := by
      intro u v q
      induction q with
      | nil => intro hu hv; exact False.elim (hv hu)
      | @cons a b c hab q' ih =>
        intro ha hc
        by_cases hb : b ∈ S
        · exact ih hb hc
        · exact ⟨a, ha, b, hb, hab⟩
    obtain ⟨a, haS, b, hbNotS, hab⟩ := hleave p (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩) hwout
    obtain ⟨t0, _, rfl⟩ := Finset.mem_image.mp haS
    let f' : Fin (L + 2) → Fin r ⊕ Fin r := fun k =>
      if hk : k.val = 0 then b
      else g ⟨(t0.val + (k.val - 1)) % (L + 1), Nat.mod_lt _ (by omega)⟩
    have hf' : HasPath (L + 1) := by
      refine ⟨f', ?_, ?_⟩
      · intro i j hij; dsimp only [f'] at hij
        have hi := i.isLt; have hj := j.isLt
        split_ifs at hij with hi0 hj0 hj0
        · exact Fin.ext (by omega)
        · exact False.elim (hbNotS (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hij.symm⟩))
        · exact False.elim (hbNotS (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hij⟩))
        · have h1 := congrArg Fin.val (hginj hij); dsimp at h1
          have h2 := @fin_shift_inj (L + 1) t0.val (by omega)
            ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
            (Fin.ext (by dsimp; rw [add_comm (i.val - 1) t0.val, add_comm (j.val - 1) t0.val]; exact h1))
          have h3 := congrArg Fin.val h2; dsimp at h3; exact Fin.ext (by omega)
      · intro t; dsimp only [f']
        have htlt := t.isLt
        by_cases ht0 : t.val = 0
        · rw [dif_pos (by simp [Fin.castSucc, ht0]), dif_neg (by simp [Fin.succ])]
          have hidx : (⟨(t0.val + (t.succ.val - 1)) % (L + 1), Nat.mod_lt _ (by omega)⟩ : Fin (L + 1)) = t0 := by
            apply Fin.ext; dsimp [Fin.succ]; rw [ht0]; simp [Nat.mod_eq_of_lt t0.isLt]
          rw [hidx]; exact hab.symm
        · rw [dif_neg (by simp [Fin.castSucc, ht0]), dif_neg (by simp [Fin.succ])]
          have hidx : (⟨(t0.val + (t.succ.val - 1)) % (L + 1), Nat.mod_lt _ (by omega)⟩ : Fin (L + 1)) =
              ⟨((t0.val + (t.castSucc.val - 1)) % (L + 1) + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp [Fin.castSucc, Fin.succ]
            rw [add_mod_left_eq, show t0.val + (t.val - 1) + 1 = t0.val + t.val by omega]
          rw [hidx]; exact hgadj _
    have := hLmax (L + 1) hf'; omega
  -- Helper: extract alternating `(ux, vy)` from a path `f` of length `L` starting at `Sum.inl x0`
  have hpath_alt : ∀ (f : Fin (L + 1) → Fin r ⊕ Fin r), Function.Injective f →
      (∀ t : Fin L, R.Adj (f t.castSucc) (f t.succ)) →
      ∀ (x0 : Fin r), f ⟨0, by omega⟩ = Sum.inl x0 →
      ∀ t : ℕ, ∀ ht : t ≤ L,
        (t % 2 = 0 → ∃ x : Fin r, f ⟨t, by omega⟩ = Sum.inl x) ∧
        (t % 2 = 1 → ∃ y : Fin r, f ⟨t, by omega⟩ = Sum.inr y) := by
    intro f _ hfa x0 hf0 t
    induction t with
    | zero => intro _; exact ⟨fun _ => ⟨x0, hf0⟩, fun h => by omega⟩
    | succ j ihj =>
      intro hj
      have hprev := ihj (by omega)
      have hadj : R.Adj (f ⟨j, by omega⟩) (f ⟨j + 1, by omega⟩) := hfa ⟨j, by omega⟩
      have hbp := hbip _ _ hadj
      constructor
      · intro hev
        obtain ⟨y, hy⟩ := hprev.2 (by omega)
        rw [hy] at hbp
        rcases hbp with ⟨hL', _⟩ | ⟨_, hL'⟩
        · simp at hL'
        · cases hfj : f ⟨j + 1, by omega⟩ with
          | inl x => exact ⟨x, rfl⟩
          | inr y' => rw [hfj] at hL'; simp at hL'
      · intro hodd
        obtain ⟨x, hx⟩ := hprev.1 (by omega)
        rw [hx] at hbp
        rcases hbp with ⟨_, hR'⟩ | ⟨hR', _⟩
        · cases hfj : f ⟨j + 1, by omega⟩ with
          | inl x' => rw [hfj] at hR'; simp at hR'
          | inr y => exact ⟨y, rfl⟩
        · simp at hR'
  -- Helper: reversing a path of length `L`
  have hrev : ∀ (f : Fin (L + 1) → Fin r ⊕ Fin r), Function.Injective f →
      (∀ t : Fin L, R.Adj (f t.castSucc) (f t.succ)) →
      let g : Fin (L + 1) → Fin r ⊕ Fin r := fun k => f ⟨L - k.val, by have := k.isLt; omega⟩
      Function.Injective g ∧ (∀ t : Fin L, R.Adj (g t.castSucc) (g t.succ)) := by
    intro f hfi hfa g
    refine ⟨?_, ?_⟩
    · intro a b hab
      have h1 := congrArg Fin.val (hfi hab); dsimp at h1
      have ha := a.isLt; have hb := b.isLt; exact Fin.ext (by omega)
    · intro t; dsimp only [g, Fin.castSucc, Fin.succ]
      have htlt := t.isLt
      have h1 := hfa ⟨L - 1 - t.val, by omega⟩
      have he1 : (⟨L - 1 - t.val, by omega⟩ : Fin L).castSucc = ⟨L - (t.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      have he2 : (⟨L - 1 - t.val, by omega⟩ : Fin L).succ = ⟨L - t.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [he1, he2] at h1; exact h1.symm
  -- Helper: `L = 2 * r - 1` immediately gives the Hamiltonian path!
  by_cases hfull : L = 2 * r - 1
  · have hex_f : ∃ f : Fin (L + 1) → Fin r ⊕ Fin r, Function.Injective f ∧
        (∀ t : Fin L, R.Adj (f t.castSucc) (f t.succ)) ∧ ∃ x0 : Fin r, f ⟨0, by omega⟩ = Sum.inl x0 := by
      cases h0 : f0 ⟨0, by omega⟩ with
      | inl x0 => exact ⟨f0, hf0inj, hf0adj, x0, h0⟩
      | inr y0 =>
        -- Reverse `f0`: since `L = 2*r - 1` is odd, `f0 L` must be `Sum.inl x0`!
        let g : Fin (L + 1) → Fin r ⊕ Fin r := fun k => f0 ⟨L - k.val, by have := k.isLt; omega⟩
        obtain ⟨hgi, hga⟩ := hrev f0 hf0inj hf0adj
        -- Parity from `f0 0 = inr y0` -> odd indices are `inl`!
        have hpar0 : ∀ t : ℕ, ∀ ht : t ≤ L,
            (t % 2 = 0 → ∃ y : Fin r, f0 ⟨t, by omega⟩ = Sum.inr y) ∧
            (t % 2 = 1 → ∃ x : Fin r, f0 ⟨t, by omega⟩ = Sum.inl x) := by
          intro t; induction t with
          | zero => intro _; exact ⟨fun _ => ⟨y0, h0⟩, fun h => by omega⟩
          | succ j ihj =>
            intro hj; have hprev := ihj (by omega); have hadj : R.Adj (f0 ⟨j, by omega⟩) (f0 ⟨j + 1, by omega⟩) := hf0adj ⟨j, by omega⟩; have hbp := hbip _ _ hadj
            constructor
            · intro hev; obtain ⟨x, hx⟩ := hprev.2 (by omega); rw [hx] at hbp
              rcases hbp with ⟨_, hR'⟩ | ⟨hR', _⟩
              · cases hfj : f0 ⟨j + 1, by omega⟩ with | inl x' => rw [hfj] at hR'; simp at hR' | inr y => exact ⟨y, rfl⟩
              · simp at hR'
            · intro hodd; obtain ⟨y, hy⟩ := hprev.1 (by omega); rw [hy] at hbp
              rcases hbp with ⟨hL', _⟩ | ⟨_, hL'⟩
              · simp at hL'
              · cases hfj : f0 ⟨j + 1, by omega⟩ with | inl x => exact ⟨x, rfl⟩ | inr y' => rw [hfj] at hL'; simp at hL'
        obtain ⟨x0, hx0⟩ := (hpar0 L le_rfl).2 (by omega)
        exact ⟨g, hgi, hga, x0, by dsimp [g]; simpa using hx0⟩
    obtain ⟨f, hfi, hfa, x0, hf0⟩ := hex_f
    have hpar := hpath_alt f hfi hfa x0 hf0
    let ux : Fin r → Fin r := fun i => (hpar (2 * i.val) (by have := i.isLt; omega)).1 (by omega) |>.choose
    let vy : Fin r → Fin r := fun i => (hpar (2 * i.val + 1) (by have := i.isLt; omega)).2 (by omega) |>.choose
    have hux : ∀ i : Fin r, f ⟨2 * i.val, by have := i.isLt; omega⟩ = Sum.inl (ux i) :=
      fun i => ((hpar (2 * i.val) (by have := i.isLt; omega)).1 (by omega)).choose_spec
    have hvy : ∀ i : Fin r, f ⟨2 * i.val + 1, by have := i.isLt; omega⟩ = Sum.inr (vy i) :=
      fun i => ((hpar (2 * i.val + 1) (by have := i.isLt; omega)).2 (by omega)).choose_spec
    refine ⟨ux, vy, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      have h1 := congrArg Fin.val (hfi ((hux a).trans ((congrArg Sum.inl hab).trans (hux b).symm)))
      dsimp at h1; exact Fin.ext (by omega)
    · intro a b hab
      have h1 := congrArg Fin.val (hfi ((hvy a).trans ((congrArg Sum.inr hab).trans (hvy b).symm)))
      dsimp at h1; exact Fin.ext (by omega)
    · intro i; have hi := i.isLt
      have h1 := hfa ⟨2 * i.val, by omega⟩
      have he1 : (⟨2 * i.val, by omega⟩ : Fin L).castSucc = ⟨2 * i.val, by omega⟩ := rfl
      have he2 : (⟨2 * i.val, by omega⟩ : Fin L).succ = ⟨2 * i.val + 1, by omega⟩ := rfl
      rw [he1, he2, hux i, hvy i] at h1; exact h1
    · intro i; have hi := i.isLt
      have h1 := hfa ⟨2 * i.val + 1, by omega⟩
      have he1 : (⟨2 * i.val + 1, by omega⟩ : Fin L).castSucc = ⟨2 * i.val + 1, by omega⟩ := rfl
      have he2 : (⟨2 * i.val + 1, by omega⟩ : Fin L).succ = ⟨2 * (i.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [he1, he2, hvy ⟨i.val, by omega⟩, hux ⟨i.val + 1, by omega⟩] at h1; exact h1
  · -- `L < 2 * r - 1`: derive contradiction!
    exfalso
    have hLsmall : L < 2 * r - 1 := by omega
    -- First handle odd `L` (`L = 2 * k - 1`, `k < r`): Ore cycle + connectivity!
    by_cases hLodd : L % 2 = 1
    · have hex_f : ∃ f : Fin (L + 1) → Fin r ⊕ Fin r, Function.Injective f ∧
          (∀ t : Fin L, R.Adj (f t.castSucc) (f t.succ)) ∧ ∃ x0 : Fin r, f ⟨0, by omega⟩ = Sum.inl x0 := by
        cases h0 : f0 ⟨0, by omega⟩ with
        | inl x0 => exact ⟨f0, hf0inj, hf0adj, x0, h0⟩
        | inr y0 =>
          let g : Fin (L + 1) → Fin r ⊕ Fin r := fun k => f0 ⟨L - k.val, by have := k.isLt; omega⟩
          obtain ⟨hgi, hga⟩ := hrev f0 hf0inj hf0adj
          have hpar0 : ∀ t : ℕ, ∀ ht : t ≤ L,
              (t % 2 = 0 → ∃ y : Fin r, f0 ⟨t, by omega⟩ = Sum.inr y) ∧
              (t % 2 = 1 → ∃ x : Fin r, f0 ⟨t, by omega⟩ = Sum.inl x) := by
            intro t; induction t with
            | zero => intro _; exact ⟨fun _ => ⟨y0, h0⟩, fun h => by omega⟩
            | succ j ihj =>
              intro hj; have hprev := ihj (by omega); have hadj : R.Adj (f0 ⟨j, by omega⟩) (f0 ⟨j + 1, by omega⟩) := hf0adj ⟨j, by omega⟩; have hbp := hbip _ _ hadj
              constructor
              · intro hev; obtain ⟨x, hx⟩ := hprev.2 (by omega); rw [hx] at hbp
                rcases hbp with ⟨_, hR'⟩ | ⟨hR', _⟩
                · cases hfj : f0 ⟨j + 1, by omega⟩ with | inl x' => rw [hfj] at hR'; simp at hR' | inr y => exact ⟨y, rfl⟩
                · simp at hR'
              · intro hodd; obtain ⟨y, hy⟩ := hprev.1 (by omega); rw [hy] at hbp
                rcases hbp with ⟨hL', _⟩ | ⟨_, hL'⟩
                · simp at hL'
                · cases hfj : f0 ⟨j + 1, by omega⟩ with | inl x => exact ⟨x, rfl⟩ | inr y' => rw [hfj] at hL'; simp at hL'
          obtain ⟨x0, hx0⟩ := (hpar0 L le_rfl).2 hLodd
          exact ⟨g, hgi, hga, x0, by dsimp [g]; simpa using hx0⟩
      obtain ⟨f, hfi, hfa, x0, hf0⟩ := hex_f
      have hpar := hpath_alt f hfi hfa x0 hf0
      set k := (L + 1) / 2
      have hk_eq : L + 1 = 2 * k := by omega
      have hkr : k < r := by omega
      obtain ⟨yL, hyL⟩ := (hpar L le_rfl).2 hLodd
      -- `¬ R.Adj (inl x0) (inr yL)` (else `f` is a cycle of length `L + 1`)
      have hno0L : ¬ R.Adj (Sum.inl x0) (Sum.inr yL) := by
        intro hadj
        refine hno_cyc hLsmall f hfi fun t => ?_
        have htlt := t.isLt
        by_cases htl : t.val < L
        · have hmod : (t.val + 1) % (L + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hidx : (⟨(t.val + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ : Fin (L + 1)) = (⟨t.val, htl⟩ : Fin L).succ :=
            Fin.ext (by dsimp [Fin.succ]; exact hmod)
          rw [hidx]; exact hfa ⟨t.val, htl⟩
        · have hteq : t.val = L := by omega
          have hmod : (t.val + 1) % (L + 1) = 0 := by rw [hteq, Nat.mod_self]
          have he1 : t = ⟨L, by omega⟩ := Fin.ext hteq
          have he2 : (⟨(t.val + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ : Fin (L + 1)) = ⟨0, by omega⟩ := Fin.ext hmod
          rw [he2, he1, hyL, hf0]; exact hadj.symm
      -- Every neighbor of `x0` lies in `{f (2i+1) | i < k}`, and every neighbor of `yL` lies in `{f (2i) | i < k}`!
      have hN0_on : ∀ b : Fin r, R.Adj (Sum.inl x0) (Sum.inr b) → ∃ i : Fin k, f ⟨2 * i.val + 1, by have := i.isLt; omega⟩ = Sum.inr b := by
        intro b hb
        by_contra hnot; push Not at hnot
        have hnotf : ∀ t : Fin (L + 1), f t ≠ Sum.inr b := by
          intro t ht
          by_cases hte : t.val % 2 = 0
          · obtain ⟨x, hx⟩ := (hpar t.val (by have := t.isLt; omega)).1 hte
            rw [ht] at hx; cases hx
          · exact hnot ⟨t.val / 2, by have := t.isLt; omega⟩ (by
              have heq : (⟨2 * (t.val / 2) + 1, by have := t.isLt; omega⟩ : Fin (L + 1)) = t := Fin.ext (by dsimp; omega)
              rw [heq]; exact ht)
        let f' : Fin (L + 2) → Fin r ⊕ Fin r := fun t => if ht0 : t.val = 0 then Sum.inr b else f ⟨t.val - 1, by have := t.isLt; omega⟩
        have hf' : HasPath (L + 1) := by
          refine ⟨f', ?_, ?_⟩
          · intro u v huv; dsimp only [f'] at huv
            have hu := u.isLt; have hv := v.isLt
            split_ifs at huv with hu0 hv0 hv0
            · exact Fin.ext (by omega)
            · exact False.elim (hnotf _ huv.symm)
            · exact False.elim (hnotf _ huv)
            · have := congrArg Fin.val (hfi huv); dsimp at this; exact Fin.ext (by omega)
          · intro t; dsimp only [f']; have htlt := t.isLt
            by_cases ht0 : t.val = 0
            · rw [dif_pos (by simp [Fin.castSucc, ht0]), dif_neg (by simp [Fin.succ])]
              have he : (⟨t.succ.val - 1, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp [Fin.succ]; omega)
              rw [he, hf0]; exact hb.symm
            · rw [dif_neg (by simp [Fin.castSucc, ht0]), dif_neg (by simp [Fin.succ])]
              have h1 := hfa ⟨t.val - 1, by omega⟩
              have he1 : (⟨t.val - 1, by omega⟩ : Fin L).castSucc = ⟨t.castSucc.val - 1, by omega⟩ := rfl
              have he2 : (⟨t.val - 1, by omega⟩ : Fin L).succ = ⟨t.succ.val - 1, by omega⟩ := Fin.ext (by dsimp [Fin.succ]; omega)
              rw [he1, he2] at h1; exact h1
        have := hLmax (L + 1) hf'; omega
      have hNL_on : ∀ a : Fin r, R.Adj (Sum.inl a) (Sum.inr yL) → ∃ i : Fin k, f ⟨2 * i.val, by have := i.isLt; omega⟩ = Sum.inl a := by
        intro a ha
        by_contra hnot; push Not at hnot
        have hnotf : ∀ t : Fin (L + 1), f t ≠ Sum.inl a := by
          intro t ht
          by_cases hte : t.val % 2 = 0
          · exact hnot ⟨t.val / 2, by have := t.isLt; omega⟩ (by
              have heq : (⟨2 * (t.val / 2), by have := t.isLt; omega⟩ : Fin (L + 1)) = t := Fin.ext (by dsimp; omega)
              rw [heq]; exact ht)
          · obtain ⟨y, hy⟩ := (hpar t.val (by have := t.isLt; omega)).2 (by omega)
            rw [ht] at hy; cases hy
        let f' : Fin (L + 2) → Fin r ⊕ Fin r := fun t => if htl : t.val ≤ L then f ⟨t.val, by omega⟩ else Sum.inl a
        have hf' : HasPath (L + 1) := by
          refine ⟨f', ?_, ?_⟩
          · intro u v huv; dsimp only [f'] at huv
            have hu := u.isLt; have hv := v.isLt
            split_ifs at huv with hul hvl hvl
            · have := congrArg Fin.val (hfi huv); dsimp at this; exact Fin.ext this
            · exact False.elim (hnotf _ huv)
            · exact False.elim (hnotf _ huv.symm)
            · exact Fin.ext (by omega)
          · intro t; dsimp only [f']; have htlt := t.isLt
            by_cases htl : t.val < L
            · rw [dif_pos (by simp [Fin.castSucc]; omega), dif_pos (by simp [Fin.succ]; omega)]
              exact hfa ⟨t.val, htl⟩
            · rw [dif_pos (by simp [Fin.castSucc]; omega), dif_neg (by simp [Fin.succ]; omega)]
              have he : (⟨t.castSucc.val, by simp; omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext (by simp; omega)
              rw [he, hyL]; exact ha.symm
        have := hLmax (L + 1) hf'; omega
      -- Disjointness of `Aset, Bset ⊆ Fin k`: Ore flip creates a cycle of length `L + 1`!
      let Aset : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => R.Adj (Sum.inl x0) (f ⟨2 * i.val + 1, by have := i.isLt; omega⟩))
      let Bset : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => R.Adj (f ⟨2 * i.val, by have := i.isLt; omega⟩) (Sum.inr yL))
      have hdisjAB : Disjoint Aset Bset := by
        rw [Finset.disjoint_left]; intro i hiA hiB
        have hA := (Finset.mem_filter.mp hiA).2
        have hB := (Finset.mem_filter.mp hiB).2
        have hilt := i.isLt
        -- Ore flip cycle: `f 0, f 1, ..., f (2i), f L, f (L-1), ..., f (2i+1)`!
        let g : Fin (L + 1) → Fin r ⊕ Fin r := fun t =>
          if ht : t.val ≤ 2 * i.val then f t
          else f ⟨L - (t.val - (2 * i.val + 1)), by have := t.isLt; omega⟩
        refine hno_cyc hLsmall g ?_ ?_
        · intro u v huv; dsimp only [g] at huv
          have hu := u.isLt; have hv := v.isLt
          split_ifs at huv with hu' hv' hv'
          · exact hfi huv
          · have := congrArg Fin.val (hfi huv); dsimp at this; omega
          · have := congrArg Fin.val (hfi huv); dsimp at this; omega
          · have := congrArg Fin.val (hfi huv); dsimp at this; exact Fin.ext (by omega)
        · intro t; dsimp only [g]; have htlt := t.isLt
          by_cases ht1 : t.val < 2 * i.val
          · rw [dif_pos (by omega)]
            have hmod : (t.val + 1) % (L + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [dif_pos (by omega)]
            have he : (⟨(t.val + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ : Fin (L + 1)) = (⟨t.val, by omega⟩ : Fin L).succ :=
              Fin.ext (by dsimp [Fin.succ]; exact hmod)
            rw [he]; exact hfa ⟨t.val, by omega⟩
          · by_cases ht2 : t.val = 2 * i.val
            · rw [dif_pos (by omega)]
              have hmod : (t.val + 1) % (L + 1) = 2 * i.val + 1 := by rw [ht2]; exact Nat.mod_eq_of_lt (by omega)
              rw [dif_neg (by omega)]
              have he1 : t = ⟨2 * i.val, by omega⟩ := Fin.ext ht2
              have he2 : (⟨L - ((t.val + 1) % (L + 1) - (2 * i.val + 1)), by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ :=
                Fin.ext (by dsimp; rw [hmod, Nat.sub_self, Nat.sub_zero])
              rw [he2, he1, hyL]; exact hB
            · by_cases htl : t.val = L
              · rw [dif_neg (by omega)]
                have hmod : (t.val + 1) % (L + 1) = 0 := by rw [htl, Nat.mod_self]
                rw [dif_pos (by omega)]
                have he1 : (⟨L - (t.val - (2 * i.val + 1)), by omega⟩ : Fin (L + 1)) = ⟨2 * i.val + 1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                have he2 : (⟨(t.val + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ : Fin (L + 1)) = ⟨0, by omega⟩ := Fin.ext hmod
                rw [he1, he2, hf0]; exact hA.symm
              · rw [dif_neg (by omega)]
                have hmod : (t.val + 1) % (L + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
                rw [dif_neg (by omega)]
                have h1 := hfa ⟨L - (t.val + 1 - (2 * i.val + 1)), by omega⟩
                have he1 : (⟨L - (t.val + 1 - (2 * i.val + 1)), by omega⟩ : Fin L).castSucc =
                    ⟨L - ((t.val + 1) % (L + 1) - (2 * i.val + 1)), by omega⟩ := Fin.ext (by dsimp [Fin.castSucc]; rw [hmod])
                have he2 : (⟨L - (t.val + 1 - (2 * i.val + 1)), by omega⟩ : Fin L).succ =
                    ⟨L - (t.val - (2 * i.val + 1)), by omega⟩ := Fin.ext (by dsimp [Fin.succ]; omega)
                rw [he1, he2] at h1; exact h1.symm
      have hdegA_le : (Finset.univ.filter (fun b : Fin r => R.Adj (Sum.inl x0) (Sum.inr b))).card ≤ Aset.card := by
        refine Finset.card_le_card_of_injOn (fun b =>
          if h : R.Adj (Sum.inl x0) (Sum.inr b) then (hN0_on b h).choose else ⟨0, by omega⟩) ?_ ?_
        · intro b hb; rw [Finset.mem_coe, Finset.mem_filter] at hb
          simp only [dif_pos hb.2, Finset.mem_coe, Aset, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(hN0_on b hb.2).choose_spec]; exact hb.2
        · intro b1 hb1 b2 hb2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hb1 hb2
          simp only [dif_pos hb1.2, dif_pos hb2.2] at heq
          have h1 := (hN0_on b1 hb1.2).choose_spec
          have h2 := (hN0_on b2 hb2.2).choose_spec
          rw [heq] at h1; exact Sum.inr.inj (h1.symm.trans h2)
      have hdegB_le : (Finset.univ.filter (fun a : Fin r => R.Adj (Sum.inl a) (Sum.inr yL))).card ≤ Bset.card := by
        refine Finset.card_le_card_of_injOn (fun a =>
          if h : R.Adj (Sum.inl a) (Sum.inr yL) then (hNL_on a h).choose else ⟨0, by omega⟩) ?_ ?_
        · intro a ha; rw [Finset.mem_coe, Finset.mem_filter] at ha
          simp only [dif_pos ha.2, Finset.mem_coe, Bset, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(hNL_on a ha.2).choose_spec]; exact ha.2
        · intro a1 ha1 a2 ha2 heq; rw [Finset.mem_coe, Finset.mem_filter] at ha1 ha2
          simp only [dif_pos ha1.2, dif_pos ha2.2] at heq
          have h1 := (hNL_on a1 ha1.2).choose_spec
          have h2 := (hNL_on a2 ha2.2).choose_spec
          rw [heq] at h1; exact Sum.inl.inj (h1.symm.trans h2)
      have hAB_le : Aset.card + Bset.card ≤ k := by
        calc Aset.card + Bset.card = (Aset ∪ Bset).card := (Finset.card_union_of_disjoint hdisjAB).symm
          _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
          _ = k := by simp
      have hore0 := hore x0 yL hno0L
      omega
    · -- Even `L = 2 * k` (`k < r`): kill assuming `f0 0 = Sum.inl x0` (or symmetric `Sum.inr y0`)!
      have hLeven : L % 2 = 0 := by omega
      set k := L / 2
      have hk_eq : L = 2 * k := by omega
      have hkr : k < r := by omega
      -- Symmetric killer for any graph `R'` with the same `HasPath`-maximality `L = 2 * k` and `f 0 = Sum.inl x0`!
      have hkill_even : ∀ (R' : SimpleGraph (Fin r ⊕ Fin r)), IsBip R' →
          (∀ x y : Fin r, ¬ R'.Adj (Sum.inl x) (Sum.inr y) →
            r ≤ (Finset.univ.filter (fun b : Fin r => R'.Adj (Sum.inl x) (Sum.inr b))).card +
                (Finset.univ.filter (fun a : Fin r => R'.Adj (Sum.inl a) (Sum.inr y))).card) →
          (∀ g : Fin (L + 2) → Fin r ⊕ Fin r, Function.Injective g →
            (∀ t : Fin (L + 1), R'.Adj (g t.castSucc) (g t.succ)) → False) →
          ∀ (f : Fin (L + 1) → Fin r ⊕ Fin r), Function.Injective f →
            (∀ t : Fin L, R'.Adj (f t.castSucc) (f t.succ)) →
            ∀ x0 : Fin r, f ⟨0, by omega⟩ = Sum.inl x0 → False := by
        intro R' hbip' hore' hnoL1 f hfi hfa x0 hf0
        have hpar : ∀ t : ℕ, ∀ ht : t ≤ L,
            (t % 2 = 0 → ∃ x : Fin r, f ⟨t, by omega⟩ = Sum.inl x) ∧
            (t % 2 = 1 → ∃ y : Fin r, f ⟨t, by omega⟩ = Sum.inr y) := by
          intro t; induction t with
          | zero => intro _; exact ⟨fun _ => ⟨x0, hf0⟩, fun h => by omega⟩
          | succ j ihj =>
            intro hj; have hprev := ihj (by omega); have hadj : R'.Adj (f ⟨j, by omega⟩) (f ⟨j + 1, by omega⟩) := hfa ⟨j, by omega⟩; have hbp := hbip' _ _ hadj
            constructor
            · intro hev; obtain ⟨y, hy⟩ := hprev.2 (by omega); rw [hy] at hbp
              rcases hbp with ⟨hL', _⟩ | ⟨_, hL'⟩
              · simp at hL'
              · cases hfj : f ⟨j + 1, by omega⟩ with | inl x => exact ⟨x, rfl⟩ | inr y' => rw [hfj] at hL'; simp at hL'
            · intro hodd; obtain ⟨x, hx⟩ := hprev.1 (by omega); rw [hx] at hbp
              rcases hbp with ⟨_, hR'⟩ | ⟨hR', _⟩
              · cases hfj : f ⟨j + 1, by omega⟩ with | inl x' => rw [hfj] at hR'; simp at hR' | inr y => exact ⟨y, rfl⟩
              · simp at hR'
        -- Pick `ystar : Fin r` NOT appearing among `{f (2i+1) | i < k}`!
        let fY : Finset (Fin r) := Finset.univ.filter (fun y : Fin r => ∃ t : Fin (L + 1), f t = Sum.inr y)
        have hfY_le : fY.card ≤ k := by
          refine le_trans (Finset.card_le_card_of_injOn (fun y =>
            if h : ∃ t : Fin (L + 1), f t = Sum.inr y then
              (⟨h.choose.val / 2, by
                have hlt := h.choose.isLt
                have hodd : h.choose.val % 2 = 1 := by
                  by_contra hev
                  obtain ⟨x, hx⟩ := (hpar h.choose.val (by omega)).1 (by omega)
                  have hfeq : (⟨h.choose.val, by omega⟩ : Fin (L + 1)) = h.choose := Fin.ext rfl
                  rw [hfeq, h.choose_spec] at hx; cases hx
                omega⟩ : Fin k)
            else ⟨0, by omega⟩) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_) (by simp)
          intro y1 hy1 y2 hy2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hy1 hy2
          simp only [dif_pos hy1.2, dif_pos hy2.2] at heq
          set t1 := hy1.2.choose; set t2 := hy2.2.choose
          have ht1 : f t1 = Sum.inr y1 := hy1.2.choose_spec
          have ht2 : f t2 = Sum.inr y2 := hy2.2.choose_spec
          have ht1odd : t1.val % 2 = 1 := by
            by_contra h; obtain ⟨x, hx⟩ := (hpar t1.val (by have := t1.isLt; omega)).1 (by omega)
            rw [ht1] at hx; cases hx
          have ht2odd : t2.val % 2 = 1 := by
            by_contra h; obtain ⟨x, hx⟩ := (hpar t2.val (by have := t2.isLt; omega)).1 (by omega)
            rw [ht2] at hx; cases hx
          have hdiv : t1.val / 2 = t2.val / 2 := congrArg Fin.val heq
          have ht12 : t1 = t2 := Fin.ext (by omega)
          rw [ht12] at ht1; exact Sum.inr.inj (ht1.symm.trans ht2)
        have hex_ys : (Finset.univ \ fY).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hemp
          have hsub : (Finset.univ : Finset (Fin r)) ⊆ fY := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have := Finset.card_le_card hsub; simp at this; omega
        obtain ⟨ys, hys⟩ := hex_ys
        have hys_not : ∀ t : Fin (L + 1), f t ≠ Sum.inr ys := by
          intro t ht; exact (Finset.mem_sdiff.mp hys).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht⟩)
        -- `¬ R'.Adj (inl x0) (inr ys)` and `¬ R'.Adj (f L) (inr ys)` (else extend `f` to `L + 1`!)
        have hno0ys : ¬ R'.Adj (Sum.inl x0) (Sum.inr ys) := by
          intro hadj
          let g : Fin (L + 2) → Fin r ⊕ Fin r := fun t => if ht0 : t.val = 0 then Sum.inr ys else f ⟨t.val - 1, by have := t.isLt; omega⟩
          refine hnoL1 g ?_ ?_
          · intro u v huv; dsimp only [g] at huv; have hu := u.isLt; have hv := v.isLt
            split_ifs at huv with hu0 hv0 hv0
            · exact Fin.ext (by omega)
            · exact False.elim (hys_not _ huv.symm)
            · exact False.elim (hys_not _ huv)
            · have := congrArg Fin.val (hfi huv); dsimp at this; exact Fin.ext (by omega)
          · intro t; dsimp only [g]; have htlt := t.isLt
            by_cases ht0 : t.val = 0
            · rw [dif_pos (by simp [Fin.castSucc, ht0]), dif_neg (by simp [Fin.succ])]
              have he : (⟨t.succ.val - 1, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp [Fin.succ]; omega)
              rw [he, hf0]; exact hadj.symm
            · rw [dif_neg (by simp [Fin.castSucc, ht0]), dif_neg (by simp [Fin.succ])]
              have h1 := hfa ⟨t.val - 1, by omega⟩
              have he1 : (⟨t.val - 1, by omega⟩ : Fin L).castSucc = ⟨t.castSucc.val - 1, by omega⟩ := rfl
              have he2 : (⟨t.val - 1, by omega⟩ : Fin L).succ = ⟨t.succ.val - 1, by omega⟩ := Fin.ext (by dsimp [Fin.succ]; omega)
              rw [he1, he2] at h1; exact h1
        have hnoLys : ¬ R'.Adj (f ⟨L, by omega⟩) (Sum.inr ys) := by
          intro hadj
          let g : Fin (L + 2) → Fin r ⊕ Fin r := fun t => if htl : t.val ≤ L then f ⟨t.val, by omega⟩ else Sum.inr ys
          refine hnoL1 g ?_ ?_
          · intro u v huv; dsimp only [g] at huv; have hu := u.isLt; have hv := v.isLt
            split_ifs at huv with hul hvl hvl
            · exact Fin.ext (by simpa using congrArg Fin.val (hfi huv))
            · exact False.elim (hys_not _ huv)
            · exact False.elim (hys_not _ huv.symm)
            · exact Fin.ext (by omega)
          · intro t; dsimp only [g]; have htlt := t.isLt
            by_cases htl : t.val < L
            · rw [dif_pos (by simp [Fin.castSucc]; omega), dif_pos (by simp [Fin.succ]; omega)]; exact hfa ⟨t.val, htl⟩
            · rw [dif_pos (by simp [Fin.castSucc]; omega), dif_neg (by simp [Fin.succ]; omega)]
              have he : (⟨t.castSucc.val, by simp; omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext (by simp; omega)
              rw [he]; exact hadj
        -- Every neighbor of `x0` is `f (2i+1)` for some `i : Fin k`
        have hN0_on : ∀ b : Fin r, R'.Adj (Sum.inl x0) (Sum.inr b) → ∃ i : Fin k, f ⟨2 * i.val + 1, by have := i.isLt; omega⟩ = Sum.inr b := by
          intro b hb
          by_contra hnot; push Not at hnot
          have hnotf : ∀ t : Fin (L + 1), f t ≠ Sum.inr b := by
            intro t ht
            by_cases hte : t.val % 2 = 0
            · obtain ⟨x, hx⟩ := (hpar t.val (by have := t.isLt; omega)).1 hte; rw [ht] at hx; cases hx
            · exact hnot ⟨t.val / 2, by have := t.isLt; omega⟩ (by
                have he : (⟨2 * (t.val / 2) + 1, by have := t.isLt; omega⟩ : Fin (L + 1)) = t := Fin.ext (by dsimp; omega)
                rw [he]; exact ht)
          let g : Fin (L + 2) → Fin r ⊕ Fin r := fun t => if ht0 : t.val = 0 then Sum.inr b else f ⟨t.val - 1, by have := t.isLt; omega⟩
          refine hnoL1 g ?_ ?_
          · intro u v huv; dsimp only [g] at huv; have hu := u.isLt; have hv := v.isLt
            split_ifs at huv with hu0 hv0 hv0
            · exact Fin.ext (by omega)
            · exact False.elim (hnotf _ huv.symm)
            · exact False.elim (hnotf _ huv)
            · have := congrArg Fin.val (hfi huv); dsimp at this; exact Fin.ext (by omega)
          · intro t; dsimp only [g]; have htlt := t.isLt
            by_cases ht0 : t.val = 0
            · rw [dif_pos (by simp [Fin.castSucc, ht0]), dif_neg (by simp [Fin.succ])]
              have he : (⟨t.succ.val - 1, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp [Fin.succ]; omega)
              rw [he, hf0]; exact hb.symm
            · rw [dif_neg (by simp [Fin.castSucc, ht0]), dif_neg (by simp [Fin.succ])]
              have h1 := hfa ⟨t.val - 1, by omega⟩
              have he1 : (⟨t.val - 1, by omega⟩ : Fin L).castSucc = ⟨t.castSucc.val - 1, by omega⟩ := rfl
              have he2 : (⟨t.val - 1, by omega⟩ : Fin L).succ = ⟨t.succ.val - 1, by omega⟩ := Fin.ext (by dsimp [Fin.succ]; omega)
              rw [he1, he2] at h1; exact h1
        -- For every `i : Fin k`, NOT (`R'.Adj (inl x0) (f (2i+1)) ∧ R'.Adj (f (2i)) (inr ys)`)!
        let Aset : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => R'.Adj (Sum.inl x0) (f ⟨2 * i.val + 1, by have := i.isLt; omega⟩))
        let Bset : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => R'.Adj (f ⟨2 * i.val, by have := i.isLt; omega⟩) (Sum.inr ys))
        have hdisjAB : Disjoint Aset Bset := by
          rw [Finset.disjoint_left]; intro i hiA hiB
          have hA := (Finset.mem_filter.mp hiA).2
          have hB := (Finset.mem_filter.mp hiB).2
          have hilt := i.isLt
          -- Path of length `L + 1`: `inr ys - f (2i) - f (2i - 1) - ... - f 0 - f (2i + 1) - ... - f L`!
          let g : Fin (L + 2) → Fin r ⊕ Fin r := fun t =>
            if ht0 : t.val = 0 then Sum.inr ys
            else if hti : t.val ≤ 2 * i.val + 1 then f ⟨2 * i.val + 1 - t.val, by omega⟩
            else f ⟨t.val - 1, by have := t.isLt; omega⟩
          refine hnoL1 g ?_ ?_
          · intro u v huv; dsimp only [g] at huv; have hu := u.isLt; have hv := v.isLt
            split_ifs at huv with hu0 hv0 hvi hui hv0' hvi' hu0' hvi''
            · exact Fin.ext (by omega)
            · exact False.elim (hys_not _ huv.symm)
            · exact False.elim (hys_not _ huv.symm)
            · exact False.elim (hys_not _ huv)
            · have := congrArg Fin.val (hfi huv); dsimp at this; exact Fin.ext (by omega)
            · have := congrArg Fin.val (hfi huv); dsimp at this; omega
            · exact False.elim (hys_not _ huv)
            · have := congrArg Fin.val (hfi huv); dsimp at this; omega
            · have := congrArg Fin.val (hfi huv); dsimp at this; exact Fin.ext (by omega)
          · intro t; dsimp only [g]; have htlt := t.isLt
            by_cases ht0 : t.val = 0
            · rw [dif_pos (by simp [Fin.castSucc, ht0]), dif_neg (by simp [Fin.succ]), dif_pos (by simp [Fin.succ]; omega)]
              have he : (⟨2 * i.val + 1 - t.succ.val, by omega⟩ : Fin (L + 1)) = ⟨2 * i.val, by omega⟩ :=
                Fin.ext (by dsimp [Fin.succ]; omega)
              rw [he]; exact hB.symm
            · by_cases ht1 : t.val < 2 * i.val + 1
              · rw [dif_neg (by simp [Fin.castSucc, ht0]), dif_pos (by simp [Fin.castSucc]; omega),
                    dif_neg (by simp [Fin.succ]), dif_pos (by simp [Fin.succ]; omega)]
                have h1 := hfa ⟨2 * i.val - t.val, by omega⟩
                have he1 : (⟨2 * i.val - t.val, by omega⟩ : Fin L).castSucc = ⟨2 * i.val + 1 - t.succ.val, by omega⟩ :=
                  Fin.ext (by dsimp [Fin.castSucc, Fin.succ]; omega)
                have he2 : (⟨2 * i.val - t.val, by omega⟩ : Fin L).succ = ⟨2 * i.val + 1 - t.castSucc.val, by omega⟩ :=
                  Fin.ext (by dsimp [Fin.castSucc, Fin.succ]; omega)
                rw [he1, he2] at h1; exact h1.symm
              · by_cases ht2 : t.val = 2 * i.val + 1
                · rw [dif_neg (by simp [Fin.castSucc, ht0]), dif_pos (by simp [Fin.castSucc]; omega),
                      dif_neg (by simp [Fin.succ]), dif_neg (by simp [Fin.succ]; omega)]
                  have he1 : (⟨2 * i.val + 1 - t.castSucc.val, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ :=
                    Fin.ext (by dsimp [Fin.castSucc]; omega)
                  have he2 : (⟨t.succ.val - 1, by omega⟩ : Fin (L + 1)) = ⟨2 * i.val + 1, by omega⟩ :=
                    Fin.ext (by dsimp [Fin.succ]; omega)
                  rw [he1, he2, hf0]; exact hA
                · rw [dif_neg (by simp [Fin.castSucc, ht0]), dif_neg (by simp [Fin.castSucc]; omega),
                      dif_neg (by simp [Fin.succ]), dif_neg (by simp [Fin.succ]; omega)]
                  have h1 := hfa ⟨t.val - 1, by omega⟩
                  have he1 : (⟨t.val - 1, by omega⟩ : Fin L).castSucc = ⟨t.castSucc.val - 1, by omega⟩ := rfl
                  have he2 : (⟨t.val - 1, by omega⟩ : Fin L).succ = ⟨t.succ.val - 1, by omega⟩ := Fin.ext (by dsimp [Fin.succ]; omega)
                  rw [he1, he2] at h1; exact h1
        have hdegA_le : (Finset.univ.filter (fun b : Fin r => R'.Adj (Sum.inl x0) (Sum.inr b))).card ≤ Aset.card := by
          refine Finset.card_le_card_of_injOn (fun b =>
            if h : R'.Adj (Sum.inl x0) (Sum.inr b) then (hN0_on b h).choose else ⟨0, by omega⟩) ?_ ?_
          · intro b hb; rw [Finset.mem_coe, Finset.mem_filter] at hb
            simp only [dif_pos hb.2, Finset.mem_coe, Aset, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [(hN0_on b hb.2).choose_spec]; exact hb.2
          · intro b1 hb1 b2 hb2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hb1 hb2
            simp only [dif_pos hb1.2, dif_pos hb2.2] at heq
            have h1 := (hN0_on b1 hb1.2).choose_spec; have h2 := (hN0_on b2 hb2.2).choose_spec
            rw [heq] at h1; exact Sum.inr.inj (h1.symm.trans h2)
        -- Split `N(ys)` into `onP = {a | ∃ i : Fin (k + 1), f (2i) = inl a}` and `offP` (`card <= r - (k + 1)`)!
        let fX : Finset (Fin r) := Finset.univ.filter (fun a : Fin r => ∃ i : Fin (k + 1), f ⟨2 * i.val, by have := i.isLt; omega⟩ = Sum.inl a)
        have hfX_card : fX.card = k + 1 := by
          have hbij : fX.card = (Finset.univ : Finset (Fin (k + 1))).card := by
            apply Finset.card_bij (fun a ha => (Finset.mem_filter.mp ha).2.choose)
            · intro _ _; exact Finset.mem_univ _
            · intro a1 ha1 a2 ha2 heq
              have h1 := (Finset.mem_filter.mp ha1).2.choose_spec
              have h2 := (Finset.mem_filter.mp ha2).2.choose_spec
              rw [heq] at h1; exact Sum.inl.inj (h1.symm.trans h2)
            · intro i _
              obtain ⟨a, ha⟩ := (hpar (2 * i.val) (by have := i.isLt; omega)).1 (by omega)
              refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ha⟩, ?_⟩
              have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ha⟩ : a ∈ fX)).2.choose_spec
              have h2 := congrArg Fin.val (hfi (h1.trans ha.symm)); dsimp at h2; exact Fin.ext (by omega)
          rw [hbij]; simp
        have hNys_le : (Finset.univ.filter (fun a : Fin r => R'.Adj (Sum.inl a) (Sum.inr ys))).card ≤ Bset.card + (r - (k + 1)) := by
          let Nys := Finset.univ.filter (fun a : Fin r => R'.Adj (Sum.inl a) (Sum.inr ys))
          have hsub : Nys ⊆ (Nys ∩ fX) ∪ (Finset.univ \ fX) := by
            intro a ha
            by_cases h : a ∈ fX
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
          have hon_le : (Nys ∩ fX).card ≤ Bset.card := by
            refine Finset.card_le_card_of_injOn (fun a =>
              if h : a ∈ fX then
                let idx := (Finset.mem_filter.mp h).2.choose
                if hlt : idx.val < k then ⟨idx.val, hlt⟩ else ⟨0, by omega⟩
              else ⟨0, by omega⟩) ?_ ?_
            · intro a ha
              rw [Finset.mem_coe, Finset.mem_inter] at ha
              have haN : R'.Adj (Sum.inl a) (Sum.inr ys) := (Finset.mem_filter.mp ha.1).2
              set idx := (Finset.mem_filter.mp ha.2).2.choose
              have hidx : f ⟨2 * idx.val, by have := idx.isLt; omega⟩ = Sum.inl a := (Finset.mem_filter.mp ha.2).2.choose_spec
              have hlt : idx.val < k := by
                by_contra hge
                have heq : 2 * idx.val = L := by have := idx.isLt; omega
                have hfeq : f ⟨L, by omega⟩ = Sum.inl a := by
                  have : (⟨2 * idx.val, by have := idx.isLt; omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext heq
                  rw [← this]; exact hidx
                rw [← hfeq] at haN; exact hnoLys haN
              dsimp only
              rw [dif_pos ha.2, dif_pos hlt]
              refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
              rw [hidx]; exact haN
            · intro a1 ha1 a2 ha2 heq
              rw [Finset.mem_coe, Finset.mem_inter] at ha1 ha2
              have ha1N : R'.Adj (Sum.inl a1) (Sum.inr ys) := (Finset.mem_filter.mp ha1.1).2
              have ha2N : R'.Adj (Sum.inl a2) (Sum.inr ys) := (Finset.mem_filter.mp ha2.1).2
              set idx1 := (Finset.mem_filter.mp ha1.2).2.choose
              set idx2 := (Finset.mem_filter.mp ha2.2).2.choose
              have h1 := (Finset.mem_filter.mp ha1.2).2.choose_spec
              have h2 := (Finset.mem_filter.mp ha2.2).2.choose_spec
              have hlt1 : idx1.val < k := by
                by_contra hge; have heq' : 2 * idx1.val = L := by have := idx1.isLt; omega
                have : f ⟨L, by omega⟩ = Sum.inl a1 := by
                  have h' : (⟨2 * idx1.val, by have := idx1.isLt; omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext heq'
                  rw [← h']; exact h1
                rw [← this] at ha1N; exact hnoLys ha1N
              have hlt2 : idx2.val < k := by
                by_contra hge; have heq' : 2 * idx2.val = L := by have := idx2.isLt; omega
                have : f ⟨L, by omega⟩ = Sum.inl a2 := by
                  have h' : (⟨2 * idx2.val, by have := idx2.isLt; omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext heq'
                  rw [← h']; exact h2
                rw [← this] at ha2N; exact hnoLys ha2N
              dsimp only at heq; rw [dif_pos ha1.2, dif_pos ha2.2] at heq
              change (if h : idx1.val < k then (⟨idx1.val, h⟩ : Fin k) else ⟨0, by omega⟩) =
                (if h : idx2.val < k then (⟨idx2.val, h⟩ : Fin k) else ⟨0, by omega⟩) at heq
              rw [dif_pos hlt1, dif_pos hlt2] at heq
              have hv : idx1.val = idx2.val := Fin.mk.inj heq
              have hfeq : (⟨2 * idx1.val, by have := idx1.isLt; omega⟩ : Fin (L + 1)) =
                  ⟨2 * idx2.val, by have := idx2.isLt; omega⟩ := Fin.ext (by dsimp; omega)
              have h1' : f ⟨2 * idx1.val, by have := idx1.isLt; omega⟩ = Sum.inl a1 := h1
              have h2' : f ⟨2 * idx2.val, by have := idx2.isLt; omega⟩ = Sum.inl a2 := h2
              rw [hfeq] at h1'; exact Sum.inl.inj (h1'.symm.trans h2')
          have hoff_card : (Finset.univ \ fX).card = r - (k + 1) := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hfX_card]; simp
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_union_le (Nys ∩ fX) (Finset.univ \ fX)
          change Nys.card ≤ _
          omega
        have hAB_le : Aset.card + Bset.card ≤ k := by
          calc Aset.card + Bset.card = (Aset ∪ Bset).card := (Finset.card_union_of_disjoint hdisjAB).symm
            _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
            _ = k := by simp
        have hore0 := hore' x0 ys hno0ys
        omega
      cases h0 : f0 ⟨0, by omega⟩ with
      | inl x0 =>
        exact hkill_even R hbip hore (fun g hgi hga => by have := hLmax (L + 1) ⟨g, hgi, hga⟩; omega) f0 hf0inj hf0adj x0 h0
      | inr y0 =>
        -- Swap `X` and `Y` in `R`!
        let e : Fin r ⊕ Fin r ≃ Fin r ⊕ Fin r := Equiv.sumComm (Fin r) (Fin r)
        let Rs : SimpleGraph (Fin r ⊕ Fin r) := R.comap e
        have hbipS : IsBip Rs := by intro u v h; have := hbip (e u) (e v) h; cases u <;> cases v <;> simp [e] at this ⊢
        have horeS : ∀ x y : Fin r, ¬ Rs.Adj (Sum.inl x) (Sum.inr y) →
            r ≤ (Finset.univ.filter (fun b : Fin r => Rs.Adj (Sum.inl x) (Sum.inr b))).card +
                (Finset.univ.filter (fun a : Fin r => Rs.Adj (Sum.inl a) (Sum.inr y))).card := by
          intro x y hna
          have hna' : ¬ R.Adj (Sum.inl y) (Sum.inr x) := fun h => hna (by simpa [Rs, e, R.adj_comm] using h)
          have h1 := hore y x hna'
          have hc1 : (Finset.univ.filter (fun b : Fin r => Rs.Adj (Sum.inl x) (Sum.inr b))).card =
              (Finset.univ.filter (fun a : Fin r => R.Adj (Sum.inl a) (Sum.inr x))).card := by
            apply Finset.card_bij (fun a _ => a)
            · intro a ha; simp [Rs, e, R.adj_comm] at ha ⊢; exact ha
            · intro a _ b _ h; exact h
            · intro a ha; refine ⟨a, ?_, rfl⟩; simp [Rs, e, R.adj_comm] at ha ⊢; exact ha
          have hc2 : (Finset.univ.filter (fun a : Fin r => Rs.Adj (Sum.inl a) (Sum.inr y))).card =
              (Finset.univ.filter (fun b : Fin r => R.Adj (Sum.inl y) (Sum.inr b))).card := by
            apply Finset.card_bij (fun b _ => b)
            · intro b hb; simp [Rs, e, R.adj_comm] at hb ⊢; exact hb
            · intro a _ b _ h; exact h
            · intro b hb; refine ⟨b, ?_, rfl⟩; simp [Rs, e, R.adj_comm] at hb ⊢; exact hb
          omega
        refine hkill_even Rs hbipS horeS (fun g hgi hga => ?_) (fun t => e.symm (f0 t))
          (e.symm.injective.comp hf0inj) (fun t => by change R.Adj (e (e.symm (f0 t.castSucc))) (e (e.symm (f0 t.succ))); simp [hf0adj t]) y0 (by rw [h0]; rfl)
        have := hLmax (L + 1) ⟨fun t => e (g t), e.injective.comp hgi, fun t => hga t⟩
        omega

/-! ### Section 4: Remainder + Cross-Edge Bound (`bip_rem_ext_bound`) & Main Theorem -/

private noncomputable def remEdges (c r : ℕ) (G : SimpleGraph (Fin (c + r) ⊕ Fin (c + r))) : ℕ :=
  (Finset.univ.filter fun p : Fin (c + r) × Fin (c + r) =>
    G.Adj (Sum.inl p.1) (Sum.inr p.2) ∧ (c ≤ p.1.val ∨ c ≤ p.2.val)).card


private lemma bip_rem_arc_bound {c r : ℕ} (hc : 6 ≤ c)
    (G : SimpleGraph (Fin (c + r) ⊕ Fin (c + r)))
    (hnoLong : ∀ c' : ℕ, c < c' → ¬ (cycleGraph (2 * c') ⊑ G))
    (hC1 : ∀ i : Fin c, G.Adj (Sum.inl ⟨i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨i.val, by have := i.isLt; omega⟩))
    (hC2 : ∀ i : Fin c, G.Adj (Sum.inr ⟨i.val, by have := i.isLt; omega⟩) (Sum.inl ⟨(i.val + 1) % c, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < c); omega⟩))
    (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓc : 2 * ℓ ≤ c)
    (px py : Fin ℓ → Fin r) (hpx : Function.Injective px) (hpy : Function.Injective py)
    (hp1 : ∀ t : Fin ℓ, G.Adj (Sum.inl ⟨c + (px t).val, by have := (px t).isLt; omega⟩)
      (Sum.inr ⟨c + (py t).val, by have := (py t).isLt; omega⟩))
    (hp2 : ∀ t : Fin (ℓ - 1), G.Adj (Sum.inr ⟨c + (py ⟨t.val, by have := t.isLt; omega⟩).val, by have := (py ⟨t.val, by have := t.isLt; omega⟩).isLt; omega⟩)
      (Sum.inl ⟨c + (px ⟨t.val + 1, by have := t.isLt; omega⟩).val, by have := (px ⟨t.val + 1, by have := t.isLt; omega⟩).isLt; omega⟩))
    (hneX : (Finset.univ.filter (fun j : Fin c => G.Adj (Sum.inl ⟨c + (px ⟨0, by omega⟩).val, by have := (px ⟨0, by omega⟩).isLt; omega⟩) (Sum.inr ⟨j.val, by have := j.isLt; omega⟩))).Nonempty)
    (hneY : (Finset.univ.filter (fun i : Fin c => G.Adj (Sum.inl ⟨i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨c + (py ⟨ℓ - 1, by omega⟩).val, by have := (py ⟨ℓ - 1, by omega⟩).isLt; omega⟩))).Nonempty) :
    (Finset.univ.filter (fun j : Fin c => G.Adj (Sum.inl ⟨c + (px ⟨0, by omega⟩).val, by have := (px ⟨0, by omega⟩).isLt; omega⟩) (Sum.inr ⟨j.val, by have := j.isLt; omega⟩))).card +
    (Finset.univ.filter (fun i : Fin c => G.Adj (Sum.inl ⟨i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨c + (py ⟨ℓ - 1, by omega⟩).val, by have := (py ⟨ℓ - 1, by omega⟩).isLt; omega⟩))).card + (2 * ℓ - 1) ≤ c := by
  let degCX : Fin r → Finset (Fin c) := fun i =>
    Finset.univ.filter (fun j : Fin c => G.Adj (Sum.inl ⟨c + i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨j.val, by have := j.isLt; omega⟩))
  let degCY : Fin r → Finset (Fin c) := fun j =>
    Finset.univ.filter (fun i : Fin c => G.Adj (Sum.inl ⟨i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨c + j.val, by have := j.isLt; omega⟩))
  change (degCX (px ⟨0, by omega⟩)).card + (degCY (py ⟨ℓ - 1, by omega⟩)).card + (2 * ℓ - 1) ≤ c
  -- Shift `degCX (px 0)` by `c - (ℓ - 1)` so forbidden interval on `degCY (py (ℓ - 1))` is `0 .. 2*ℓ - 1`!
  let fsh : Fin c → Fin c := fun i => ⟨(i.val + (c - (ℓ - 1))) % c, Nat.mod_lt _ (by omega)⟩
  have hfsh_inj : Function.Injective fsh := fin_shift_inj (by omega)
  let A' : Finset (Fin c) := (degCX (px ⟨0, by omega⟩)).image fsh
  have hA'card : A'.card = (degCX (px ⟨0, by omega⟩)).card := Finset.card_image_of_injective _ hfsh_inj
  have hA'ne : A'.Nonempty := hneX.image fsh
  rw [← hA'card]
  refine fin_interval_sumset_card (by omega) (by omega) hℓc A' (degCY (py ⟨ℓ - 1, by omega⟩)) hA'ne hneY ?_
  intro a ha t ht hb
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  have hxi : G.Adj (Sum.inl ⟨c + (px ⟨0, by omega⟩).val, by have := (px ⟨0, by omega⟩).isLt; omega⟩) (Sum.inr ⟨i.val, by have := i.isLt; omega⟩) :=
    (Finset.mem_filter.mp hi).2
  have hyj : G.Adj (Sum.inl ⟨((i.val + (c - (ℓ - 1))) % c + t) % c, by have := Nat.mod_lt ((i.val + (c - (ℓ - 1))) % c + t) (by omega : 0 < c); omega⟩)
      (Sum.inr ⟨c + (py ⟨ℓ - 1, by omega⟩).val, by have := (py ⟨ℓ - 1, by omega⟩).isLt; omega⟩) :=
    (Finset.mem_filter.mp hb).2
  by_cases hdir : ℓ ≤ t
  · -- Forward skip `s = t - ℓ + 1 ∈ [1, ℓ]`: cycle of length `2 * (c - s + ℓ) >= 2 * c`... wait: `X`-count is `(c - s + 1) + ℓ = c + ℓ + 1 - s >= c + 1`!
    set s := t - ℓ + 1
    set K := c - s + 1 + ℓ
    have hKc : c < K := by omega
    have hj_eq : (⟨((i.val + (c - (ℓ - 1))) % c + t) % c, by have := Nat.mod_lt ((i.val + (c - (ℓ - 1))) % c + t) (by omega : 0 < c); omega⟩ : Fin (c + r)) =
        ⟨(i.val + s) % c, by have := Nat.mod_lt (i.val + s) (by omega : 0 < c); omega⟩ := by
      apply Fin.ext; dsimp
      rw [add_mod_left_eq,
        show i.val + (c - (ℓ - 1)) + t = (i.val + s) + c by omega, Nat.add_mod_right]
    rw [hj_eq] at hyj
    -- `U`: `px 0, ..., px (ℓ-1), C_X (i+s), C_X (i+s+1), ..., C_X i` (count `ℓ + (c - s + 1) = K`)
    -- `V`: `py 0, ..., py (ℓ-1), C_Y (i+s), ..., C_Y (i+c-1), C_Y i`? Check!
    -- Better: `px 0 - py 0 - ... - px (ℓ-1) - py (ℓ-1) - C_X (i+s) - C_Y (i+s) - C_X (i+s+1) - ... - C_X i - C_Y i - px 0`!
    -- Count of `C_X`: `i+s, i+s+1, ..., i+c = i` -> `c - s + 1` vertices!
    -- Count of `C_Y`: `i+s, i+s+1, ..., i+c = i` -> `c - s + 1` vertices!
    -- Plus `ℓ` of `px` and `ℓ` of `py` -> total `K = ℓ + (c - s + 1) >= c + 1`!
    let U : Fin K → Fin (c + r) ⊕ Fin (c + r) := fun q =>
      if hq : q.val < ℓ then Sum.inl ⟨c + (px ⟨q.val, hq⟩).val, by have := (px ⟨q.val, hq⟩).isLt; omega⟩
      else Sum.inl ⟨(i.val + s + (q.val - ℓ)) % c, by have := Nat.mod_lt (i.val + s + (q.val - ℓ)) (by omega : 0 < c); omega⟩
    let V : Fin K → Fin (c + r) ⊕ Fin (c + r) := fun q =>
      if hq : q.val < ℓ then Sum.inr ⟨c + (py ⟨q.val, hq⟩).val, by have := (py ⟨q.val, hq⟩).isLt; omega⟩
      else Sum.inr ⟨(i.val + s + (q.val - ℓ)) % c, by have := Nat.mod_lt (i.val + s + (q.val - ℓ)) (by omega : 0 < c); omega⟩
    apply hnoLong K hKc
    refine cycle_of_alt (by omega) U V ?_ ?_ (fun _ _ h => by dsimp only [U, V] at h; split_ifs at h <;> cases h) ?_ ?_
    · intro u v huv; dsimp only [U] at huv; have hu := u.isLt; have hv := v.isLt
      split_ifs at huv with hu' hv' hv'
      · have h1 := congrArg Fin.val (Sum.inl.inj huv); dsimp at h1
        have hpxe : px ⟨u.val, hu'⟩ = px ⟨v.val, hv'⟩ := Fin.ext (by omega)
        have h2 := congrArg Fin.val (hpx hpxe); exact Fin.ext h2
      · have h1 := congrArg Fin.val (Sum.inl.inj huv); dsimp at h1
        have := Nat.mod_lt (i.val + s + (v.val - ℓ)) (by omega : 0 < c); omega
      · have h1 := congrArg Fin.val (Sum.inl.inj huv); dsimp at h1
        have := Nat.mod_lt (i.val + s + (u.val - ℓ)) (by omega : 0 < c); omega
      · have h1 := congrArg Fin.val (Sum.inl.inj huv); dsimp at h1
        have h2 := @fin_shift_inj c (i.val + s) (by omega)
          ⟨u.val - ℓ, by omega⟩ ⟨v.val - ℓ, by omega⟩
          (Fin.ext (by dsimp; rw [add_comm (u.val - ℓ) (i.val + s), add_comm (v.val - ℓ) (i.val + s)]; exact h1))
        have h3 := congrArg Fin.val h2; dsimp at h3; exact Fin.ext (by omega)
    · intro u v huv; dsimp only [V] at huv; have hu := u.isLt; have hv := v.isLt
      split_ifs at huv with hu' hv' hv'
      · have h1 := congrArg Fin.val (Sum.inr.inj huv); dsimp at h1
        have hpye : py ⟨u.val, hu'⟩ = py ⟨v.val, hv'⟩ := Fin.ext (by omega)
        have h2 := congrArg Fin.val (hpy hpye); exact Fin.ext h2
      · have h1 := congrArg Fin.val (Sum.inr.inj huv); dsimp at h1
        have := Nat.mod_lt (i.val + s + (v.val - ℓ)) (by omega : 0 < c); omega
      · have h1 := congrArg Fin.val (Sum.inr.inj huv); dsimp at h1
        have := Nat.mod_lt (i.val + s + (u.val - ℓ)) (by omega : 0 < c); omega
      · have h1 := congrArg Fin.val (Sum.inr.inj huv); dsimp at h1
        have h2 := @fin_shift_inj c (i.val + s) (by omega)
          ⟨u.val - ℓ, by omega⟩ ⟨v.val - ℓ, by omega⟩
          (Fin.ext (by dsimp; rw [add_comm (u.val - ℓ) (i.val + s), add_comm (v.val - ℓ) (i.val + s)]; exact h1))
        have h3 := congrArg Fin.val h2; dsimp at h3; exact Fin.ext (by omega)
    · intro q; dsimp only [U, V]
      split_ifs with hq
      · exact hp1 ⟨q.val, hq⟩
      · exact hC1 ⟨(i.val + s + (q.val - ℓ)) % c, Nat.mod_lt _ (by omega)⟩
    · intro q; dsimp only [U, V]; have hqlt := q.isLt
      by_cases hq1 : q.val < ℓ - 1
      · rw [dif_pos (by omega)]
        have hmod : (q.val + 1) % K = q.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [dif_pos (by omega)]
        have h := hp2 ⟨q.val, hq1⟩
        have he : (⟨(q.val + 1) % K, by omega⟩ : Fin ℓ) = ⟨(⟨q.val, hq1⟩ : Fin (ℓ - 1)).val + 1, by omega⟩ :=
          Fin.ext (by dsimp; exact hmod)
        convert h using 2; exact Fin.ext (by dsimp; rw [he])
      · by_cases hq2 : q.val = ℓ - 1
        · rw [dif_pos (by omega)]
          have hmod : (q.val + 1) % K = ℓ := by rw [hq2, show ℓ - 1 + 1 = ℓ by omega]; exact Nat.mod_eq_of_lt (by omega)
          rw [dif_neg (by omega)]
          have he1 : (⟨q.val, by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ := Fin.ext hq2
          have he2 : (⟨(i.val + s + ((q.val + 1) % K - ℓ)) % c, by have := Nat.mod_lt (i.val + s + ((q.val + 1) % K - ℓ)) (by omega : 0 < c); omega⟩ : Fin (c + r)) =
              ⟨(i.val + s) % c, by have := Nat.mod_lt (i.val + s) (by omega : 0 < c); omega⟩ :=
            Fin.ext (by dsimp; rw [hmod, Nat.sub_self, add_zero])
          rw [he2]; convert hyj.symm using 2; exact Fin.ext (by dsimp; rw [he1])
        · by_cases hql : q.val = K - 1
          · rw [dif_neg (by omega)]
            have hmod : (q.val + 1) % K = 0 := by rw [hql, show K - 1 + 1 = K by omega, Nat.mod_self]
            rw [dif_pos (by omega)]
            have he1 : (⟨(i.val + s + (q.val - ℓ)) % c, by have := Nat.mod_lt (i.val + s + (q.val - ℓ)) (by omega : 0 < c); omega⟩ : Fin (c + r)) =
                ⟨i.val, by have := i.isLt; omega⟩ := by
              apply Fin.ext; dsimp
              rw [show i.val + s + (q.val - ℓ) = i.val + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            have he2 : (⟨(q.val + 1) % K, by omega⟩ : Fin ℓ) = ⟨0, by omega⟩ := Fin.ext hmod
            rw [he1]; convert hxi.symm using 2; exact Fin.ext (by dsimp; rw [he2])
          · rw [dif_neg (by omega)]
            have hmod : (q.val + 1) % K = q.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [dif_neg (by omega)]
            have he : (⟨(i.val + s + ((q.val + 1) % K - ℓ)) % c, by have := Nat.mod_lt (i.val + s + ((q.val + 1) % K - ℓ)) (by omega : 0 < c); omega⟩ : Fin (c + r)) =
                ⟨((i.val + s + (q.val - ℓ)) % c + 1) % c, by have := Nat.mod_lt ((i.val + s + (q.val - ℓ)) % c + 1) (by omega : 0 < c); omega⟩ := by
              apply Fin.ext; dsimp; rw [hmod, add_mod_left_eq]; exact congrArg (· % c) (by omega)
            rw [he]; exact hC2 ⟨(i.val + s + (q.val - ℓ)) % c, Nat.mod_lt _ (by omega)⟩
  · -- Backward skip `s = ℓ - 1 - t ∈ [0, ℓ - 1]`: cycle `px 0 - py 0 - ... - py (ℓ-1) - C_X (i-s) - C_Y (i-s-1) - ... - C_X (i+1) - C_Y i - px 0`!
    -- Count of `C_X`: `i-s, i-s-1, ..., i+1` (`c - s` vertices!). Plus `ℓ` of `px` -> `K = c - s + ℓ >= c + 1`!
    set s := ℓ - 1 - t
    set K := c - s + ℓ
    have hKc : c < K := by omega
    have hj_eq : (⟨((i.val + (c - (ℓ - 1))) % c + t) % c, by have := Nat.mod_lt ((i.val + (c - (ℓ - 1))) % c + t) (by omega : 0 < c); omega⟩ : Fin (c + r)) =
        ⟨(i.val + (c - s)) % c, by have := Nat.mod_lt (i.val + (c - s)) (by omega : 0 < c); omega⟩ := by
      apply Fin.ext; dsimp
      rw [add_mod_left_eq,
        show i.val + (c - (ℓ - 1)) + t = i.val + (c - s) by omega]
    rw [hj_eq] at hyj
    -- Traverse `C` BACKWARDS from `C_X (i + c - s)` down to `C_Y i`:
    -- For `q = ℓ + d` (`0 <= d < c - s`):
    --   `U (ℓ + d) = C_X ((i + c - s - d) % c)` (starts at `i + c - s`, ends at `i + 1`)
    --   `V (ℓ + d) = C_Y ((i + c - s - 1 - d) % c)` (starts at `i + c - s - 1`, ends at `i`!)
    let U : Fin K → Fin (c + r) ⊕ Fin (c + r) := fun q =>
      if hq : q.val < ℓ then Sum.inl ⟨c + (px ⟨q.val, hq⟩).val, by have := (px ⟨q.val, hq⟩).isLt; omega⟩
      else Sum.inl ⟨(i.val + (c - s - (q.val - ℓ))) % c, by have := Nat.mod_lt (i.val + (c - s - (q.val - ℓ))) (by omega : 0 < c); omega⟩
    let V : Fin K → Fin (c + r) ⊕ Fin (c + r) := fun q =>
      if hq : q.val < ℓ then Sum.inr ⟨c + (py ⟨q.val, hq⟩).val, by have := (py ⟨q.val, hq⟩).isLt; omega⟩
      else Sum.inr ⟨(i.val + (c - s - 1 - (q.val - ℓ))) % c, by have := Nat.mod_lt (i.val + (c - s - 1 - (q.val - ℓ))) (by omega : 0 < c); omega⟩
    apply hnoLong K hKc
    refine cycle_of_alt (by omega) U V ?_ ?_ (fun _ _ h => by dsimp only [U, V] at h; split_ifs at h <;> cases h) ?_ ?_
    · intro u v huv; dsimp only [U] at huv; have hu := u.isLt; have hv := v.isLt
      split_ifs at huv with hu' hv' hv'
      · have h1 := congrArg Fin.val (Sum.inl.inj huv); dsimp at h1
        have hpxe : px ⟨u.val, hu'⟩ = px ⟨v.val, hv'⟩ := Fin.ext (by omega)
        have h2 := congrArg Fin.val (hpx hpxe); exact Fin.ext h2
      · have h1 := congrArg Fin.val (Sum.inl.inj huv); dsimp at h1
        have := Nat.mod_lt (i.val + (c - s - (v.val - ℓ))) (by omega : 0 < c); omega
      · have h1 := congrArg Fin.val (Sum.inl.inj huv); dsimp at h1
        have := Nat.mod_lt (i.val + (c - s - (u.val - ℓ))) (by omega : 0 < c); omega
      · have h1 := congrArg Fin.val (Sum.inl.inj huv); dsimp at h1
        -- Note `c - s - (u - ℓ)` can be `c` only when `s = 0, u = ℓ`, so reduce mod `c` via `1 <= c - s - (u - ℓ) <= c`!
        -- Simpler: shift by `1`: `(c - s - 1 - (u - ℓ)) < c`!
        have h1' : ((i.val + 1) + (c - s - 1 - (u.val - ℓ))) % c = ((i.val + 1) + (c - s - 1 - (v.val - ℓ))) % c := by
          rw [show (i.val + 1) + (c - s - 1 - (u.val - ℓ)) = i.val + (c - s - (u.val - ℓ)) by omega,
              show (i.val + 1) + (c - s - 1 - (v.val - ℓ)) = i.val + (c - s - (v.val - ℓ)) by omega]; exact h1
        have h3 := @fin_shift_inj c (i.val + 1) (by omega)
          ⟨c - s - 1 - (u.val - ℓ), by omega⟩ ⟨c - s - 1 - (v.val - ℓ), by omega⟩
          (Fin.ext (by dsimp; rw [add_comm (c - s - 1 - (u.val - ℓ)) (i.val + 1), add_comm (c - s - 1 - (v.val - ℓ)) (i.val + 1)]; exact h1'))
        have h4 := congrArg Fin.val h3; dsimp at h4; exact Fin.ext (by omega)
    · intro u v huv; dsimp only [V] at huv; have hu := u.isLt; have hv := v.isLt
      split_ifs at huv with hu' hv' hv'
      · have h1 := congrArg Fin.val (Sum.inr.inj huv); dsimp at h1
        have hpye : py ⟨u.val, hu'⟩ = py ⟨v.val, hv'⟩ := Fin.ext (by omega)
        have h2 := congrArg Fin.val (hpy hpye); exact Fin.ext h2
      · have h1 := congrArg Fin.val (Sum.inr.inj huv); dsimp at h1
        have := Nat.mod_lt (i.val + (c - s - 1 - (v.val - ℓ))) (by omega : 0 < c); omega
      · have h1 := congrArg Fin.val (Sum.inr.inj huv); dsimp at h1
        have := Nat.mod_lt (i.val + (c - s - 1 - (u.val - ℓ))) (by omega : 0 < c); omega
      · have h1 := congrArg Fin.val (Sum.inr.inj huv); dsimp at h1
        have h3 := @fin_shift_inj c i.val (by omega)
          ⟨c - s - 1 - (u.val - ℓ), by omega⟩ ⟨c - s - 1 - (v.val - ℓ), by omega⟩
          (Fin.ext (by dsimp; rw [add_comm (c - s - 1 - (u.val - ℓ)) i.val, add_comm (c - s - 1 - (v.val - ℓ)) i.val]; exact h1))
        have h4 := congrArg Fin.val h3; dsimp at h4; exact Fin.ext (by omega)
    · intro q; dsimp only [U, V]; have hqlt := q.isLt
      split_ifs with hq
      · exact hp1 ⟨q.val, hq⟩
      · have hidx : (⟨(i.val + (c - s - (q.val - ℓ))) % c, by have := Nat.mod_lt (i.val + (c - s - (q.val - ℓ))) (by omega : 0 < c); omega⟩ : Fin (c + r)) =
            ⟨((i.val + (c - s - 1 - (q.val - ℓ))) % c + 1) % c, by have := Nat.mod_lt ((i.val + (c - s - 1 - (q.val - ℓ))) % c + 1) (by omega : 0 < c); omega⟩ := by
          apply Fin.ext; dsimp; rw [add_mod_left_eq]; exact congrArg (· % c) (by omega)
        rw [hidx]; exact (hC2 ⟨(i.val + (c - s - 1 - (q.val - ℓ))) % c, Nat.mod_lt _ (by omega)⟩).symm
    · intro q; dsimp only [U, V]; have hqlt := q.isLt
      by_cases hq1 : q.val < ℓ - 1
      · rw [dif_pos (by omega)]
        have hmod : (q.val + 1) % K = q.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [dif_pos (by omega)]
        have h := hp2 ⟨q.val, hq1⟩
        have he : (⟨(q.val + 1) % K, by omega⟩ : Fin ℓ) = ⟨(⟨q.val, hq1⟩ : Fin (ℓ - 1)).val + 1, by omega⟩ :=
          Fin.ext (by dsimp; exact hmod)
        convert h using 2; exact Fin.ext (by dsimp; rw [he])
      · by_cases hq2 : q.val = ℓ - 1
        · rw [dif_pos (by omega)]
          have hmod : (q.val + 1) % K = ℓ := by rw [hq2, show ℓ - 1 + 1 = ℓ by omega]; exact Nat.mod_eq_of_lt (by omega)
          rw [dif_neg (by omega)]
          have he1 : (⟨q.val, by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ := Fin.ext hq2
          have he2 : (⟨(i.val + (c - s - ((q.val + 1) % K - ℓ))) % c, by have := Nat.mod_lt (i.val + (c - s - ((q.val + 1) % K - ℓ))) (by omega : 0 < c); omega⟩ : Fin (c + r)) =
              ⟨(i.val + (c - s)) % c, by have := Nat.mod_lt (i.val + (c - s)) (by omega : 0 < c); omega⟩ :=
            Fin.ext (by dsimp; rw [hmod, Nat.sub_self, Nat.sub_zero])
          rw [he2]; convert hyj.symm using 2; exact Fin.ext (by dsimp; rw [he1])
        · by_cases hql : q.val = K - 1
          · rw [dif_neg (by omega)]
            have hmod : (q.val + 1) % K = 0 := by rw [hql, show K - 1 + 1 = K by omega, Nat.mod_self]
            rw [dif_pos (by omega)]
            have he1 : (⟨(i.val + (c - s - 1 - (q.val - ℓ))) % c, by have := Nat.mod_lt (i.val + (c - s - 1 - (q.val - ℓ))) (by omega : 0 < c); omega⟩ : Fin (c + r)) =
                ⟨i.val, by have := i.isLt; omega⟩ := by
              apply Fin.ext; dsimp
              rw [show c - s - 1 - (q.val - ℓ) = 0 by omega, add_zero, Nat.mod_eq_of_lt i.isLt]
            have he2 : (⟨(q.val + 1) % K, by omega⟩ : Fin ℓ) = ⟨0, by omega⟩ := Fin.ext hmod
            rw [he1]; convert hxi.symm using 2; exact Fin.ext (by dsimp; rw [he2])
          · rw [dif_neg (by omega)]
            have hmod : (q.val + 1) % K = q.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [dif_neg (by omega)]
            have he : (⟨(i.val + (c - s - ((q.val + 1) % K - ℓ))) % c, by have := Nat.mod_lt (i.val + (c - s - ((q.val + 1) % K - ℓ))) (by omega : 0 < c); omega⟩ : Fin (c + r)) =
                ⟨(i.val + (c - s - 1 - (q.val - ℓ))) % c, by have := Nat.mod_lt (i.val + (c - s - 1 - (q.val - ℓ))) (by omega : 0 < c); omega⟩ :=
              Fin.ext (by dsimp; rw [hmod, show c - s - (q.val + 1 - ℓ) = c - s - 1 - (q.val - ℓ) by omega])
            rw [he]; exact (hC1 ⟨(i.val + (c - s - 1 - (q.val - ℓ))) % c, Nat.mod_lt _ (by omega)⟩).symm


private lemma bip_rem_sub_ind {m c r : ℕ} (hm : 5 ≤ m) (hc : m + 1 ≤ c) (hr : r ≤ m - 1)
    (G : SimpleGraph (Fin (c + r) ⊕ Fin (c + r))) (hbip : IsBip G)
    (hnoM : ¬ (cycleGraph (2 * m) ⊑ G))
    (hnoLong : ∀ c' : ℕ, c < c' → ¬ (cycleGraph (2 * c') ⊑ G))
    (hC1 : ∀ i : Fin c, G.Adj (Sum.inl ⟨i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨i.val, by have := i.isLt; omega⟩))
    (hC2 : ∀ i : Fin c, G.Adj (Sum.inr ⟨i.val, by have := i.isLt; omega⟩) (Sum.inl ⟨(i.val + 1) % c, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < c); omega⟩))
    (ih : ∀ a < r, a ≤ m - 1 → ∀ Ga : SimpleGraph (Fin (c + a) ⊕ Fin (c + a)), IsBip Ga →
      ¬ (cycleGraph (2 * m) ⊑ Ga) → (∀ c' : ℕ, c < c' → ¬ (cycleGraph (2 * c') ⊑ Ga)) →
      (∀ i : Fin c, Ga.Adj (Sum.inl ⟨i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨i.val, by have := i.isLt; omega⟩)) →
      (∀ i : Fin c, Ga.Adj (Sum.inr ⟨i.val, by have := i.isLt; omega⟩) (Sum.inl ⟨(i.val + 1) % c, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < c); omega⟩)) →
      remEdges c a Ga ≤ a * c + (a * a + 1) / 2)
    (SX SY : Finset (Fin r)) (a : ℕ) (hSX : SX.card = a) (hSY : SY.card = a) (ha : a < r) :
    ((SX ×ˢ SY).filter (fun p : Fin r × Fin r =>
      G.Adj (Sum.inl ⟨c + p.1.val, by have := p.1.isLt; omega⟩) (Sum.inr ⟨c + p.2.val, by have := p.2.isLt; omega⟩))).card +
    (∑ i ∈ SX, (Finset.univ.filter (fun j : Fin c => G.Adj (Sum.inl ⟨c + i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨j.val, by have := j.isLt; omega⟩))).card) +
    (∑ j ∈ SY, (Finset.univ.filter (fun i : Fin c => G.Adj (Sum.inl ⟨i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨c + j.val, by have := j.isLt; omega⟩))).card) ≤
    a * c + (a * a + 1) / 2 := by
  let R : SimpleGraph (Fin r ⊕ Fin r) :=
    { Adj := fun u v => match u, v with
        | Sum.inl i, Sum.inr j => G.Adj (Sum.inl ⟨c + i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨c + j.val, by have := j.isLt; omega⟩)
        | Sum.inr j, Sum.inl i => G.Adj (Sum.inl ⟨c + i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨c + j.val, by have := j.isLt; omega⟩)
        | _, _ => False
      symm := ⟨fun u v h => by cases u <;> cases v <;> simpa using h⟩
      loopless := ⟨fun u h => by cases u <;> simp at h⟩ }
  let degCX : Fin r → Finset (Fin c) := fun i =>
    Finset.univ.filter (fun j : Fin c => G.Adj (Sum.inl ⟨c + i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨j.val, by have := j.isLt; omega⟩))
  let degCY : Fin r → Finset (Fin c) := fun j =>
    Finset.univ.filter (fun i : Fin c => G.Adj (Sum.inl ⟨i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨c + j.val, by have := j.isLt; omega⟩))
  change ((SX ×ˢ SY).filter (fun p : Fin r × Fin r => R.Adj (Sum.inl p.1) (Sum.inr p.2))).card +
    (∑ i ∈ SX, (degCX i).card) + (∑ j ∈ SY, (degCY j).card) ≤ a * c + (a * a + 1) / 2
  let eX := SX.equivFinOfCardEq hSX
  let eY := SY.equivFinOfCardEq hSY
  let fX : Fin (c + a) → Fin (c + r) := fun t =>
    if ht : t.val < c then ⟨t.val, by omega⟩
    else ⟨c + (eX.symm ⟨t.val - c, by have := t.isLt; omega⟩).val.val, by have := (eX.symm ⟨t.val - c, by have := t.isLt; omega⟩).val.isLt; omega⟩
  let fY : Fin (c + a) → Fin (c + r) := fun t =>
    if ht : t.val < c then ⟨t.val, by omega⟩
    else ⟨c + (eY.symm ⟨t.val - c, by have := t.isLt; omega⟩).val.val, by have := (eY.symm ⟨t.val - c, by have := t.isLt; omega⟩).val.isLt; omega⟩
  have hfXinj : Function.Injective fX := by
    intro u v huv; dsimp only [fX] at huv; have hu := u.isLt; have hv := v.isLt
    split_ifs at huv with hu' hv' hv'
    · exact Fin.ext (by simpa using congrArg Fin.val huv)
    · have := congrArg Fin.val huv; dsimp at this; omega
    · have := congrArg Fin.val huv; dsimp at this; omega
    · have h1 := congrArg Fin.val huv; dsimp at h1
      have h1' : (eX.symm ⟨u.val - c, by omega⟩).val = (eX.symm ⟨v.val - c, by omega⟩).val := Fin.ext (by omega)
      have h2 := congrArg Fin.val (eX.symm.injective (Subtype.ext h1')); dsimp at h2; exact Fin.ext (by omega)
  have hfYinj : Function.Injective fY := by
    intro u v huv; dsimp only [fY] at huv; have hu := u.isLt; have hv := v.isLt
    split_ifs at huv with hu' hv' hv'
    · exact Fin.ext (by simpa using congrArg Fin.val huv)
    · have := congrArg Fin.val huv; dsimp at this; omega
    · have := congrArg Fin.val huv; dsimp at this; omega
    · have h1 := congrArg Fin.val huv; dsimp at h1
      have h1' : (eY.symm ⟨u.val - c, by omega⟩).val = (eY.symm ⟨v.val - c, by omega⟩).val := Fin.ext (by omega)
      have h2 := congrArg Fin.val (eY.symm.injective (Subtype.ext h1')); dsimp at h2; exact Fin.ext (by omega)
  let Ga : SimpleGraph (Fin (c + a) ⊕ Fin (c + a)) := G.comap (Sum.map fX fY)
  have hbipGa : IsBip Ga := by intro u v h; have := hbip _ _ h; cases u <;> cases v <;> simp at this ⊢
  have hembGa : ∀ k, cycleGraph k ⊑ Ga → cycleGraph k ⊑ G := fun k ⟨cy⟩ =>
    ⟨⟨⟨(Sum.map fX fY) ∘ cy.toHom, fun h => cy.toHom.map_rel h⟩,
      (Function.Injective.sumMap hfXinj hfYinj).comp cy.injective⟩⟩
  have hIHa := ih a ha (by omega) Ga hbipGa (fun hc => hnoM (hembGa _ hc))
    (fun c' hc' hcc' => hnoLong c' hc' (hembGa _ hcc'))
    (fun i => by simp only [Ga, SimpleGraph.comap_adj, Sum.map_inl, Sum.map_inr, fX, fY]; rw [dif_pos i.isLt, dif_pos i.isLt]; exact hC1 i)
    (fun i => by simp only [Ga, SimpleGraph.comap_adj, Sum.map_inl, Sum.map_inr, fX, fY]; rw [dif_pos i.isLt, dif_pos (Nat.mod_lt _ (by omega))]; exact hC2 i)
  -- Match `remEdges c a Ga` to the LHS!
  let Ea := Finset.univ.filter (fun p : Fin (c + a) × Fin (c + a) =>
    Ga.Adj (Sum.inl p.1) (Sum.inr p.2) ∧ (c ≤ p.1.val ∨ c ≤ p.2.val))
  let E1 := Ea.filter (fun p => c ≤ p.1.val ∧ c ≤ p.2.val)
  let E2 := Ea.filter (fun p => c ≤ p.1.val ∧ p.2.val < c)
  let E3 := Ea.filter (fun p => p.1.val < c ∧ c ≤ p.2.val)
  have hdisj12 : Disjoint E1 E2 := by rw [Finset.disjoint_left]; intro p h1 h2; have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj123 : Disjoint (E1 ∪ E2) E3 := by
    rw [Finset.disjoint_left]; intro p h1 h2; have hp2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
  have hsubEa : E1 ∪ E2 ∪ E3 ⊆ Ea := by
    intro p hp; rcases Finset.mem_union.mp hp with h | h
    · rcases Finset.mem_union.mp h with h' | h' <;> exact (Finset.mem_filter.mp h').1
    · exact (Finset.mem_filter.mp h).1
  have hE1_ge : ((SX ×ˢ SY).filter (fun p : Fin r × Fin r => R.Adj (Sum.inl p.1) (Sum.inr p.2))).card ≤ E1.card := by
    refine Finset.card_le_card_of_injOn (fun p =>
      if h : p.1 ∈ SX ∧ p.2 ∈ SY then
        (⟨c + (eX ⟨p.1, h.1⟩).val, by have := (eX ⟨p.1, h.1⟩).isLt; omega⟩,
         ⟨c + (eY ⟨p.2, h.2⟩).val, by have := (eY ⟨p.2, h.2⟩).isLt; omega⟩)
      else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
    · intro ⟨x, y⟩ hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
      have hmem := Finset.mem_product.mp hp.1
      simp only [dif_pos hmem, Finset.mem_coe, E1, Ea, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, Or.inl (by omega)⟩, by omega, by omega⟩
      simp only [Ga, SimpleGraph.comap_adj, Sum.map_inl, Sum.map_inr, fX, fY]; rw [dif_neg (by omega), dif_neg (by omega)]
      have hx : (⟨c + (eX ⟨x, hmem.1⟩).val - c, by have := (eX ⟨x, hmem.1⟩).isLt; omega⟩ : Fin a) = eX ⟨x, hmem.1⟩ := Fin.ext (by dsimp; omega)
      have hy : (⟨c + (eY ⟨y, hmem.2⟩).val - c, by have := (eY ⟨y, hmem.2⟩).isLt; omega⟩ : Fin a) = eY ⟨y, hmem.2⟩ := Fin.ext (by dsimp; omega)
      have hfx : (⟨c + (eX.symm ⟨c + (eX ⟨x, hmem.1⟩).val - c, by have := (eX ⟨x, hmem.1⟩).isLt; omega⟩).val.val, by have := (eX.symm ⟨c + (eX ⟨x, hmem.1⟩).val - c, by have := (eX ⟨x, hmem.1⟩).isLt; omega⟩).val.isLt; omega⟩ : Fin (c + r)) = ⟨c + x.val, by have := x.isLt; omega⟩ := by
        apply Fin.ext; dsimp; rw [hx, Equiv.symm_apply_apply]
      have hfy : (⟨c + (eY.symm ⟨c + (eY ⟨y, hmem.2⟩).val - c, by have := (eY ⟨y, hmem.2⟩).isLt; omega⟩).val.val, by have := (eY.symm ⟨c + (eY ⟨y, hmem.2⟩).val - c, by have := (eY ⟨y, hmem.2⟩).isLt; omega⟩).val.isLt; omega⟩ : Fin (c + r)) = ⟨c + y.val, by have := y.isLt; omega⟩ := by
        apply Fin.ext; dsimp; rw [hy, Equiv.symm_apply_apply]
      rw [hfx, hfy]; exact hp.2
    · intro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      have hm1 := Finset.mem_product.mp hp1.1; have hm2 := Finset.mem_product.mp hp2.1
      simp only [dif_pos hm1, dif_pos hm2, Prod.mk.injEq] at heq
      have hx : eX ⟨x1, hm1.1⟩ = eX ⟨x2, hm2.1⟩ := Fin.ext (by have := congrArg Fin.val heq.1; dsimp at this; omega)
      have hy : eY ⟨y1, hm1.2⟩ = eY ⟨y2, hm2.2⟩ := Fin.ext (by have := congrArg Fin.val heq.2; dsimp at this; omega)
      exact Prod.ext (congrArg Subtype.val (eX.injective hx)) (congrArg Subtype.val (eY.injective hy))
  have hE2_ge : ∑ i ∈ SX, (degCX i).card ≤ E2.card := by
    have hsum_eq : ∑ i ∈ SX, (degCX i).card =
        ((SX ×ˢ (Finset.univ : Finset (Fin c))).filter (fun p : Fin r × Fin c =>
          G.Adj (Sum.inl ⟨c + p.1.val, by have := p.1.isLt; omega⟩) (Sum.inr ⟨p.2.val, by have := p.2.isLt; omega⟩))).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_; simp only [degCX, Finset.card_filter]
    rw [hsum_eq]
    refine Finset.card_le_card_of_injOn (fun p =>
      if h : p.1 ∈ SX then
        (⟨c + (eX ⟨p.1, h⟩).val, by have := (eX ⟨p.1, h⟩).isLt; omega⟩, ⟨p.2.val, by have := p.2.isLt; omega⟩)
      else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
    · intro ⟨x, j⟩ hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
      have hx := (Finset.mem_product.mp hp.1).1
      simp only [dif_pos hx, Finset.mem_coe, E2, Ea, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, Or.inl (by omega)⟩, by omega, by exact j.isLt⟩
      simp only [Ga, SimpleGraph.comap_adj, Sum.map_inl, Sum.map_inr, fX, fY]; rw [dif_neg (by omega), dif_pos j.isLt]
      have hsub : (⟨c + (eX ⟨x, hx⟩).val - c, by have := (eX ⟨x, hx⟩).isLt; omega⟩ : Fin a) = eX ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
      have hfx : (⟨c + (eX.symm ⟨c + (eX ⟨x, hx⟩).val - c, by have := (eX ⟨x, hx⟩).isLt; omega⟩).val.val, by have := (eX.symm ⟨c + (eX ⟨x, hx⟩).val - c, by have := (eX ⟨x, hx⟩).isLt; omega⟩).val.isLt; omega⟩ : Fin (c + r)) = ⟨c + x.val, by have := x.isLt; omega⟩ := by
        apply Fin.ext; dsimp; rw [hsub, Equiv.symm_apply_apply]
      rw [hfx]; exact hp.2
    · intro ⟨x1, j1⟩ hp1 ⟨x2, j2⟩ hp2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      have hx1 := (Finset.mem_product.mp hp1.1).1; have hx2 := (Finset.mem_product.mp hp2.1).1
      simp only [dif_pos hx1, dif_pos hx2, Prod.mk.injEq] at heq
      have hx : eX ⟨x1, hx1⟩ = eX ⟨x2, hx2⟩ := Fin.ext (by have := congrArg Fin.val heq.1; dsimp at this; omega)
      exact Prod.ext (congrArg Subtype.val (eX.injective hx)) (Fin.ext (by simpa using congrArg Fin.val heq.2))
  have hE3_ge : ∑ j ∈ SY, (degCY j).card ≤ E3.card := by
    have hsum_eq : ∑ j ∈ SY, (degCY j).card =
        (((Finset.univ : Finset (Fin c)) ×ˢ SY).filter (fun p : Fin c × Fin r =>
          G.Adj (Sum.inl ⟨p.1.val, by have := p.1.isLt; omega⟩) (Sum.inr ⟨c + p.2.val, by have := p.2.isLt; omega⟩))).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun j _ => ?_; simp only [degCY, Finset.card_filter]
    rw [hsum_eq]
    refine Finset.card_le_card_of_injOn (fun p =>
      if h : p.2 ∈ SY then
        (⟨p.1.val, by have := p.1.isLt; omega⟩, ⟨c + (eY ⟨p.2, h⟩).val, by have := (eY ⟨p.2, h⟩).isLt; omega⟩)
      else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
    · intro ⟨i, y⟩ hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
      have hy := (Finset.mem_product.mp hp.1).2
      simp only [dif_pos hy, Finset.mem_coe, E3, Ea, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, Or.inr (by omega)⟩, by exact i.isLt, by omega⟩
      simp only [Ga, SimpleGraph.comap_adj, Sum.map_inl, Sum.map_inr, fX, fY]; rw [dif_pos i.isLt, dif_neg (by omega)]
      have hsub : (⟨c + (eY ⟨y, hy⟩).val - c, by have := (eY ⟨y, hy⟩).isLt; omega⟩ : Fin a) = eY ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
      have hfy : (⟨c + (eY.symm ⟨c + (eY ⟨y, hy⟩).val - c, by have := (eY ⟨y, hy⟩).isLt; omega⟩).val.val, by have := (eY.symm ⟨c + (eY ⟨y, hy⟩).val - c, by have := (eY ⟨y, hy⟩).isLt; omega⟩).val.isLt; omega⟩ : Fin (c + r)) = ⟨c + y.val, by have := y.isLt; omega⟩ := by
        apply Fin.ext; dsimp; rw [hsub, Equiv.symm_apply_apply]
      rw [hfy]; exact hp.2
    · intro ⟨i1, y1⟩ hp1 ⟨i2, y2⟩ hp2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      have hy1 := (Finset.mem_product.mp hp1.1).2; have hy2 := (Finset.mem_product.mp hp2.1).2
      simp only [dif_pos hy1, dif_pos hy2, Prod.mk.injEq] at heq
      have hy : eY ⟨y1, hy1⟩ = eY ⟨y2, hy2⟩ := Fin.ext (by have := congrArg Fin.val heq.2; dsimp at this; omega)
      exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val heq.1)) (congrArg Subtype.val (eY.injective hy))
  have hEa_ge : E1.card + E2.card + E3.card ≤ remEdges c a Ga := by
    unfold remEdges
    calc E1.card + E2.card + E3.card = (E1 ∪ E2 ∪ E3).card := by
          rw [Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12]
      _ ≤ Ea.card := Finset.card_le_card hsubEa
  omega

private lemma bip_rem_ext_bound {m c : ℕ} (hm : 5 ≤ m) (hc : m + 1 ≤ c) :
    ∀ r : ℕ, r ≤ m - 1 →
    ∀ G : SimpleGraph (Fin (c + r) ⊕ Fin (c + r)), IsBip G →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      (∀ c' : ℕ, c < c' → ¬ (cycleGraph (2 * c') ⊑ G)) →
      (∀ i : Fin c, G.Adj (Sum.inl ⟨i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨i.val, by have := i.isLt; omega⟩)) →
      (∀ i : Fin c, G.Adj (Sum.inr ⟨i.val, by have := i.isLt; omega⟩) (Sum.inl ⟨(i.val + 1) % c, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < c); omega⟩)) →
      remEdges c r G ≤ r * c + (r * r + 1) / 2 := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr G hbip hnoM hnoLong hC1 hC2
    -- Helper: `C`-degree of any outside vertex `x` (`c <= x.val`) or `y` (`c <= y.val`) is `<= c / 2`!
    let degCX : Fin r → Finset (Fin c) := fun i =>
      Finset.univ.filter (fun j : Fin c => G.Adj (Sum.inl ⟨c + i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨j.val, by have := j.isLt; omega⟩))
    let degCY : Fin r → Finset (Fin c) := fun j =>
      Finset.univ.filter (fun i : Fin c => G.Adj (Sum.inl ⟨i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨c + j.val, by have := j.isLt; omega⟩))
    have hdegCX_le : ∀ i : Fin r, 2 * (degCX i).card ≤ c := by
      intro x
      refine fin_shift_disj_card_le (s := m - 1) (by omega) (degCX x) fun j hj hj' => ?_
      have ha1 := (Finset.mem_filter.mp hj).2
      have ha2 := (Finset.mem_filter.mp hj').2
      let U : Fin m → Fin (c + r) ⊕ Fin (c + r) := fun t =>
        if ht0 : t.val = 0 then Sum.inl ⟨c + x.val, by have := x.isLt; omega⟩
        else Sum.inl ⟨(j.val + t.val) % c, by have := Nat.mod_lt (j.val + t.val) (by omega : 0 < c); omega⟩
      let V : Fin m → Fin (c + r) ⊕ Fin (c + r) := fun t =>
        Sum.inr ⟨(j.val + t.val) % c, by have := Nat.mod_lt (j.val + t.val) (by omega : 0 < c); omega⟩
      apply hnoM
      refine cycle_of_alt (by omega) U V ?_ ?_ (fun _ _ h => by dsimp only [U, V] at h; split_ifs at h <;> cases h) ?_ ?_
      · intro a b hab; dsimp only [U] at hab; have ha := a.isLt; have hb := b.isLt
        split_ifs at hab with ha0 hb0 hb0
        · exact Fin.ext (by omega)
        · have hv := congrArg Fin.val (Sum.inl.inj hab); dsimp at hv
          have := Nat.mod_lt (j.val + b.val) (by omega : 0 < c); omega
        · have hv := congrArg Fin.val (Sum.inl.inj hab); dsimp at hv
          have := Nat.mod_lt (j.val + a.val) (by omega : 0 < c); omega
        · have hv := congrArg Fin.val (Sum.inl.inj hab); dsimp at hv
          have h1 := @fin_shift_inj c j.val (by omega) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
            (Fin.ext (by dsimp; rw [add_comm a.val j.val, add_comm b.val j.val]; exact hv))
          exact Fin.ext (by simpa using congrArg Fin.val h1)
      · intro a b hab; dsimp only [V] at hab; have ha := a.isLt; have hb := b.isLt
        have hv := congrArg Fin.val (Sum.inr.inj hab); dsimp at hv
        have h1 := @fin_shift_inj c j.val (by omega) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
          (Fin.ext (by dsimp; rw [add_comm a.val j.val, add_comm b.val j.val]; exact hv))
        exact Fin.ext (by simpa using congrArg Fin.val h1)
      · intro t; dsimp only [U, V]
        split_ifs with ht0
        · have hidx : (⟨(j.val + t.val) % c, by have := Nat.mod_lt (j.val + t.val) (by omega : 0 < c); omega⟩ : Fin (c + r)) =
              ⟨j.val, by have := j.isLt; omega⟩ := Fin.ext (by dsimp; rw [ht0, add_zero, Nat.mod_eq_of_lt j.isLt])
          rw [hidx]; exact ha1
        · exact hC1 ⟨(j.val + t.val) % c, Nat.mod_lt _ (by omega)⟩
      · intro t; dsimp only [U, V]; have htlt := t.isLt
        by_cases htl : t.val = m - 1
        · have hmod : (t.val + 1) % m = 0 := by rw [htl, show m - 1 + 1 = m by omega, Nat.mod_self]
          rw [dif_pos hmod]
          have hidx : (⟨(j.val + t.val) % c, by have := Nat.mod_lt (j.val + t.val) (by omega : 0 < c); omega⟩ : Fin (c + r)) =
              ⟨(j.val + (m - 1)) % c, by have := Nat.mod_lt (j.val + (m - 1)) (by omega : 0 < c); omega⟩ :=
            Fin.ext (by dsimp; rw [htl])
          rw [hidx]; exact ha2.symm
        · have hmod : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [dif_neg (by omega)]
          have hidx : (⟨(j.val + (t.val + 1) % m) % c, by have := Nat.mod_lt (j.val + (t.val + 1) % m) (by omega : 0 < c); omega⟩ : Fin (c + r)) =
              ⟨((j.val + t.val) % c + 1) % c, by have := Nat.mod_lt ((j.val + t.val) % c + 1) (by omega : 0 < c); omega⟩ := by
            apply Fin.ext; dsimp; rw [hmod, add_mod_left_eq]; exact congrArg (· % _) (by omega)
          rw [hidx]; exact hC2 ⟨(j.val + t.val) % c, Nat.mod_lt _ (by omega)⟩
    have hdegCY_le : ∀ j : Fin r, 2 * (degCY j).card ≤ c := by
      intro y
      refine fin_shift_disj_card_le (s := m - 1) (by omega) (degCY y) fun i hi hi' => ?_
      have hb1 := (Finset.mem_filter.mp hi).2
      have hb2 := (Finset.mem_filter.mp hi').2
      let U : Fin m → Fin (c + r) ⊕ Fin (c + r) := fun t =>
        Sum.inl ⟨(i.val + t.val) % c, by have := Nat.mod_lt (i.val + t.val) (by omega : 0 < c); omega⟩
      let V : Fin m → Fin (c + r) ⊕ Fin (c + r) := fun t =>
        if htl : t.val = m - 1 then Sum.inr ⟨c + y.val, by have := y.isLt; omega⟩
        else Sum.inr ⟨(i.val + t.val) % c, by have := Nat.mod_lt (i.val + t.val) (by omega : 0 < c); omega⟩
      apply hnoM
      refine cycle_of_alt (by omega) U V ?_ ?_ (fun _ _ h => by dsimp only [U, V] at h; split_ifs at h <;> cases h) ?_ ?_
      · intro a b hab; dsimp only [U] at hab; have ha := a.isLt; have hb := b.isLt
        have hv := congrArg Fin.val (Sum.inl.inj hab); dsimp at hv
        have h1 := @fin_shift_inj c i.val (by omega) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
          (Fin.ext (by dsimp; rw [add_comm a.val i.val, add_comm b.val i.val]; exact hv))
        exact Fin.ext (by simpa using congrArg Fin.val h1)
      · intro a b hab; dsimp only [V] at hab; have ha := a.isLt; have hb := b.isLt
        split_ifs at hab with hal hbl hbl
        · exact Fin.ext (by omega)
        · have hv := congrArg Fin.val (Sum.inr.inj hab); dsimp at hv
          have := Nat.mod_lt (i.val + b.val) (by omega : 0 < c); omega
        · have hv := congrArg Fin.val (Sum.inr.inj hab); dsimp at hv
          have := Nat.mod_lt (i.val + a.val) (by omega : 0 < c); omega
        · have hv := congrArg Fin.val (Sum.inr.inj hab); dsimp at hv
          have h1 := @fin_shift_inj c i.val (by omega) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
            (Fin.ext (by dsimp; rw [add_comm a.val i.val, add_comm b.val i.val]; exact hv))
          exact Fin.ext (by simpa using congrArg Fin.val h1)
      · intro t; dsimp only [U, V]
        split_ifs with htl
        · have hidx : (⟨(i.val + t.val) % c, by have := Nat.mod_lt (i.val + t.val) (by omega : 0 < c); omega⟩ : Fin (c + r)) =
              ⟨(i.val + (m - 1)) % c, by have := Nat.mod_lt (i.val + (m - 1)) (by omega : 0 < c); omega⟩ :=
            Fin.ext (by dsimp; rw [htl])
          rw [hidx]; exact hb2
        · exact hC1 ⟨(i.val + t.val) % c, Nat.mod_lt _ (by omega)⟩
      · intro t; dsimp only [U, V]; have htlt := t.isLt
        split_ifs with htl
        · have hmod : (t.val + 1) % m = 0 := by rw [htl, show m - 1 + 1 = m by omega, Nat.mod_self]
          have hidx : (⟨(i.val + (t.val + 1) % m) % c, by have := Nat.mod_lt (i.val + (t.val + 1) % m) (by omega : 0 < c); omega⟩ : Fin (c + r)) =
              ⟨i.val, by have := i.isLt; omega⟩ := Fin.ext (by dsimp; rw [hmod, add_zero, Nat.mod_eq_of_lt i.isLt])
          rw [hidx]; exact hb1.symm
        · have hmod : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hidx : (⟨(i.val + (t.val + 1) % m) % c, by have := Nat.mod_lt (i.val + (t.val + 1) % m) (by omega : 0 < c); omega⟩ : Fin (c + r)) =
              ⟨((i.val + t.val) % c + 1) % c, by have := Nat.mod_lt ((i.val + t.val) % c + 1) (by omega : 0 < c); omega⟩ := by
            apply Fin.ext; dsimp; rw [hmod, add_mod_left_eq]; exact congrArg (· % _) (by omega)
          rw [hidx]; exact hC2 ⟨(i.val + t.val) % c, Nat.mod_lt _ (by omega)⟩
    -- Induced remainder graph `R` on `Fin r ⊕ Fin r`
    let R : SimpleGraph (Fin r ⊕ Fin r) :=
      { Adj := fun u v => match u, v with
          | Sum.inl i, Sum.inr j => G.Adj (Sum.inl ⟨c + i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨c + j.val, by have := j.isLt; omega⟩)
          | Sum.inr j, Sum.inl i => G.Adj (Sum.inl ⟨c + i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨c + j.val, by have := j.isLt; omega⟩)
          | _, _ => False
        symm := ⟨fun u v h => by cases u <;> cases v <;> simpa using h⟩
        loopless := ⟨fun u h => by cases u <;> simp at h⟩ }
    have hbipR : IsBip R := by intro u v h; cases u <;> cases v <;> simp [R] at h ⊢
    -- Decompose `remEdges c r G = bipEdges R + ∑ i : Fin r, (degCX i).card + ∑ j : Fin r, (degCY j).card`!
    have hrem_decomp : remEdges c r G = bipEdges R + (∑ i : Fin r, (degCX i).card) + (∑ j : Fin r, (degCY j).card) := by
      unfold remEdges bipEdges
      let E := Finset.univ.filter (fun p : Fin (c + r) × Fin (c + r) =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2) ∧ (c ≤ p.1.val ∨ c ≤ p.2.val))
      let ER := E.filter (fun p => c ≤ p.1.val ∧ c ≤ p.2.val)
      let EX := E.filter (fun p => c ≤ p.1.val ∧ p.2.val < c)
      let EY := E.filter (fun p => p.1.val < c ∧ c ≤ p.2.val)
      have hpart : E = ER ∪ EX ∪ EY := by
        ext ⟨x, y⟩; simp only [E, ER, EX, EY, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have := x.isLt; have := y.isLt; constructor
        · rintro ⟨hadj, h⟩; by_cases hx : c ≤ x.val <;> by_cases hy : c ≤ y.val
          · exact Or.inl (Or.inl ⟨⟨hadj, h⟩, hx, hy⟩)
          · exact Or.inl (Or.inr ⟨⟨hadj, h⟩, hx, by omega⟩)
          · exact Or.inr ⟨⟨hadj, h⟩, by omega, hy⟩
          · omega
        · rintro ((⟨⟨hadj, _⟩, _⟩ | ⟨⟨hadj, _⟩, _⟩) | ⟨⟨hadj, _⟩, _⟩) <;> exact ⟨hadj, by omega⟩
      have hd1 : Disjoint ER EX := by rw [Finset.disjoint_left]; intro p h1 h2; have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hd2 : Disjoint (ER ∪ EX) EY := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have hp2 := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
      have hER : ER.card = (Finset.univ.filter fun p : Fin r × Fin r => R.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
        apply Finset.card_bij (fun p hp =>
          (⟨p.1.val - c, by have := p.1.isLt; have := (Finset.mem_filter.mp hp).2.1; omega⟩,
           ⟨p.2.val - c, by have := p.2.isLt; have := (Finset.mem_filter.mp hp).2.2; omega⟩))
        · intro ⟨x, y⟩ hp
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
          have h2 : c ≤ x.val ∧ c ≤ y.val := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp [R]
          have hx : (⟨c + (x.val - c), by have := x.isLt; omega⟩ : Fin (c + r)) = x := Fin.ext (by dsimp; omega)
          have hy : (⟨c + (y.val - c), by have := y.isLt; omega⟩ : Fin (c + r)) = y := Fin.ext (by dsimp; omega)
          rw [hx, hy]; exact h1
        · intro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2 heq
          obtain ⟨hx1, hy1⟩ : c ≤ x1.val ∧ c ≤ y1.val := (Finset.mem_filter.mp hp1).2
          obtain ⟨hx2, hy2⟩ : c ≤ x2.val ∧ c ≤ y2.val := (Finset.mem_filter.mp hp2).2
          have hx : x1.val - c = x2.val - c := by simpa using congrArg (fun q => q.1.val) heq
          have hy : y1.val - c = y2.val - c := by simpa using congrArg (fun q => q.2.val) heq
          exact Prod.ext (show x1 = x2 from Fin.ext (by omega)) (show y1 = y2 from Fin.ext (by omega))
        · intro ⟨i, j⟩ hq
          refine ⟨(⟨c + i.val, by have := i.isLt; omega⟩, ⟨c + j.val, by have := j.isLt; omega⟩), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2, Or.inl (by dsimp; omega)⟩, by dsimp; omega, by dsimp; omega⟩
          · apply Prod.ext <;> (apply Fin.ext; dsimp; omega)
      have hEX : EX.card = ∑ i : Fin r, (degCX i).card := by
        have hbij : EX.card = (Finset.univ.filter fun p : Fin r × Fin c =>
            G.Adj (Sum.inl ⟨c + p.1.val, by have := p.1.isLt; omega⟩) (Sum.inr ⟨p.2.val, by have := p.2.isLt; omega⟩)).card := by
          apply Finset.card_bij (fun p hp =>
            (⟨p.1.val - c, by have := p.1.isLt; have := (Finset.mem_filter.mp hp).2.1; omega⟩,
             ⟨p.2.val, (Finset.mem_filter.mp hp).2.2⟩))
          · intro ⟨x, y⟩ hp
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
            have h2 : c ≤ x.val ∧ y.val < c := (Finset.mem_filter.mp hp).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hx : (⟨c + (x.val - c), by have := x.isLt; omega⟩ : Fin (c + r)) = x := Fin.ext (by dsimp; omega)
            have hy : (⟨y.val, by have := y.isLt; omega⟩ : Fin (c + r)) = y := Fin.ext rfl
            rw [hx, hy]; exact h1
          · intro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2 heq
            obtain ⟨hx1, _⟩ : c ≤ x1.val ∧ y1.val < c := (Finset.mem_filter.mp hp1).2
            obtain ⟨hx2, _⟩ : c ≤ x2.val ∧ y2.val < c := (Finset.mem_filter.mp hp2).2
            have hx : x1.val - c = x2.val - c := by simpa using congrArg (fun q => q.1.val) heq
            have hy : y1.val = y2.val := by simpa using congrArg (fun q => q.2.val) heq
            exact Prod.ext (show x1 = x2 from Fin.ext (by omega)) (Fin.ext hy)
          · intro ⟨i, j⟩ hq
            refine ⟨(⟨c + i.val, by have := i.isLt; omega⟩, ⟨j.val, by have := j.isLt; omega⟩), ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2, Or.inl (by dsimp; omega)⟩, by dsimp; omega, by dsimp; exact j.isLt⟩
            · apply Prod.ext
              · apply Fin.ext; dsimp; omega
              · apply Fin.ext; rfl
        rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [degCX, Finset.card_filter]
      have hEY : EY.card = ∑ j : Fin r, (degCY j).card := by
        have hbij : EY.card = (Finset.univ.filter fun p : Fin c × Fin r =>
            G.Adj (Sum.inl ⟨p.1.val, by have := p.1.isLt; omega⟩) (Sum.inr ⟨c + p.2.val, by have := p.2.isLt; omega⟩)).card := by
          apply Finset.card_bij (fun p hp =>
            (⟨p.1.val, (Finset.mem_filter.mp hp).2.1⟩,
             ⟨p.2.val - c, by have := p.2.isLt; have := (Finset.mem_filter.mp hp).2.2; omega⟩))
          · intro ⟨x, y⟩ hp
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
            have h2 : x.val < c ∧ c ≤ y.val := (Finset.mem_filter.mp hp).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hx : (⟨x.val, by have := x.isLt; omega⟩ : Fin (c + r)) = x := Fin.ext rfl
            have hy : (⟨c + (y.val - c), by have := y.isLt; omega⟩ : Fin (c + r)) = y := Fin.ext (by dsimp; omega)
            rw [hx, hy]; exact h1
          · intro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2 heq
            obtain ⟨_, hy1⟩ : x1.val < c ∧ c ≤ y1.val := (Finset.mem_filter.mp hp1).2
            obtain ⟨_, hy2⟩ : x2.val < c ∧ c ≤ y2.val := (Finset.mem_filter.mp hp2).2
            have hx : x1.val = x2.val := by simpa using congrArg (fun q => q.1.val) heq
            have hy : y1.val - c = y2.val - c := by simpa using congrArg (fun q => q.2.val) heq
            exact Prod.ext (Fin.ext hx) (show y1 = y2 from Fin.ext (by omega))
          · intro ⟨i, j⟩ hq
            refine ⟨(⟨i.val, by have := i.isLt; omega⟩, ⟨c + j.val, by have := j.isLt; omega⟩), ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2, Or.inr (by dsimp; omega)⟩, by dsimp; exact i.isLt, by dsimp; omega⟩
            · apply Prod.ext
              · apply Fin.ext; rfl
              · apply Fin.ext; dsimp; omega
        rw [hbij, Finset.card_filter, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [degCY, Finset.card_filter]
      change E.card = _
      rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hER, hEX, hEY]
    -- Base case `r = 0`!
    by_cases hr0 : r = 0
    · subst hr0; simp [hrem_decomp, bipEdges]
    -- Base case `r = 1`!
    by_cases hr1 : r = 1
    · subst hr1
      have hx0 := hdegCX_le ⟨0, by omega⟩
      have hy0 := hdegCY_le ⟨0, by omega⟩
      have hsumX : ∑ i : Fin 1, (degCX i).card = (degCX ⟨0, by omega⟩).card := by simp
      have hsumY : ∑ j : Fin 1, (degCY j).card = (degCY ⟨0, by omega⟩).card := by simp
      rw [hrem_decomp, hsumX, hsumY]
      by_cases hxy : R.Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩)
      · have heR : bipEdges R ≤ 1 := by
          unfold bipEdges
          calc (Finset.univ.filter fun p : Fin 1 × Fin 1 => R.Adj (Sum.inl p.1) (Sum.inr p.2)).card
              ≤ (Finset.univ : Finset (Fin 1 × Fin 1)).card := Finset.card_filter_le _ _
            _ = 1 := by simp
        omega
      · have heR : bipEdges R = 0 := by
          unfold bipEdges; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro ⟨a, b⟩ hp
          have ha : a = ⟨0, by omega⟩ := Fin.ext (by omega)
          have hb : b = ⟨0, by omega⟩ := Fin.ext (by omega)
          rw [ha, hb] at hp; exact hxy (Finset.mem_filter.mp hp).2
        omega
    -- Inductive step `r >= 2`!
    have hr2 : 2 ≤ r := by omega
    let degRX : Fin r → ℕ := fun x => (Finset.univ.filter (fun y : Fin r => R.Adj (Sum.inl x) (Sum.inr y))).card
    let degRY : Fin r → ℕ := fun y => (Finset.univ.filter (fun x : Fin r => R.Adj (Sum.inl x) (Sum.inr y))).card
    -- Case 1: There exists a low-degree pair `(x0, y0)` with `degRX x0 + degRY y0 - 1_{x0~y0} <= r - 1`!
    by_cases hlow : ∃ x0 y0 : Fin r, degRX x0 + degRY y0 - (if R.Adj (Sum.inl x0) (Sum.inr y0) then 1 else 0) ≤ r - 1
    · obtain ⟨x0, y0, hlowxy⟩ := hlow
      -- Delete `(x0, y0)` from `R` and apply IH at `r - 1`!
      let eX := (Finset.univ.erase x0).equivFinOfCardEq (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
      let eY := (Finset.univ.erase y0).equivFinOfCardEq (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
      let fX : Fin (c + (r - 1)) → Fin (c + r) := fun t =>
        if ht : t.val < c then ⟨t.val, by omega⟩
        else ⟨c + (eX.symm ⟨t.val - c, by have := t.isLt; omega⟩).val.val,
          by have := (eX.symm ⟨t.val - c, by have := t.isLt; omega⟩).val.isLt; omega⟩
      let fY : Fin (c + (r - 1)) → Fin (c + r) := fun t =>
        if ht : t.val < c then ⟨t.val, by omega⟩
        else ⟨c + (eY.symm ⟨t.val - c, by have := t.isLt; omega⟩).val.val,
          by have := (eY.symm ⟨t.val - c, by have := t.isLt; omega⟩).val.isLt; omega⟩
      have hfXinj : Function.Injective fX := by
        intro a b hab; dsimp only [fX] at hab; have ha := a.isLt; have hb := b.isLt
        split_ifs at hab with ha' hb' hb'
        · exact Fin.ext (by simpa using congrArg Fin.val hab)
        · have := congrArg Fin.val hab; dsimp at this; omega
        · have := congrArg Fin.val hab; dsimp at this; omega
        · have hv := congrArg Fin.val hab; dsimp at hv
          have h1 : (eX.symm ⟨a.val - c, by omega⟩).val = (eX.symm ⟨b.val - c, by omega⟩).val := Fin.ext (by omega)
          have h2 := congrArg Fin.val (eX.symm.injective (Subtype.ext h1)); dsimp at h2; exact Fin.ext (by omega)
      have hfYinj : Function.Injective fY := by
        intro a b hab; dsimp only [fY] at hab; have ha := a.isLt; have hb := b.isLt
        split_ifs at hab with ha' hb' hb'
        · exact Fin.ext (by simpa using congrArg Fin.val hab)
        · have := congrArg Fin.val hab; dsimp at this; omega
        · have := congrArg Fin.val hab; dsimp at this; omega
        · have hv := congrArg Fin.val hab; dsimp at hv
          have h1 : (eY.symm ⟨a.val - c, by omega⟩).val = (eY.symm ⟨b.val - c, by omega⟩).val := Fin.ext (by omega)
          have h2 := congrArg Fin.val (eY.symm.injective (Subtype.ext h1)); dsimp at h2; exact Fin.ext (by omega)
      let G' : SimpleGraph (Fin (c + (r - 1)) ⊕ Fin (c + (r - 1))) :=
        G.comap (Sum.map fX fY)
      have hbipG' : IsBip G' := by
        intro u v h; have := hbip _ _ h; cases u <;> cases v <;> simp at this ⊢
      have hembG' : ∀ k, cycleGraph k ⊑ G' → cycleGraph k ⊑ G := fun k ⟨cy⟩ =>
        ⟨⟨⟨(Sum.map fX fY) ∘ cy.toHom, fun h => cy.toHom.map_rel h⟩,
          (Function.Injective.sumMap hfXinj hfYinj).comp cy.injective⟩⟩
      have hIH := ih (r - 1) (by omega) (by omega) G' hbipG' (fun hc => hnoM (hembG' _ hc))
        (fun c' hc' hcc' => hnoLong c' hc' (hembG' _ hcc'))
        (fun i => by simp only [G', SimpleGraph.comap_adj, Sum.map_inl, Sum.map_inr, fX, fY]; rw [dif_pos i.isLt, dif_pos i.isLt]; exact hC1 i)
        (fun i => by simp only [G', SimpleGraph.comap_adj, Sum.map_inl, Sum.map_inr, fX, fY]; rw [dif_pos i.isLt, dif_pos (Nat.mod_lt _ (by omega))]; exact hC2 i)
      -- Count edges lost when deleting `(x0, y0)`: at most `(degCX x0).card + (degCY y0).card + degRX x0 + degRY y0 - 1_{x0~y0}`!
      have hdiff : remEdges c r G ≤ remEdges c (r - 1) G' + (degCX x0).card + (degCY y0).card +
          (degRX x0 + degRY y0 - (if R.Adj (Sum.inl x0) (Sum.inr y0) then 1 else 0)) := by
        -- Compare `remEdges c (r - 1) G'` directly with `E_keep = E \ E_drop`!
        let E := Finset.univ.filter (fun p : Fin (c + r) × Fin (c + r) =>
          G.Adj (Sum.inl p.1) (Sum.inr p.2) ∧ (c ≤ p.1.val ∨ c ≤ p.2.val))
        let Ekeep := E.filter (fun p => p.1.val ≠ c + x0.val ∧ p.2.val ≠ c + y0.val)
        let Edrop := E.filter (fun p => p.1.val = c + x0.val ∨ p.2.val = c + y0.val)
        have hEsplit : E.card ≤ Ekeep.card + Edrop.card := by
          have hsub : E ⊆ Ekeep ∪ Edrop := by
            intro p hp; by_cases h : p.1.val = c + x0.val ∨ p.2.val = c + y0.val
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
            · push Not at h; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
          exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        let gX : Fin (c + r) → Fin (c + (r - 1)) := fun x =>
          if h : x.val < c then ⟨x.val, by omega⟩
          else if hne : (⟨x.val - c, by have := x.isLt; omega⟩ : Fin r) ≠ x0 then
            let idx := eX ⟨⟨x.val - c, by have := x.isLt; omega⟩, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩
            ⟨c + idx.val, by have := idx.isLt; omega⟩
          else ⟨0, by omega⟩
        let gY : Fin (c + r) → Fin (c + (r - 1)) := fun y =>
          if h : y.val < c then ⟨y.val, by omega⟩
          else if hne : (⟨y.val - c, by have := y.isLt; omega⟩ : Fin r) ≠ y0 then
            let idx := eY ⟨⟨y.val - c, by have := y.isLt; omega⟩, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩
            ⟨c + idx.val, by have := idx.isLt; omega⟩
          else ⟨0, by omega⟩
        have hfgX : ∀ x : Fin (c + r), x.val ≠ c + x0.val → fX (gX x) = x := by
          intro x hnex; dsimp only [gX]
          by_cases h : x.val < c
          · rw [dif_pos h]; dsimp only [fX]; rw [dif_pos h]
          · have hne' : (⟨x.val - c, by have := x.isLt; omega⟩ : Fin r) ≠ x0 :=
              fun he => hnex (by have := congrArg Fin.val he; dsimp at this; omega)
            rw [dif_neg h, dif_pos hne']; dsimp only [fX]
            set idx := eX ⟨⟨x.val - c, by have := x.isLt; omega⟩, Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩⟩
            rw [dif_neg (by omega)]
            have hsub : (⟨c + idx.val - c, by have := idx.isLt; omega⟩ : Fin (r - 1)) = idx := Fin.ext (by dsimp; omega)
            apply Fin.ext; dsimp; rw [hsub, Equiv.symm_apply_apply]; dsimp; omega
        have hfgY : ∀ y : Fin (c + r), y.val ≠ c + y0.val → fY (gY y) = y := by
          intro y hney; dsimp only [gY]
          by_cases h : y.val < c
          · rw [dif_pos h]; dsimp only [fY]; rw [dif_pos h]
          · have hne' : (⟨y.val - c, by have := y.isLt; omega⟩ : Fin r) ≠ y0 :=
              fun he => hney (by have := congrArg Fin.val he; dsimp at this; omega)
            rw [dif_neg h, dif_pos hne']; dsimp only [fY]
            set idx := eY ⟨⟨y.val - c, by have := y.isLt; omega⟩, Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩⟩
            rw [dif_neg (by omega)]
            have hsub : (⟨c + idx.val - c, by have := idx.isLt; omega⟩ : Fin (r - 1)) = idx := Fin.ext (by dsimp; omega)
            apply Fin.ext; dsimp; rw [hsub, Equiv.symm_apply_apply]; dsimp; omega
        have hkeep_le : Ekeep.card ≤ remEdges c (r - 1) G' := by
          unfold remEdges
          refine Finset.card_le_card_of_injOn (fun p => (gX p.1, gY p.2)) ?_ ?_
          · intro ⟨x, y⟩ hp
            rw [Finset.mem_coe, Finset.mem_filter] at hp
            obtain ⟨hEadj, hEside⟩ : G.Adj (Sum.inl x) (Sum.inr y) ∧ (c ≤ x.val ∨ c ≤ y.val) := (Finset.mem_filter.mp hp.1).2
            obtain ⟨hnex, hney⟩ : x.val ≠ c + x0.val ∧ y.val ≠ c + y0.val := hp.2
            refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
            · simp only [G', SimpleGraph.comap_adj, Sum.map_inl, Sum.map_inr]; rw [hfgX x hnex, hfgY y hney]; exact hEadj
            · rcases hEside with hx | hy
              · left; dsimp only [gX]
                have hne' : (⟨x.val - c, by have := x.isLt; omega⟩ : Fin r) ≠ x0 :=
                  fun he => hnex (by have := congrArg Fin.val he; dsimp at this; omega)
                rw [dif_neg (by omega), dif_pos hne']; dsimp; omega
              · right; dsimp only [gY]
                have hne' : (⟨y.val - c, by have := y.isLt; omega⟩ : Fin r) ≠ y0 :=
                  fun he => hney (by have := congrArg Fin.val he; dsimp at this; omega)
                rw [dif_neg (by omega), dif_pos hne']; dsimp; omega
          · intro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2 heq
            rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
            obtain ⟨hx1, hy1⟩ := hp1.2; obtain ⟨hx2, hy2⟩ := hp2.2
            have heqX : gX x1 = gX x2 := congrArg Prod.fst heq
            have heqY : gY y1 = gY y2 := congrArg Prod.snd heq
            exact Prod.ext (by rw [← hfgX x1 hx1, ← hfgX x2 hx2, heqX])
              (by rw [← hfgY y1 hy1, ← hfgY y2 hy2, heqY])
        have hdrop_le : Edrop.card ≤ (degCX x0).card + (degCY y0).card +
            (degRX x0 + degRY y0 - (if R.Adj (Sum.inl x0) (Sum.inr y0) then 1 else 0)) := by
          let D1 := Edrop.filter (fun p => p.1.val = c + x0.val ∧ p.2.val < c)
          let D2 := Edrop.filter (fun p => p.1.val < c ∧ p.2.val = c + y0.val)
          let D3 := Edrop.filter (fun p => p.1.val = c + x0.val ∧ c ≤ p.2.val)
          let D4 := Edrop.filter (fun p => c ≤ p.1.val ∧ p.2.val = c + y0.val ∧ p.1.val ≠ c + x0.val)
          have hsubD : Edrop ⊆ D1 ∪ D2 ∪ D3 ∪ D4 := by
            intro ⟨x, y⟩ hp
            have h : x.val = c + x0.val ∨ y.val = c + y0.val := (Finset.mem_filter.mp hp).2
            rcases h with hx | hy
            · by_cases hyc : y.val < c
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hx, hyc⟩)))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hx, by dsimp; omega⟩))
            · by_cases hxc : x.val < c
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hxc, hy⟩)))
              · by_cases hxe : x.val = c + x0.val
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hxe, by dsimp; omega⟩))
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by dsimp; omega, hy, hxe⟩)
          have hD1 : D1.card ≤ (degCX x0).card := by
            refine Finset.card_le_card_of_injOn (fun p => if h : p.2.val < c then ⟨p.2.val, h⟩ else ⟨0, by omega⟩) ?_ ?_
            · intro ⟨x, y⟩ hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
              simp only [dif_pos hp.2.2, Finset.mem_coe, degCX, Finset.mem_filter, Finset.mem_univ, true_and]
              have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hp.1).1).2.1
              have hx : (⟨c + x0.val, by have := x0.isLt; omega⟩ : Fin (c + r)) = x := Fin.ext hp.2.1.symm
              have hy : (⟨y.val, by have := y.isLt; omega⟩ : Fin (c + r)) = y := Fin.ext rfl
              rw [hx, hy]; exact hadj
            · intro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
              simp only [dif_pos hp1.2.2, dif_pos hp2.2.2] at heq
              exact Prod.ext (Fin.ext (hp1.2.1.trans hp2.2.1.symm)) (Fin.ext (by simpa using congrArg Fin.val heq))
          have hD2 : D2.card ≤ (degCY y0).card := by
            refine Finset.card_le_card_of_injOn (fun p => if h : p.1.val < c then ⟨p.1.val, h⟩ else ⟨0, by omega⟩) ?_ ?_
            · intro ⟨x, y⟩ hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
              simp only [dif_pos hp.2.1, Finset.mem_coe, degCY, Finset.mem_filter, Finset.mem_univ, true_and]
              have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hp.1).1).2.1
              have hx : (⟨x.val, by have := x.isLt; omega⟩ : Fin (c + r)) = x := Fin.ext rfl
              have hy : (⟨c + y0.val, by have := y0.isLt; omega⟩ : Fin (c + r)) = y := Fin.ext hp.2.2.symm
              rw [hx, hy]; exact hadj
            · intro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
              simp only [dif_pos hp1.2.1, dif_pos hp2.2.1] at heq
              exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val heq)) (Fin.ext (hp1.2.2.trans hp2.2.2.symm))
          have hD3 : D3.card ≤ degRX x0 := by
            refine Finset.card_le_card_of_injOn (fun p => ⟨p.2.val - c, by have := p.2.isLt; omega⟩) ?_ ?_
            · intro ⟨x, y⟩ hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
              simp only [Finset.mem_coe, degRX, Finset.mem_filter, Finset.mem_univ, true_and, R]
              have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hp.1).1).2.1
              obtain ⟨hxe, hyc⟩ : x.val = c + x0.val ∧ c ≤ y.val := hp.2
              have hx : (⟨c + x0.val, by have := x0.isLt; omega⟩ : Fin (c + r)) = x := Fin.ext hxe.symm
              have hy : (⟨c + (y.val - c), by have := y.isLt; omega⟩ : Fin (c + r)) = y := Fin.ext (by dsimp; omega)
              rw [hx, hy]; exact hadj
            · intro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
              obtain ⟨hx1e, hy1c⟩ : x1.val = c + x0.val ∧ c ≤ y1.val := hp1.2
              obtain ⟨hx2e, hy2c⟩ : x2.val = c + x0.val ∧ c ≤ y2.val := hp2.2
              have hv : y1.val - c = y2.val - c := by simpa using congrArg Fin.val heq
              exact Prod.ext (Fin.ext (hx1e.trans hx2e.symm)) (show y1 = y2 from Fin.ext (by omega))
          have hD4 : D4.card ≤ degRY y0 - (if R.Adj (Sum.inl x0) (Sum.inr y0) then 1 else 0) := by
            have hle : D4.card ≤ ((Finset.univ.filter (fun x : Fin r => R.Adj (Sum.inl x) (Sum.inr y0))).erase x0).card := by
              refine Finset.card_le_card_of_injOn (fun p => ⟨p.1.val - c, by have := p.1.isLt; omega⟩) ?_ ?_
              · intro ⟨x, y⟩ hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
                simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, R]
                obtain ⟨hxc, hye, hxne⟩ : c ≤ x.val ∧ y.val = c + y0.val ∧ x.val ≠ c + x0.val := hp.2
                refine ⟨fun he => hxne (by have := congrArg Fin.val he; dsimp at this; omega), ?_⟩
                have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hp.1).1).2.1
                have hx : (⟨c + (x.val - c), by have := x.isLt; omega⟩ : Fin (c + r)) = x := Fin.ext (by dsimp; omega)
                have hy : (⟨c + y0.val, by have := y0.isLt; omega⟩ : Fin (c + r)) = y := Fin.ext hye.symm
                rw [hx, hy]; exact hadj
              · intro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
                obtain ⟨hx1c, hy1e, _⟩ : c ≤ x1.val ∧ y1.val = c + y0.val ∧ x1.val ≠ c + x0.val := hp1.2
                obtain ⟨hx2c, hy2e, _⟩ : c ≤ x2.val ∧ y2.val = c + y0.val ∧ x2.val ≠ c + x0.val := hp2.2
                have hv : x1.val - c = x2.val - c := by simpa using congrArg Fin.val heq
                exact Prod.ext (show x1 = x2 from Fin.ext (by omega)) (Fin.ext (hy1e.trans hy2e.symm))
            split_ifs with hxy
            · have hmem : x0 ∈ Finset.univ.filter (fun x : Fin r => R.Adj (Sum.inl x) (Sum.inr y0)) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
              rw [Finset.card_erase_of_mem hmem] at hle; exact hle
            · have hnot : x0 ∉ Finset.univ.filter (fun x : Fin r => R.Adj (Sum.inl x) (Sum.inr y0)) := by
                simp [hxy]
              rw [Finset.erase_eq_of_notMem hnot] at hle; simpa using hle
          have h1 := Finset.card_le_card hsubD
          have h2 := Finset.card_union_le (D1 ∪ D2 ∪ D3) D4
          have h3 := Finset.card_union_le (D1 ∪ D2) D3
          have h4 := Finset.card_union_le D1 D2
          have hge1 : (if R.Adj (Sum.inl x0) (Sum.inr y0) then 1 else 0) ≤ degRY y0 := by
            split_ifs with hxy
            · exact Finset.card_pos.mpr ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩
            · omega
          omega
        change E.card ≤ _; omega
      have hx0c := hdegCX_le x0
      have hy0c := hdegCY_le y0
      -- Increment check: `(r - 1) * c + ((r - 1)^2 + 1) / 2 + c + (r - 1) <= r * c + (r^2 + 1) / 2`!
      have hinc : (r - 1) * c + ((r - 1) * (r - 1) + 1) / 2 + c + (r - 1) ≤ r * c + (r * r + 1) / 2 := by
        have hrc : (r - 1) * c + c = r * c := by
          conv_rhs => rw [show r = (r - 1) + 1 by omega]
          rw [Nat.add_mul, one_mul]
        have hsq : (r - 1) * (r - 1) + 2 * r - 1 = r * r := by
          zify [show 1 ≤ r by omega, show 1 ≤ (r - 1) * (r - 1) + 2 * r by omega]; ring
        omega
      omega
    -- Now `EVERY` pair `(x, y)` in `R` satisfies `degRX x + degRY y - 1_{x~y} >= r` (in particular Ore `degRX x + degRY y >= r`!)
    push Not at hlow
    have horeR : ∀ x y : Fin r, ¬ R.Adj (Sum.inl x) (Sum.inr y) → r ≤ degRX x + degRY y := by
      intro x y hna; have h := hlow x y; rw [if_neg hna] at h; omega
    -- Case 2: `R` is disconnected -> balanced split into `(a1, a1)` + `(r - a1, r - a1)`, apply IH to both!
    by_cases hRconn : R.Connected
    · -- Case 3: `R` is CONNECTED and satisfies Ore -> Hamiltonian path `P = (ux, vy)`!
      obtain ⟨ux, vy, hux, hvy, hP1, hP2⟩ := bip_ore_ham_path_aux hr2 R hbipR hRconn horeR
      have harc : ∀ (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓc : 2 * ℓ ≤ c)
          (px py : Fin ℓ → Fin r), Function.Injective px → Function.Injective py →
          (∀ t : Fin ℓ, R.Adj (Sum.inl (px t)) (Sum.inr (py t))) →
          (∀ t : Fin (ℓ - 1), R.Adj (Sum.inr (py ⟨t.val, by have := t.isLt; omega⟩)) (Sum.inl (px ⟨t.val + 1, by have := t.isLt; omega⟩))) →
          (degCX (px ⟨0, by omega⟩)).Nonempty → (degCY (py ⟨ℓ - 1, by omega⟩)).Nonempty →
          (degCX (px ⟨0, by omega⟩)).card + (degCY (py ⟨ℓ - 1, by omega⟩)).card + (2 * ℓ - 1) ≤ c :=
        fun ℓ hℓ1 hℓc px py hpx hpy hp1 hp2 hneX hneY =>
          bip_rem_arc_bound (by omega) G hnoLong hC1 hC2 ℓ hℓ1 hℓc px py hpx hpy hp1
            (fun t => (G.adj_comm _ _).mp (hp2 t)) hneX hneY
      -- Pair `ux i` with `vy ((i + r / 2) % r)` along the Hamiltonian path `P`!
      set sh := r / 2
      let π : Fin r → Fin r := fun i => ⟨(i.val + sh) % r, Nat.mod_lt _ (by omega)⟩
      have hπ_inj : Function.Injective π := fin_shift_inj (by omega)
      have hpair_bnd : ∀ i : Fin r, (degCX (ux i)).card + (degCY (vy (π i))).card ≤ c - (r + 1) / 2 := by
        intro i
        by_cases hX0 : (degCX (ux i)).card = 0
        · have := hdegCY_le (vy (π i)); omega
        · by_cases hY0 : (degCY (vy (π i))).card = 0
          · have := hdegCX_le (ux i); omega
          · have hneX : (degCX (ux i)).Nonempty := Finset.card_pos.mp (by omega)
            have hneY : (degCY (vy (π i))).Nonempty := Finset.card_pos.mp (by omega)
            have hilt := i.isLt
            by_cases hwrap : i.val + sh < r
            · -- Forward subpath `ux i - vy i - ... - ux (i + sh) - vy (i + sh)` of `ℓ = sh + 1`!
              set ℓ := sh + 1
              have hπeq : π i = ⟨i.val + sh, hwrap⟩ := Fin.ext (by dsimp [π]; exact Nat.mod_eq_of_lt hwrap)
              let px : Fin ℓ → Fin r := fun t => ux ⟨i.val + t.val, by have := t.isLt; omega⟩
              let py : Fin ℓ → Fin r := fun t => vy ⟨i.val + t.val, by have := t.isLt; omega⟩
              have h1 := harc ℓ (by omega) (by omega) px py
                (fun a b hab => Fin.ext (by have := congrArg Fin.val (hux hab); dsimp at this; omega))
                (fun a b hab => Fin.ext (by have := congrArg Fin.val (hvy hab); dsimp at this; omega))
                (fun t => hP1 _)
                (fun t => by
                  have h := hP2 ⟨i.val + t.val, by have := t.isLt; omega⟩
                  have he1 : (⟨(⟨i.val + t.val, by have := t.isLt; omega⟩ : Fin (r - 1)).val, by omega⟩ : Fin r) = ⟨i.val + t.val, by have := t.isLt; omega⟩ := rfl
                  have he2 : (⟨(⟨i.val + t.val, by have := t.isLt; omega⟩ : Fin (r - 1)).val + 1, by dsimp; have := t.isLt; omega⟩ : Fin r) = ⟨i.val + (t.val + 1), by have := t.isLt; omega⟩ := Fin.ext (by dsimp; omega)
                  rw [he1, he2] at h; exact h)
                (by simpa [px] using hneX)
                (by
                  have he : py ⟨ℓ - 1, by omega⟩ = vy (π i) := by rw [hπeq]; apply congrArg vy; exact Fin.ext (by dsimp; omega)
                  rw [he]; exact hneY)
              have he0 : px ⟨0, by omega⟩ = ux i := by apply congrArg ux; exact Fin.ext (by simp)
              have hel : py ⟨ℓ - 1, by omega⟩ = vy (π i) := by rw [hπeq]; apply congrArg vy; exact Fin.ext (by dsimp; omega)
              rw [he0, hel] at h1; omega
            · -- Backward subpath `ux i - vy (i-1) - ux (i-1) - ... - ux (j+1) - vy j` where `j = i + sh - r < i` (`ℓ = i - j = r - sh`)!
              set j := i.val + sh - r
              set ℓ := r - sh
              have hπeq : π i = ⟨j, by omega⟩ := Fin.ext (by dsimp [π]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)])
              let px : Fin ℓ → Fin r := fun t => ux ⟨i.val - t.val, by omega⟩
              let py : Fin ℓ → Fin r := fun t => vy ⟨i.val - 1 - t.val, by omega⟩
              have h1 := harc ℓ (by omega) (by omega) px py
                (fun a b hab => Fin.ext (by have := congrArg Fin.val (hux hab); dsimp at this; have := a.isLt; have := b.isLt; omega))
                (fun a b hab => Fin.ext (by have := congrArg Fin.val (hvy hab); dsimp at this; have := a.isLt; have := b.isLt; omega))
                (fun t => by
                  have htlt := t.isLt
                  have h := hP2 ⟨i.val - 1 - t.val, by omega⟩
                  have he2 : (⟨(⟨i.val - 1 - t.val, by omega⟩ : Fin (r - 1)).val + 1, by omega⟩ : Fin r) = ⟨i.val - t.val, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [he2] at h; exact h.symm)
                (fun t => by
                  have htlt := t.isLt
                  have h := hP1 ⟨i.val - 1 - t.val, by omega⟩
                  dsimp only [px, py]
                  have he : (⟨i.val - (t.val + 1), by omega⟩ : Fin r) = ⟨i.val - 1 - t.val, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [he]; exact h.symm)
                (by simpa [px] using hneX)
                (by
                  have he : py ⟨ℓ - 1, by omega⟩ = vy (π i) := by rw [hπeq]; apply congrArg vy; exact Fin.ext (by dsimp; omega)
                  rw [he]; exact hneY)
              have he0 : px ⟨0, by omega⟩ = ux i := by apply congrArg ux; exact Fin.ext (by simp)
              have hel : py ⟨ℓ - 1, by omega⟩ = vy (π i) := by rw [hπeq]; apply congrArg vy; exact Fin.ext (by dsimp; omega)
              rw [he0, hel] at h1; omega
      have hsumX : ∑ i : Fin r, (degCX i).card = ∑ i : Fin r, (degCX (ux i)).card :=
        (Fintype.sum_equiv (Equiv.ofBijective ux ⟨hux, Finite.injective_iff_surjective.mp hux⟩) _ _ (fun _ => rfl)).symm
      have hsumY : ∑ j : Fin r, (degCY j).card = ∑ i : Fin r, (degCY (vy (π i))).card := by
        have h1 : ∑ j : Fin r, (degCY j).card = ∑ j : Fin r, (degCY (vy j)).card :=
          (Fintype.sum_equiv (Equiv.ofBijective vy ⟨hvy, Finite.injective_iff_surjective.mp hvy⟩) _ _ (fun _ => rfl)).symm
        rw [h1]
        exact (Fintype.sum_equiv (Equiv.ofBijective π ⟨hπ_inj, Finite.injective_iff_surjective.mp hπ_inj⟩) _ _ (fun _ => rfl)).symm
      have hcross : (∑ i : Fin r, (degCX i).card) + (∑ j : Fin r, (degCY j).card) ≤ r * (c - (r + 1) / 2) := by
        rw [hsumX, hsumY, ← Finset.sum_add_distrib]
        calc ∑ i : Fin r, ((degCX (ux i)).card + (degCY (vy (π i))).card)
            ≤ ∑ _i : Fin r, (c - (r + 1) / 2) := Finset.sum_le_sum (fun i _ => hpair_bnd i)
          _ = r * (c - (r + 1) / 2) := by simp
      have heR_le : bipEdges R ≤ r * r := by
        unfold bipEdges
        calc (Finset.univ.filter fun p : Fin r × Fin r => R.Adj (Sum.inl p.1) (Sum.inr p.2)).card
            ≤ (Finset.univ : Finset (Fin r × Fin r)).card := Finset.card_filter_le _ _
          _ = r * r := by simp
      have harith : r * r + r * (c - (r + 1) / 2) ≤ r * c + (r * r + 1) / 2 := by
        have hle_c : (r + 1) / 2 ≤ c := by omega
        have h1 : r * (c - (r + 1) / 2) + r * ((r + 1) / 2) = r * c := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle_c]
        have h2 : r * r ≤ r * ((r + 1) / 2) + (r * r + 1) / 2 := by
          by_cases hpar : r % 2 = 0
          · set q := r / 2; have hrq : r = 2 * q := by omega
            have hdiv1 : (r + 1) / 2 = q := by omega
            have hdiv2 : (r * r + 1) / 2 = 2 * q * q := by
              rw [hrq]; have hmul : 2 * q * (2 * q) + 1 = 2 * (2 * q * q) + 1 := by ring
              rw [hmul]; omega
            rw [hdiv1, hdiv2, hrq]; nlinarith
          · set q := r / 2; have hrq : r = 2 * q + 1 := by omega
            have hdiv1 : (r + 1) / 2 = q + 1 := by omega
            have hdiv2 : (r * r + 1) / 2 = 2 * q * q + 2 * q + 1 := by
              rw [hrq]; have hmul : (2 * q + 1) * (2 * q + 1) + 1 = 2 * (2 * q * q + 2 * q + 1) := by ring
              rw [hmul]; omega
            rw [hdiv1, hdiv2, hrq]; nlinarith
        omega
      omega
    · -- Case 2: `R` is DISCONNECTED -> balanced partition `(X1, Y1)` + `(X2, Y2)` (`|X1| = |Y1| = a1`, `1 <= a1 < r`)!
      have hneR : Nonempty (Fin r ⊕ Fin r) := ⟨Sum.inl ⟨0, by omega⟩⟩
      have hnotpre : ¬ R.Preconnected := fun hp => hRconn (SimpleGraph.Connected.mk hp)
      unfold SimpleGraph.Preconnected at hnotpre; push Not at hnotpre
      obtain ⟨u0, v0, huv0⟩ := hnotpre
      let Comp : Finset (Fin r ⊕ Fin r) := Finset.univ.filter (fun w => R.Reachable u0 w)
      let X1 : Finset (Fin r) := Finset.univ.filter (fun x => Sum.inl x ∈ Comp)
      let Y1 : Finset (Fin r) := Finset.univ.filter (fun y => Sum.inr y ∈ Comp)
      let X2 : Finset (Fin r) := Finset.univ \ X1
      let Y2 : Finset (Fin r) := Finset.univ \ Y1
      have hno12 : ∀ x ∈ X1, ∀ y ∈ Y2, ¬ R.Adj (Sum.inl x) (Sum.inr y) := by
        intro x hx y hy hadj
        have hrx : R.Reachable u0 (Sum.inl x) := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
        have hny : Sum.inr y ∉ Comp := by
          intro hc; exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        exact hny (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrx.trans hadj.reachable⟩)
      have hno21 : ∀ x ∈ X2, ∀ y ∈ Y1, ¬ R.Adj (Sum.inl x) (Sum.inr y) := by
        intro x hx y hy hadj
        have hry : R.Reachable u0 (Sum.inr y) := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).2
        have hnx : Sum.inl x ∉ Comp := by
          intro hc; exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        exact hnx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry.trans hadj.symm.reachable⟩)
      have hX12 : X1.card + X2.card = r := by
        have hle : X1.card ≤ r := by calc X1.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
                                          _ = r := by simp
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp; omega
      have hY12 : Y1.card + Y2.card = r := by
        have hle : Y1.card ≤ r := by calc Y1.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
                                          _ = r := by simp
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp; omega
      have h1pos : 1 ≤ X1.card + Y1.card := by
        cases hu0 : u0 with
        | inl x => have : x ∈ X1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hu0]⟩⟩
                   have := Finset.card_pos.mpr ⟨x, this⟩; omega
        | inr y => have : y ∈ Y1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hu0]⟩⟩
                   have := Finset.card_pos.mpr ⟨y, this⟩; omega
      have h2pos : 1 ≤ X2.card + Y2.card := by
        cases hv0 : v0 with
        | inl x => have : x ∈ X2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => huv0 (by rw [hv0]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2)⟩
                   have := Finset.card_pos.mpr ⟨x, this⟩; omega
        | inr y => have : y ∈ Y2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => huv0 (by rw [hv0]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2)⟩
                   have := Finset.card_pos.mpr ⟨y, this⟩; omega
      -- Every vertex in `X1` has `degRX x <= Y1.card`, etc.!
      have hX1_deg : ∀ x ∈ X1, degRX x ≤ Y1.card := fun x hx =>
        Finset.card_le_card (fun y hy => by
          by_contra hny; exact hno12 x hx y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hny⟩) (Finset.mem_filter.mp hy).2)
      have hY2_deg : ∀ y ∈ Y2, degRY y ≤ X2.card := fun y hy =>
        Finset.card_le_card (fun x hx => by
          by_contra hnx
          have hx1 : x ∈ X1 := by by_contra h; exact hnx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
          exact hno12 x hx1 y hy (Finset.mem_filter.mp hx).2)
      have hX2_deg : ∀ x ∈ X2, degRX x ≤ Y2.card := fun x hx =>
        Finset.card_le_card (fun y hy => by
          by_contra hny
          have hy1 : y ∈ Y1 := by by_contra h; exact hny (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
          exact hno21 x hx y hy1 (Finset.mem_filter.mp hy).2)
      have hY1_deg : ∀ y ∈ Y1, degRY y ≤ X1.card := fun y hy =>
        Finset.card_le_card (fun x hx => by
          by_contra hnx; exact hno21 x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnx⟩) y hy (Finset.mem_filter.mp hx).2)
      -- Force `1 <= X1.card`, `1 <= Y1.card`, `1 <= X2.card`, `1 <= Y2.card` AND `X1.card = Y1.card`!
      have hX1pos : 1 ≤ X1.card := by
        by_contra h0; have hX1z : X1.card = 0 := by omega
        obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega : 0 < Y1.card)
        obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by omega : 0 < X2.card)
        have := horeR x2 y1 (hno21 x2 hx2 y1 hy1); have := hX2_deg x2 hx2; have := hY1_deg y1 hy1; omega
      have hY1pos : 1 ≤ Y1.card := by
        by_contra h0; have hY1z : Y1.card = 0 := by omega
        obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < X1.card)
        obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (by omega : 0 < Y2.card)
        have := horeR x1 y2 (hno12 x1 hx1 y2 hy2); have := hX1_deg x1 hx1; have := hY2_deg y2 hy2; omega
      have hX2pos : 1 ≤ X2.card := by
        by_contra h0; have hX2z : X2.card = 0 := by omega
        obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < X1.card)
        obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (by omega : 0 < Y2.card)
        have := horeR x1 y2 (hno12 x1 hx1 y2 hy2); have := hX1_deg x1 hx1; have := hY2_deg y2 hy2; omega
      have hY2pos : 1 ≤ Y2.card := by
        by_contra h0; have hY2z : Y2.card = 0 := by omega
        obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega : 0 < Y1.card)
        obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by omega : 0 < X2.card)
        have := horeR x2 y1 (hno21 x2 hx2 y1 hy1); have := hX2_deg x2 hx2; have := hY1_deg y1 hy1; omega
      have hbal : X1.card = Y1.card := by
        obtain ⟨x1, hx1⟩ := Finset.card_pos.mp hX1pos
        obtain ⟨y1, hy1⟩ := Finset.card_pos.mp hY1pos
        obtain ⟨x2, hx2⟩ := Finset.card_pos.mp hX2pos
        obtain ⟨y2, hy2⟩ := Finset.card_pos.mp hY2pos
        have h1 := horeR x1 y2 (hno12 x1 hx1 y2 hy2); have := hX1_deg x1 hx1; have := hY2_deg y2 hy2
        have h2 := horeR x2 y1 (hno21 x2 hx2 y1 hy1); have := hX2_deg x2 hx2; have := hY1_deg y1 hy1
        omega
      -- Apply IH to `G[C ∪ (X1, Y1)]` (size `a1`) and `G[C ∪ (X2, Y2)]` (size `a2`)!
      set a1 := X1.card
      set a2 := X2.card
      have ha12 : a1 + a2 = r := hX12
      have hY1eq : Y1.card = a1 := hbal.symm
      have hY2eq : Y2.card = a2 := by omega
      have hsub_ind : ∀ (SX SY : Finset (Fin r)) (a : ℕ) (hSX : SX.card = a) (hSY : SY.card = a) (ha : a < r),
          ((SX ×ˢ SY).filter (fun p : Fin r × Fin r => R.Adj (Sum.inl p.1) (Sum.inr p.2))).card +
          (∑ i ∈ SX, (degCX i).card) + (∑ j ∈ SY, (degCY j).card) ≤ a * c + (a * a + 1) / 2 :=
        fun SX SY a hSX hSY ha => bip_rem_sub_ind hm hc hr G hbip hnoM hnoLong hC1 hC2 ih SX SY a hSX hSY ha
      have hb1 := hsub_ind X1 Y1 a1 rfl hY1eq (by omega)
      have hb2 := hsub_ind X2 Y2 a2 rfl hY2eq (by omega)
      -- Split `bipEdges R`, `∑ degCX`, `∑ degCY` across `(X1, Y1)` and `(X2, Y2)`!
      have heR_split : bipEdges R ≤
          ((X1 ×ˢ Y1).filter (fun p : Fin r × Fin r => R.Adj (Sum.inl p.1) (Sum.inr p.2))).card +
          ((X2 ×ˢ Y2).filter (fun p : Fin r × Fin r => R.Adj (Sum.inl p.1) (Sum.inr p.2))).card := by
        unfold bipEdges
        calc (Finset.univ.filter fun p : Fin r × Fin r => R.Adj (Sum.inl p.1) (Sum.inr p.2)).card
            ≤ (((X1 ×ˢ Y1).filter (fun p => R.Adj (Sum.inl p.1) (Sum.inr p.2))) ∪
               ((X2 ×ˢ Y2).filter (fun p => R.Adj (Sum.inl p.1) (Sum.inr p.2)))).card := by
              apply Finset.card_le_card; intro ⟨x, y⟩ hp
              have hadj := (Finset.mem_filter.mp hp).2
              by_cases hx : x ∈ X1 <;> by_cases hy : y ∈ Y1
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hadj⟩)
              · exact False.elim (hno12 x hx y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩) hadj)
              · exact False.elim (hno21 x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩) y hy hadj)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩, hadj⟩)
          _ ≤ _ := Finset.card_union_le _ _
      have hX_split : ∑ i : Fin r, (degCX i).card = (∑ i ∈ X1, (degCX i).card) + (∑ i ∈ X2, (degCX i).card) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ X1)]
      have hY_split : ∑ j : Fin r, (degCY j).card = (∑ j ∈ Y1, (degCY j).card) + (∑ j ∈ Y2, (degCY j).card) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ Y1)]
      have hsq_add : (a1 * a1 + 1) / 2 + (a2 * a2 + 1) / 2 ≤ (r * r + 1) / 2 := by
        have h1 : a1 * a1 + a2 * a2 + 2 ≤ r * r := by
          rw [← ha12]
          have hmul : 1 ≤ a1 * a2 := Nat.mul_pos hX1pos hX2pos
          have hexp : (a1 + a2) * (a1 + a2) = a1 * a1 + a2 * a2 + 2 * (a1 * a2) := by ring
          omega
        omega
      have hrc_add : a1 * c + a2 * c = r * c := by rw [← Nat.add_mul, ha12]
      omega

end Erdos556EvenH1H3

-- Main Theorem: Kernel-verified proof of `OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H1_R1.H3`.
open SimpleGraph Finset in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro m hm G hbip hnoM ⟨c0, hc0, hcyc0⟩
  -- Every cycle `C_{2k}` in `G` has `k <= 2 * m`!
  have hle2m : ∀ k : ℕ, 3 ≤ k → cycleGraph (2 * k) ⊑ G → k ≤ 2 * m := by
    intro k hk hck
    obtain ⟨ux, _, hux, _, _, _⟩ := Erdos556EvenH1H3.alt_of_cycle hk G hbip hck
    have h := Fintype.card_le_of_injective ux hux
    simpa using h
  -- Take a LONGEST cycle `C_{2c}` in `G` (`m + 1 <= c <= 2 * m`)!
  let SC : Finset ℕ := (Finset.range (2 * m + 1)).filter (fun k => m + 1 ≤ k ∧ cycleGraph (2 * k) ⊑ G)
  have hc0_in : c0 ∈ SC :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hle2m c0 (by omega) hcyc0; omega), hc0, hcyc0⟩
  let c := SC.max' ⟨c0, hc0_in⟩
  have hc_mem := Finset.mem_filter.mp (Finset.max'_mem SC ⟨c0, hc0_in⟩)
  have hc_ge : m + 1 ≤ c := hc_mem.2.1
  have hc_le : c ≤ 2 * m := by have := Finset.mem_range.mp hc_mem.1; omega
  have hc_cyc : cycleGraph (2 * c) ⊑ G := hc_mem.2.2
  have hnoLong : ∀ c' : ℕ, c < c' → ¬ (cycleGraph (2 * c') ⊑ G) := by
    intro c' hc' hcc'
    have hc'le := hle2m c' (by omega) hcc'
    have h1 := Finset.le_max' SC c' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hcc'⟩)
    omega
  -- Reindex `(Fin (2 * m) ⊕ Fin (2 * m))` to `(Fin (c + r) ⊕ Fin (c + r))` putting the `C_{2c}` first!
  set r := 2 * m - c
  have hcr : c + r = 2 * m := by omega
  obtain ⟨ux, vy, hux, hvy, h1, h2⟩ := Erdos556EvenH1H3.alt_of_cycle (by omega) G hbip hc_cyc
  let imX : Finset (Fin (2 * m)) := Finset.univ.image ux
  let imY : Finset (Fin (2 * m)) := Finset.univ.image vy
  have hremX : (Finset.univ \ imX).card = r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hux]; simp; omega
  have hremY : (Finset.univ \ imY).card = r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hvy]; simp; omega
  let eRX := (Finset.univ \ imX).equivFinOfCardEq hremX
  let eRY := (Finset.univ \ imY).equivFinOfCardEq hremY
  let fX : Fin (c + r) → Fin (2 * m) := fun t =>
    if ht : t.val < c then ux ⟨t.val, ht⟩ else (eRX.symm ⟨t.val - c, by have := t.isLt; omega⟩).val
  let fY : Fin (c + r) → Fin (2 * m) := fun t =>
    if ht : t.val < c then vy ⟨t.val, ht⟩ else (eRY.symm ⟨t.val - c, by have := t.isLt; omega⟩).val
  have hfXinj : Function.Injective fX := by
    intro a b hab; dsimp only [fX] at hab; have ha := a.isLt; have hb := b.isLt
    split_ifs at hab with ha' hb' hb'
    · exact Fin.ext (by simpa using congrArg Fin.val (hux hab))
    · exact False.elim ((Finset.mem_sdiff.mp (eRX.symm _).2).2 (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab⟩))
    · exact False.elim ((Finset.mem_sdiff.mp (eRX.symm _).2).2 (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab.symm⟩))
    · have h := congrArg Fin.val (eRX.symm.injective (Subtype.ext hab)); dsimp at h; exact Fin.ext (by omega)
  have hfYinj : Function.Injective fY := by
    intro a b hab; dsimp only [fY] at hab; have ha := a.isLt; have hb := b.isLt
    split_ifs at hab with ha' hb' hb'
    · exact Fin.ext (by simpa using congrArg Fin.val (hvy hab))
    · exact False.elim ((Finset.mem_sdiff.mp (eRY.symm _).2).2 (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab⟩))
    · exact False.elim ((Finset.mem_sdiff.mp (eRY.symm _).2).2 (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab.symm⟩))
    · have h := congrArg Fin.val (eRY.symm.injective (Subtype.ext hab)); dsimp at h; exact Fin.ext (by omega)
  let G' : SimpleGraph (Fin (c + r) ⊕ Fin (c + r)) := G.comap (Sum.map fX fY)
  have hbipG' : Erdos556EvenH1H3.IsBip G' := by
    intro u v h; have := hbip _ _ h; cases u <;> cases v <;> simp at this ⊢
  have hembG' : ∀ k, cycleGraph k ⊑ G' → cycleGraph k ⊑ G := fun k ⟨cy⟩ =>
    ⟨⟨⟨(Sum.map fX fY) ∘ cy.toHom, fun h => cy.toHom.map_rel h⟩,
      (Function.Injective.sumMap hfXinj hfYinj).comp cy.injective⟩⟩
  -- Induced `H` on `Fin c ⊕ Fin c` (first `c` vertices)
  let embH : Fin c → Fin (c + r) := fun i => ⟨i.val, by have := i.isLt; omega⟩
  have hembHinj : Function.Injective embH := fun _ _ h => Fin.ext (congrArg (fun x : Fin (c + r) => x.val) h)
  let H : SimpleGraph (Fin c ⊕ Fin c) := G'.comap (Sum.map embH embH)
  have hbipH : Erdos556EvenH1H3.IsBip H := by
    intro u v h; have := hbipG' _ _ h; cases u <;> cases v <;> simp at this ⊢
  have hembH : ∀ k, cycleGraph k ⊑ H → cycleGraph k ⊑ G' := fun k ⟨cy⟩ =>
    ⟨⟨⟨(Sum.map embH embH) ∘ cy.toHom, fun h => cy.toHom.map_rel h⟩,
      (Function.Injective.sumMap hembHinj hembHinj).comp cy.injective⟩⟩
  have hC1' : ∀ i : Fin c, G'.Adj (Sum.inl ⟨i.val, by have := i.isLt; omega⟩) (Sum.inr ⟨i.val, by have := i.isLt; omega⟩) := by
    intro i; simp only [G', SimpleGraph.comap_adj, Sum.map_inl, Sum.map_inr, fX, fY]; rw [dif_pos i.isLt, dif_pos i.isLt]; exact h1 i
  have hC2' : ∀ i : Fin c, G'.Adj (Sum.inr ⟨i.val, by have := i.isLt; omega⟩)
      (Sum.inl ⟨(i.val + 1) % c, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < c); omega⟩) := by
    intro i; simp only [G', SimpleGraph.comap_adj, Sum.map_inl, Sum.map_inr, fX, fY]; rw [dif_pos i.isLt, dif_pos (Nat.mod_lt _ (by omega))]; exact h2 i
  have hhamH : cycleGraph (2 * c) ⊑ H :=
    Erdos556EvenH1H3.cycle_of_alt (by omega) (fun i => Sum.inl i) (fun i => Sum.inr i)
      Sum.inl_injective Sum.inr_injective (fun _ _ h => by cases h)
      (fun i => hC1' i) (fun i => hC2' i)
  have hH_bnd : Erdos556EvenH1H3.bipEdges H ≤ c * c / 2 - 1 := by
    have hce : c = m + 1 + (c - (m + 1)) := by omega
    let embH' : Fin (m + 1 + (c - (m + 1))) → Fin (c + r) := fun i => ⟨i.val, by have := i.isLt; omega⟩
    have hembH'inj : Function.Injective embH' := fun _ _ h' => Fin.ext (congrArg (fun x : Fin (c + r) => x.val) h')
    let H' : SimpleGraph (Fin (m + 1 + (c - (m + 1))) ⊕ Fin (m + 1 + (c - (m + 1)))) :=
      G'.comap (Sum.map embH' embH')
    have h := Erdos556EvenH1H3.bip_ham_no_C2m_bound hm (c - (m + 1)) H'
      (by intro u v h'; have := hbipG' _ _ h'; cases u <;> cases v <;> simp at this ⊢)
      (by
        refine Erdos556EvenH1H3.cycle_of_alt (by omega) (fun i => Sum.inl i) (fun i => Sum.inr i)
          Sum.inl_injective Sum.inr_injective (fun _ _ h' => by cases h') ?_ ?_
        · intro i; exact hC1' ⟨i.val, by have := i.isLt; omega⟩
        · intro i
          have h' := hC2' ⟨i.val, by have := i.isLt; omega⟩
          show G'.Adj (Sum.inr (embH' i)) (Sum.inl (embH' ⟨(i.val + 1) % (m + 1 + (c - (m + 1))),
            Nat.mod_lt _ (by omega)⟩))
          convert h' using 2
          apply Fin.ext; dsimp [embH']; exact congrArg ((i.val + 1) % ·) hce.symm)
      (fun hcM => hnoM (hembG' (2 * m) (by
        obtain ⟨cy⟩ := hcM
        exact ⟨⟨⟨(Sum.map embH' embH') ∘ cy.toHom,
          fun h' => cy.toHom.map_rel h'⟩,
          (Function.Injective.sumMap hembH'inj hembH'inj).comp cy.injective⟩⟩)))
    have hcard_eq : Erdos556EvenH1H3.bipEdges H = Erdos556EvenH1H3.bipEdges H' := by
      unfold Erdos556EvenH1H3.bipEdges
      apply Finset.card_bij (fun p _ => (⟨p.1.val, by have := p.1.isLt; omega⟩, ⟨p.2.val, by have := p.2.isLt; omega⟩))
      · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p1 _ p2 _ heq; exact Prod.ext (Fin.ext (congrArg (fun q => q.1.val) heq)) (Fin.ext (congrArg (fun q => q.2.val) heq))
      · intro q hq; exact ⟨(⟨q.1.val, by have := q.1.isLt; omega⟩, ⟨q.2.val, by have := q.2.isLt; omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, by apply Prod.ext <;> exact Fin.ext rfl⟩
    rw [hcard_eq]
    calc Erdos556EvenH1H3.bipEdges H' ≤ (m + 1 + (c - (m + 1))) * (m + 1 + (c - (m + 1))) / 2 - 1 := h
      _ = c * c / 2 - 1 := by rw [← hce]
  have hrem_bnd : Erdos556EvenH1H3.remEdges c r G' ≤ r * c + (r * r + 1) / 2 :=
    Erdos556EvenH1H3.bip_rem_ext_bound hm hc_ge r (by omega) G' hbipG'
      (fun hcM => hnoM (hembG' _ hcM)) (fun c' hc' hcc' => hnoLong c' hc' (hembG' _ hcc')) hC1' hC2'
  -- `bipEdges G = bipEdges G' <= bipEdges H + remEdges c r G'`!
  have hed_eq : (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
      Erdos556EvenH1H3.bipEdges H + Erdos556EvenH1H3.remEdges c r G' := by
    have hG'eq : (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
        (Finset.univ.filter fun p : Fin (c + r) × Fin (c + r) => G'.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
      have hfXsurj : Function.Surjective fX := by
        have h1 : Fintype.card (Fin (c + r)) = Fintype.card (Fin (2 * m)) := by simp [hcr]
        exact (Fintype.bijective_iff_injective_and_card fX).mpr ⟨hfXinj, h1⟩ |>.2
      have hfYsurj : Function.Surjective fY := by
        have h1 : Fintype.card (Fin (c + r)) = Fintype.card (Fin (2 * m)) := by simp [hcr]
        exact (Fintype.bijective_iff_injective_and_card fY).mpr ⟨hfYinj, h1⟩ |>.2
      symm
      apply Finset.card_bij (fun p _ => (fX p.1, fY p.2))
      · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p1 _ p2 _ heq; exact Prod.ext (hfXinj (congrArg Prod.fst heq)) (hfYinj (congrArg Prod.snd heq))
      · intro ⟨qx, qy⟩ hq
        obtain ⟨a, rfl⟩ := hfXsurj qx; obtain ⟨b, rfl⟩ := hfYsurj qy
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩
    rw [hG'eq]
    unfold Erdos556EvenH1H3.bipEdges Erdos556EvenH1H3.remEdges
    let Eall := Finset.univ.filter (fun p : Fin (c + r) × Fin (c + r) => G'.Adj (Sum.inl p.1) (Sum.inr p.2))
    let Ein := Eall.filter (fun p => p.1.val < c ∧ p.2.val < c)
    let Eout := Finset.univ.filter (fun p : Fin (c + r) × Fin (c + r) => G'.Adj (Sum.inl p.1) (Sum.inr p.2) ∧ (c ≤ p.1.val ∨ c ≤ p.2.val))
    have hsub : Eall ⊆ Ein ∪ Eout := by
      intro p hp; by_cases h : p.1.val < c ∧ p.2.val < c
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2, by omega⟩)
    have hEin : Ein.card ≤ (Finset.univ.filter fun p : Fin c × Fin c => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
      refine Finset.card_le_card_of_injOn (fun p =>
        if h : p.1.val < c ∧ p.2.val < c then (⟨p.1.val, h.1⟩, ⟨p.2.val, h.2⟩) else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
      · intro p hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
        simp only [dif_pos hp.2, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.mp hp.1).2
      · intro p1 hp1 p2 hp2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
        simp only [dif_pos hp1.2, dif_pos hp2.2, Prod.mk.injEq] at heq
        exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val heq.1)) (Fin.ext (by simpa using congrArg Fin.val heq.2))
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right hEin _))
  -- Final exact identity: `(c * c / 2 - 1) + (r * c + (r * r + 1) / 2) = 2 * m ^ 2 - 1`!
  have hfinal : (c * c / 2 - 1) + (r * c + (r * r + 1) / 2) ≤ 2 * m ^ 2 - 1 := by
    have hc6 : 6 ≤ c := by omega
    have hcsq : 1 ≤ c * c / 2 := by have : 36 ≤ c * c := Nat.mul_le_mul hc6 hc6; omega
    have htot : c * c + 2 * (r * c) + r * r = 4 * m ^ 2 := by
      have h1 : (c + r) * (c + r) = 2 * m * (2 * m) := by rw [hcr]
      have h2 : (c + r) * (c + r) = c * c + 2 * (r * c) + r * r := by ring
      have h3 : 2 * m * (2 * m) = 4 * m ^ 2 := by ring
      omega
    by_cases hpar : c % 2 = 0
    · have hrpar : r % 2 = 0 := by omega
      have h1 : 2 * (c * c / 2) = c * c := by
        obtain ⟨a, ha⟩ : ∃ a, c = 2 * a := ⟨c / 2, by omega⟩; rw [ha]
        have hmul : 2 * a * (2 * a) = 2 * (2 * a * a) := by ring
        rw [hmul]; omega
      have h2 : 2 * ((r * r + 1) / 2) = r * r := by
        obtain ⟨b, hb⟩ : ∃ b, r = 2 * b := ⟨r / 2, by omega⟩; rw [hb]
        have hmul : 2 * b * (2 * b) + 1 = 2 * (2 * b * b) + 1 := by ring
        rw [hmul]; omega
      omega
    · have hrpar : r % 2 = 1 := by omega
      have h1 : 2 * (c * c / 2) + 1 = c * c := by
        obtain ⟨a, ha⟩ : ∃ a, c = 2 * a + 1 := ⟨c / 2, by omega⟩; rw [ha]
        have hmul : (2 * a + 1) * (2 * a + 1) = 2 * (2 * a * a + 2 * a) + 1 := by ring
        rw [hmul]; omega
      have h2 : 2 * ((r * r + 1) / 2) = r * r + 1 := by
        obtain ⟨b, hb⟩ : ∃ b, r = 2 * b + 1 := ⟨r / 2, by omega⟩; rw [hb]
        have hmul : (2 * b + 1) * (2 * b + 1) + 1 = 2 * (2 * b * b + 2 * b + 1) := by ring
        rw [hmul]; omega
      omega
  omega
