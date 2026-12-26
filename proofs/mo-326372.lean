import OMAStatements.S_mo_326372
open OMA.S_mo_326372

/-!
An asymptotically discrete free ultrafilter exists in ZFC.

Finite blocks carry `2 ^ n` families of finite sets (one per player) such that members of all the families
always share a point, while each family still has, for every injective integer labelling, a member with labels
more than `n` apart that avoids a prescribed small set. Distinct injections become distinct players in all
late blocks, so the sets chosen for them generate a free filter, and any ultrafilter above it works. The finite
families come from polynomials of small degree over a prime field, whose values are independent on small sets.
-/

namespace AD

/-- Every injective labelling by integers and every small exceptional set have a member that avoids the
exceptional set and whose labels are more than `d` apart. -/
def Robust {K : Type} (d e : ℕ) (A : Set (Finset K)) : Prop :=
  ∀ f : K → ℤ, Function.Injective f → ∀ X : Finset K, X.card ≤ e →
    ∃ S ∈ A, Disjoint S X ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (d : ℤ) < |f x - f y|

def Lg (p : ℕ) : ℕ := Nat.log 2 p + 1

def Small (R : ℕ → ℕ) : Prop := ∀ C k : ℕ, ∃ p₀ : ℕ, ∀ p ≥ p₀, C * R p * (Lg p) ^ k ≤ p

def Q (d e M : ℕ) : Prop := ∀ E : ℕ, 1 ≤ E → ∃ D : ℕ, 1 ≤ D ∧ ∃ R : ℕ → ℕ, Small R ∧ (∀ p, 1 ≤ R p) ∧
  ∃ p₀ : ℕ, ∀ p ≥ p₀, p.Prime → ∃ Ls : Finset (Finset (Fin p)), Ls.card ≤ 2 ^ (R p) ∧
    (∀ L ∈ Ls, p ≤ D * L.card) ∧ ∃ A : Fin M → Set (Finset (Fin p)), (∀ i, Robust d e (A i)) ∧
      ∀ S : Fin M → Finset (Fin p), (∀ i, S i ∈ A i) →
        ∃ L ∈ Ls, E * (L.filter (fun x => ∃ i, x ∉ S i)).card ≤ L.card

/-- `m`-wise independence (upper bounds only), from polynomials of degree `< m`. (helper 1) -/
lemma family (p m : ℕ) [Fact p.Prime] : ∃ h : (Fin m → Fin p) → Fin p → Fin p,
    ∀ s : Finset (Fin p), s.card = m → ∀ V : Fin p → Finset (Fin p),
      (Finset.univ.filter (fun ω : Fin m → Fin p => ∀ x ∈ s, h ω x ∈ V x)).card ≤ ∏ x ∈ s, (V x).card := by
  classical
  let e : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv
  refine ⟨fun ω x => e.symm (∑ i : Fin m, (e x) ^ (i : ℕ) * e (ω i)), ?_⟩
  intro s hs V
  rw [← Finset.card_pi]
  refine Finset.card_le_card_of_injOn
    (fun ω => fun x _ => e.symm (∑ i : Fin m, (e x) ^ (i : ℕ) * e (ω i))) ?_ ?_
  · intro ω hω
    have hω' := (Finset.mem_filter.1 (Finset.mem_coe.1 hω)).2
    exact Finset.mem_coe.2 (Finset.mem_pi.2 hω')
  · intro ω _ ω' _ heq
    have h1 : ∀ x ∈ s, ∑ i : Fin m, (e x) ^ (i : ℕ) * e (ω i)
        = ∑ i : Fin m, (e x) ^ (i : ℕ) * e (ω' i) := by
      intro x hx
      exact e.symm.injective (congrFun (congrFun heq x) hx)
    have h2 : (fun i => e (ω i) - e (ω' i)) = 0 := by
      apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
        (f := fun j : Fin m => e (s.orderEmbOfFin hs j))
      · exact e.injective.comp (s.orderEmbOfFin hs).injective
      · intro j
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [h1 _ (s.orderEmbOfFin_mem hs j), sub_self]
    funext i
    exact e.injective (sub_eq_zero.1 (congrFun h2 i))

/-- Factorial moment tail bound. (helper 1) -/
lemma tail {Ω X : Type} [Fintype Ω] [DecidableEq X] (Y : Finset X) (A : Ω → Finset X) (k z c : ℕ)
    (hA : ∀ ω, A ω ⊆ Y)
    (hc : ∀ s ⊆ Y, s.card = k → (Finset.univ.filter (fun ω => s ⊆ A ω)).card ≤ c) :
    (Finset.univ.filter (fun ω => z ≤ (A ω).card)).card * (z + 1 - k) ^ k ≤ Y.card ^ k * c := by
  classical
  have h1 : (z + 1 - k) ^ k ≤ k.factorial * z.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial z k
  have h2 : k.factorial * Y.card.choose k ≤ Y.card ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have h3 : (Finset.univ.filter (fun ω => z ≤ (A ω).card)).card * z.choose k
      ≤ Y.card.choose k * c := by
    calc (Finset.univ.filter (fun ω => z ≤ (A ω).card)).card * z.choose k
        = ∑ ω ∈ Finset.univ.filter (fun ω => z ≤ (A ω).card), z.choose k := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => z ≤ (A ω).card),
            ((Y.powersetCard k).filter (fun s => s ⊆ A ω)).card := by
          apply Finset.sum_le_sum
          intro ω hω
          have hz : z ≤ (A ω).card := (Finset.mem_filter.1 hω).2
          calc z.choose k ≤ (A ω).card.choose k := Nat.choose_le_choose k hz
            _ = ((A ω).powersetCard k).card := (Finset.card_powersetCard _ _).symm
            _ ≤ _ := by
              apply Finset.card_le_card
              intro s hs
              rw [Finset.mem_powersetCard] at hs
              rw [Finset.mem_filter, Finset.mem_powersetCard]
              exact ⟨⟨hs.1.trans (hA ω), hs.2⟩, hs.1⟩
      _ ≤ ∑ ω, ((Y.powersetCard k).filter (fun s => s ⊆ A ω)).card :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = ∑ s ∈ Y.powersetCard k, (Finset.univ.filter (fun ω => s ⊆ A ω)).card := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
      _ ≤ ∑ s ∈ Y.powersetCard k, c := by
          apply Finset.sum_le_sum
          intro s hs
          rw [Finset.mem_powersetCard] at hs
          exact hc s hs.1 hs.2
      _ = Y.card.choose k * c := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  calc (Finset.univ.filter (fun ω => z ≤ (A ω).card)).card * (z + 1 - k) ^ k
      ≤ (Finset.univ.filter (fun ω => z ≤ (A ω).card)).card * (k.factorial * z.choose k) :=
        Nat.mul_le_mul_left _ h1
    _ = k.factorial * ((Finset.univ.filter (fun ω => z ≤ (A ω).card)).card * z.choose k) := by ring
    _ ≤ k.factorial * (Y.card.choose k * c) := Nat.mul_le_mul_left _ h3
    _ = (k.factorial * Y.card.choose k) * c := by ring
    _ ≤ Y.card ^ k * c := Nat.mul_le_mul_right _ h2

lemma h1_bern (a N : ℕ) : a ^ (N + 1) + (N + 1) * a ^ N ≤ (a + 1) ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    calc a ^ (N + 1 + 1) + (N + 1 + 1) * a ^ (N + 1)
        ≤ (a ^ (N + 1) + (N + 1) * a ^ N) * (a + 1) := by
          have : (a ^ (N + 1) + (N + 1) * a ^ N) * (a + 1)
              = a ^ (N + 1 + 1) + (N + 1 + 1) * a ^ (N + 1) + (N + 1) * a ^ N := by ring
          rw [this]
          exact Nat.le_add_right _ _
      _ ≤ (a + 1) ^ (N + 1) * (a + 1) := Nat.mul_le_mul_right _ ih
      _ = (a + 1) ^ (N + 1 + 1) := (pow_succ _ _).symm

lemma h1_double (a : ℕ) : 2 * a ^ (a + 4) ≤ (a + 1) ^ (a + 4) := by
  have h := h1_bern a (a + 3)
  have h2 : a ^ (a + 4) ≤ (a + 3 + 1) * a ^ (a + 3) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have e : a + 3 + 1 = a + 4 := rfl
  rw [e] at h h2
  omega

lemma h1_num (a R n l w v p b : ℕ) (ha : 1 ≤ a) (hl : 1 ≤ l) (hn : n = (a + 4) * (4 * R))
    (H : b * w ^ n ≤ l ^ n * v ^ n) (H1 : (a + 1) * l ≤ (a + 4) * w) (H2 : (a + 4) * v ≤ a * p) :
    b * 2 ^ (4 * R) ≤ p ^ n := by
  have hd : 2 ^ (4 * R) * a ^ n ≤ (a + 1) ^ n := by
    rw [hn, pow_mul a, pow_mul (a + 1), ← mul_pow]
    exact Nat.pow_le_pow_left (h1_double a) _
  have hpos : 0 < a ^ n * l ^ n := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc b * 2 ^ (4 * R) * (a ^ n * l ^ n) = b * l ^ n * (2 ^ (4 * R) * a ^ n) := by ring
    _ ≤ b * l ^ n * (a + 1) ^ n := Nat.mul_le_mul_left _ hd
    _ = b * ((a + 1) * l) ^ n := by rw [mul_pow]; ring
    _ ≤ b * ((a + 4) * w) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left H1 _)
    _ = (a + 4) ^ n * (b * w ^ n) := by rw [mul_pow]; ring
    _ ≤ (a + 4) ^ n * (l ^ n * v ^ n) := Nat.mul_le_mul_left _ H
    _ = l ^ n * ((a + 4) * v) ^ n := by rw [mul_pow]; ring
    _ ≤ l ^ n * (a * p) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left H2 _)
    _ = p ^ n * (a ^ n * l ^ n) := by rw [mul_pow]; ring

/-- few `ω` give a set `{x | h ω x ∈ U}` that is thin on `L`. (helper 1) -/
lemma lowdeg (p q R r : ℕ) (hq : 1 ≤ q) (hR : 1 ≤ R) (hr : r = 16 * q * R)
    (h : (Fin (2 * r) → Fin p) → Fin p → Fin p)
    (hh : ∀ s : Finset (Fin p), s.card = 2 * r → ∀ V : Fin p → Finset (Fin p),
      (Finset.univ.filter (fun ω : Fin (2 * r) → Fin p => ∀ x ∈ s, h ω x ∈ V x)).card ≤ ∏ x ∈ s, (V x).card)
    (U : Finset (Fin p)) (hU : p ≤ 2 * q * U.card) (L : Finset (Fin p)) (hL : 16 * q * r ≤ L.card) :
    (Finset.univ.filter (fun ω : Fin (2 * r) → Fin p =>
      4 * q * (L.filter (fun x => h ω x ∈ U)).card < L.card)).card * 2 ^ (4 * R) ≤ p ^ (2 * r) := by
  classical
  have hr1 : 1 ≤ r := by
    rw [hr]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hq) hR
  have hl : 1 ≤ L.card := le_trans (Nat.mul_pos (Nat.mul_pos (by norm_num) hq) hr1) hL
  obtain ⟨D, hD⟩ : ∃ D, D = L.card / (4 * q) := ⟨_, rfl⟩
  have hD1 : 4 * q * D ≤ L.card := by rw [hD]; exact Nat.mul_div_le _ _
  have hT := tail L (fun ω => L.filter (fun x => h ω x ∉ U)) (2 * r) (L.card - D)
    (Uᶜ.card ^ (2 * r)) (fun ω => Finset.filter_subset _ _) (by
      intro s _ hs
      refine le_trans (Finset.card_le_card ?_) (le_trans (hh s hs (fun _ => Uᶜ)) ?_)
      · intro ω hω
        have hω' := (Finset.mem_filter.1 hω).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx => ?_⟩
        exact Finset.mem_compl.2 (Finset.mem_filter.1 (hω' hx)).2
      · rw [Finset.prod_const, hs])
  have hB : (Finset.univ.filter (fun ω : Fin (2 * r) → Fin p =>
      4 * q * (L.filter (fun x => h ω x ∈ U)).card < L.card)).card
      ≤ (Finset.univ.filter (fun ω : Fin (2 * r) → Fin p =>
        L.card - D ≤ (L.filter (fun x => h ω x ∉ U)).card)).card := by
    apply Finset.card_le_card
    intro ω hω
    have hb := (Finset.mem_filter.1 hω).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hs : (L.filter (fun x => h ω x ∈ U)).card + (L.filter (fun x => h ω x ∉ U)).card = L.card :=
      Finset.card_filter_add_card_filter_not _
    have ha : (L.filter (fun x => h ω x ∈ U)).card ≤ D := by
      rw [hD, Nat.le_div_iff_mul_le (by omega), mul_comm]
      exact hb.le
    omega
  have hv : Uᶜ.card + U.card = p := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_univ U
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨a, ha⟩ : ∃ a, 8 * q = a + 4 := ⟨8 * q - 4, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, w = L.card - D + 1 - 2 * r := ⟨_, rfl⟩
  rw [← hw] at hT
  have hw2 : w + 2 * r + D = L.card + 1 := by
    have e1 : 4 * D ≤ 4 * q * D := Nat.mul_le_mul_right _ (by omega)
    have e2 : 16 * r ≤ 16 * q * r := Nat.mul_le_mul_right _ (by omega)
    omega
  refine h1_num a R (2 * r) L.card w Uᶜ.card p _ (by omega) hl ?_
    (le_trans (Nat.mul_le_mul_right _ hB) hT) ?_ ?_
  · rw [← ha, hr]; ring
  · rw [← ha]
    have e1 : 8 * q * (w + 2 * r + D) = 8 * q * (L.card + 1) := by rw [hw2]
    have e2 : (a + 4) * L.card = 8 * q * L.card := by rw [ha]
    nlinarith [e1, e2, hD1, hL]
  · have e1 : 8 * q * (Uᶜ.card + U.card) = 8 * q * p := by rw [hv]
    have e2 : (a + 4) * p = 8 * q * p := by rw [ha]
    rw [← ha]
    nlinarith [e1, e2, hU]

lemma h1_num2 (r q l y w T u p b : ℕ) (hl : 1 ≤ l) (hT : 1 ≤ T) (hy : y ≤ l)
    (H : b * w ^ r ≤ y ^ r * u ^ (2 * r)) (H1 : l ≤ T * w) (H2 : q * q = 2 * T) (H3 : q * u ≤ p) :
    b * 2 ^ r ≤ p ^ (2 * r) := by
  have h1 : b ≤ T ^ r * u ^ (2 * r) := by
    have hpos : 0 < l ^ r := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc b * l ^ r ≤ b * (T * w) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left H1 _)
      _ = T ^ r * (b * w ^ r) := by rw [mul_pow]; ring
      _ ≤ T ^ r * (y ^ r * u ^ (2 * r)) := Nat.mul_le_mul_left _ H
      _ ≤ T ^ r * (l ^ r * u ^ (2 * r)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy _))
      _ = T ^ r * u ^ (2 * r) * l ^ r := by ring
  have hpos : 0 < T ^ r := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc b * 2 ^ r * T ^ r = b * (q * q) ^ r := by rw [H2, mul_pow]; ring
    _ ≤ T ^ r * u ^ (2 * r) * (q * q) ^ r := Nat.mul_le_mul_right _ h1
    _ = (q * u) ^ (2 * r) * T ^ r := by rw [mul_pow, mul_pow, pow_mul q, pow_two, mul_pow]; ring
    _ ≤ p ^ (2 * r) * T ^ r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left H3 _)

/-- few `ω` have many conflicts of shift `j` and parity `c` on `L`. (lead) -/
lemma conflict (p q R r d E : ℕ) (hd : 1 ≤ d) (hE : 1 ≤ E) (hq : q = 128 * d * E) (hR : 1 ≤ R)
    (hr : r = 16 * q * R) (h : (Fin (2 * r) → Fin p) → Fin p → Fin p)
    (hh : ∀ s : Finset (Fin p), s.card = 2 * r → ∀ V : Fin p → Finset (Fin p),
      (Finset.univ.filter (fun ω : Fin (2 * r) → Fin p => ∀ x ∈ s, h ω x ∈ V x)).card ≤ ∏ x ∈ s, (V x).card)
    (U : Finset (Fin p)) (hU : q * U.card ≤ p) (L : Finset (Fin p)) (hL : 8 * q ^ 3 * R ≤ L.card)
    (f : Fin p → ℤ) (hf : Function.Injective f) (j : ℕ) (hj : 1 ≤ j) (c : ℤ) :
    (Finset.univ.filter (fun ω : Fin (2 * r) → Fin p => L.card < 32 * q * d * E *
      (L.filter (fun x => h ω x ∈ U ∧ (f x / (j : ℤ)) % 2 = c ∧ ∃ y, f y = f x + j ∧ h ω y ∈ U)).card)).card
        * 2 ^ r ≤ p ^ (2 * r) := by
  classical
  have hq1 : 1 ≤ q := by
    rw [hq]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hd) hE
  have hl : 1 ≤ L.card :=
    le_trans (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hq1 3)) hR) hL
  obtain ⟨W, hW⟩ : ∃ W, W = 32 * q * d * E := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by
    rw [hW]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hq1) hd) hE
  have hqW : q * q = 4 * W := by
    rw [hW]
    nth_rewrite 2 [hq]
    ring
  have hWr : 2 * W * r ≤ L.card := by
    have : 2 * W * r = 8 * q ^ 3 * R := by
      calc 2 * W * r = 8 * q * R * (4 * W) := by rw [hr]; ring
        _ = 8 * q ^ 3 * R := by rw [← hqW]; ring
    rw [this]
    exact hL
  have hg : ∀ x : Fin p, ∃ y : Fin p, (∃ y, f y = f x + j) → f y = f x + j := by
    intro x
    by_cases hx : ∃ y, f y = f x + j
    · obtain ⟨y, hy⟩ := hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun hx' => absurd hx' hx⟩
  choose g hg using hg
  obtain ⟨Y, hY⟩ : ∃ Y, Y = L.filter (fun x => (f x / (j : ℤ)) % 2 = c ∧ ∃ y, f y = f x + j) :=
    ⟨_, rfl⟩
  have hYL : Y ⊆ L := by rw [hY]; exact Finset.filter_subset _ _
  have hj0 : (j : ℤ) ≠ 0 := by
    have : j ≠ 0 := by omega
    exact_mod_cast this
  have hT := tail Y (fun ω => L.filter (fun x => h ω x ∈ U ∧ (f x / (j : ℤ)) % 2 = c ∧
      ∃ y, f y = f x + j ∧ h ω y ∈ U)) r (L.card / W + 1) (U.card ^ (2 * r)) (by
      intro ω x hx
      obtain ⟨hx1, _, hx3, y, hy, _⟩ := Finset.mem_filter.1 hx
      rw [hY]
      exact Finset.mem_filter.2 ⟨hx1, hx3, y, hy⟩) (by
      intro s hsY hs
      have hs1 : ∀ x ∈ s, (f x / (j : ℤ)) % 2 = c ∧ f (g x) = f x + j := by
        intro x hx
        have hx1 := hsY hx
        rw [hY] at hx1
        obtain ⟨_, hx2, hx3⟩ := Finset.mem_filter.1 hx1
        exact ⟨hx2, hg x hx3⟩
      have hdis : Disjoint s (s.image g) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨x', hx1, rfl⟩ := Finset.mem_image.1 hx'
        have e1 := (hs1 _ hx).1
        have e2 := hs1 _ hx1
        rw [e2.2] at e1
        have e3 : (f x' + (j : ℤ)) / (j : ℤ) = f x' / (j : ℤ) + 1 := by
          have := Int.add_mul_ediv_right (f x') 1 hj0
          rwa [one_mul] at this
        rw [e3] at e1
        have e4 := e2.1
        omega
      have hcard : (s ∪ s.image g).card = 2 * r := by
        rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn, hs]
        · ring
        · intro x hx x' hx' hxx
          have e1 := (hs1 x hx).2
          have e2 := (hs1 x' hx').2
          have e3 : f (g x) = f (g x') := congrArg f hxx
          apply hf
          linarith
      refine le_trans (Finset.card_le_card ?_) (le_trans (hh _ hcard (fun _ => U)) ?_)
      · intro ω hω
        have hω' := (Finset.mem_filter.1 hω).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx => ?_⟩
        rcases Finset.mem_union.1 hx with hx | hx
        · exact (Finset.mem_filter.1 (hω' hx)).2.1
        · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨_, _, _, y, hy, hyU⟩ := Finset.mem_filter.1 (hω' hx')
          have : g x' = y := hf ((hs1 x' hx').2.trans hy.symm)
          rw [this]
          exact hyU
      · rw [Finset.prod_const, hcard])
  obtain ⟨w, hw⟩ : ∃ w, w = L.card / W + 1 + 1 - r := ⟨_, rfl⟩
  rw [← hw] at hT
  have hw1 : L.card < W * (L.card / W + 1) := by
    have := Nat.lt_div_mul_add (a := L.card) (b := W) hW1
    rw [mul_add, mul_one, mul_comm]
    exact this
  refine h1_num2 r q L.card Y.card w (2 * W) U.card p _ hl (by omega) (Finset.card_le_card hYL)
    (le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)) hT) ?_ ?_ hU
  · intro ω hω
    have hb := (Finset.mem_filter.1 hω).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [← hW] at hb
    exact Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul hb)
  · have e1 : L.card / W + 1 + 1 ≤ w + r := by omega
    have e2 : 2 * W * (L.card / W + 1 + 1) ≤ 2 * W * (w + r) := Nat.mul_le_mul_left _ e1
    nlinarith [e2, hw1, hWr]
  · rw [hqW]; ring

/-- union bound -/
lemma h2_biUnion {Ω ι : Type} [DecidableEq Ω] (I : Finset ι) (B : ι → Finset Ω) (b N : ℕ)
    (h : ∀ i ∈ I, (B i).card * b ≤ N) : (I.biUnion B).card * b ≤ I.card * N := by
  calc (I.biUnion B).card * b ≤ (∑ i ∈ I, (B i).card) * b :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ i ∈ I, (B i).card * b := Finset.sum_mul _ _ _
    _ ≤ ∑ i ∈ I, N := Finset.sum_le_sum h
    _ = I.card * N := by simp

/-- no two members at distance `1..d` means separated -/
lemma h2_sep {K : Type} (T : Finset K) (f : K → ℤ) (hf : Function.Injective f) (d : ℕ)
    (hT : ∀ x ∈ T, ∀ y ∈ T, ∀ j : ℕ, 1 ≤ j → j ≤ d → f y ≠ f x + j) :
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (d : ℤ) < |f x - f y| := by
  intro x hx y hy hxy
  by_contra hcon
  rw [not_lt, abs_le] at hcon
  have hne : f x ≠ f y := fun h => hxy (hf h)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hT x hx y hy (f y - f x).toNat (by omega) (by omega) (by omega)
  · exact hT y hy x hx (f x - f y).toNat (by omega) (by omega) (by omega)

/-- the loss estimate -/
lemma h2_loss {K : Type} [DecidableEq K] (L H X S : Finset K) (d q E e : ℕ) (hd : 1 ≤ d)
    (hq : 0 < q) (C : ℕ → ℤ → Finset K)
    (hS : ∀ x ∈ L, x ∈ H → x ∉ S →
      x ∈ X ∨ ∃ j ∈ Finset.Icc 1 d, ∃ c ∈ ({0, 1} : Finset ℤ), x ∈ C j c)
    (hX : X.card ≤ e) (hL : 16 * q * E * e ≤ L.card) (hLH : L.card ≤ 4 * q * (L ∩ H).card)
    (hC : ∀ j ∈ Finset.Icc 1 d, ∀ c ∈ ({0, 1} : Finset ℤ),
      32 * q * d * E * (C j c).card ≤ L.card) :
    2 * E * ((L ∩ H) \ S).card ≤ (L ∩ H).card := by
  have hsub : (L ∩ H) \ S ⊆
      X ∪ (Finset.Icc 1 d ×ˢ ({0, 1} : Finset ℤ)).biUnion (fun jc => C jc.1 jc.2) := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_inter] at hx
    rw [Finset.mem_union]
    rcases hS x hx.1.1 hx.1.2 hx.2 with h | ⟨j, hj, c, hc, h⟩
    · exact Or.inl h
    · exact Or.inr (Finset.mem_biUnion.2 ⟨(j, c), Finset.mem_product.2 ⟨hj, hc⟩, h⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : ((Finset.Icc 1 d ×ˢ ({0, 1} : Finset ℤ)).biUnion (fun jc => C jc.1 jc.2)).card
      * (8 * d * E) ≤ (Finset.Icc 1 d ×ˢ ({0, 1} : Finset ℤ)).card * (L ∩ H).card := by
    apply h2_biUnion
    rintro ⟨j, c⟩ hjc
    rw [Finset.mem_product] at hjc
    have h3 := (hC j hjc.1 c hjc.2).trans hLH
    have h4 : 4 * q * ((C j c).card * (8 * d * E)) ≤ 4 * q * (L ∩ H).card := by
      calc 4 * q * ((C j c).card * (8 * d * E)) = 32 * q * d * E * (C j c).card := by ring
        _ ≤ _ := h3
    exact Nat.le_of_mul_le_mul_left h4 (by omega)
  have h4 : (Finset.Icc 1 d ×ˢ ({0, 1} : Finset ℤ)).card = d * 2 := by
    rw [Finset.card_product, Nat.card_Icc]
    rfl
  rw [h4] at h2
  generalize ((Finset.Icc 1 d ×ˢ ({0, 1} : Finset ℤ)).biUnion (fun jc => C jc.1 jc.2)).card = b
    at hcard h2
  generalize (L ∩ H).card = m at *
  have h1 : 4 * E * X.card ≤ m := by
    have h5 : 4 * q * (4 * E * X.card) ≤ 4 * q * m := by
      calc 4 * q * (4 * E * X.card) = 16 * q * E * X.card := by ring
        _ ≤ 16 * q * E * e := Nat.mul_le_mul_left _ hX
        _ ≤ _ := hL.trans hLH
    exact Nat.le_of_mul_le_mul_left h5 (by omega)
  have h5 : 4 * E * b ≤ m := by
    have h6 : 2 * d * (4 * E * b) ≤ 2 * d * m := by
      calc 2 * d * (4 * E * b) = b * (8 * d * E) := by ring
        _ ≤ d * 2 * m := h2
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h6 (by omega)
  have h6 := Nat.mul_le_mul_left (2 * E) hcard
  linarith

/-- the numbers in the union bound -/
lemma h2_count (d E q R r N b1 b2 : ℕ) (hd : 0 < d) (hE : 0 < E) (hq : q = 128 * d * E)
    (hR : 0 < R) (hr : r = 16 * q * R) (hN : 0 < N)
    (h1 : b1 * 2 ^ (4 * R) ≤ 2 ^ R * N) (h2 : b2 * 2 ^ r ≤ 2 ^ R * (d * 2) * N) :
    b1 + b2 < N := by
  have e1 : b1 * 8 ≤ N := by
    have h8 : 8 ≤ 2 ^ (3 * R) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ R * (b1 * 2 ^ (3 * R)) ≤ 2 ^ R * N := by
      calc 2 ^ R * (b1 * 2 ^ (3 * R)) = b1 * 2 ^ (4 * R) := by
            rw [show 4 * R = R + 3 * R by ring, pow_add]; ring
        _ ≤ _ := h1
    exact (Nat.mul_le_mul_left _ h8).trans (Nat.le_of_mul_le_mul_left h3 (by positivity))
  have e2 : b2 * 4 ≤ N := by
    have hr' : R + d + 3 ≤ r := by
      rw [hr, hq]
      have a1 : 0 < d * E := Nat.mul_pos hd hE
      have a2 : R ≤ d * E * R := Nat.le_mul_of_pos_left _ a1
      have a3 : d ≤ d * E * R := by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hE hR)
      have a4 : 16 * (128 * d * E) * R = 2048 * (d * E * R) := by ring
      omega
    have h4 : 2 ^ R * (d * 2) * 4 ≤ 2 ^ r := by
      have h5 : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
      calc 2 ^ R * (d * 2) * 4 ≤ 2 ^ R * (2 ^ d * 2) * 4 := by gcongr
        _ = 2 ^ (R + d + 3) := by rw [pow_add, pow_add]; ring
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hr'
    have h5 : 2 ^ R * (d * 2) * (b2 * 4) ≤ 2 ^ R * (d * 2) * N := by
      calc 2 ^ R * (d * 2) * (b2 * 4) = b2 * (2 ^ R * (d * 2) * 4) := by ring
        _ ≤ b2 * 2 ^ r := Nat.mul_le_mul_left _ h4
        _ ≤ _ := h2
    exact Nat.le_of_mul_le_mul_left h5 (by positivity)
  omega

/-- One new player at a fixed prime. (lead) -/
lemma core (p q R r d E e : ℕ) (hp : p.Prime) (hd : 1 ≤ d) (hE : 1 ≤ E) (hq : q = 128 * d * E) (hR : 1 ≤ R)
    (hr : r = 16 * q * R) (hqp : q ≤ p) (Ls : Finset (Finset (Fin p))) (hLs : Ls.card ≤ 2 ^ R)
    (hL1 : ∀ L ∈ Ls, 8 * q ^ 3 * R ≤ L.card) (hL2 : ∀ L ∈ Ls, 16 * q * E * e ≤ L.card) :
    ∃ Hs : Finset (Finset (Fin p)), Hs.card ≤ p ^ (2 * r) ∧
      (∀ H ∈ Hs, ∀ L ∈ Ls, L.card ≤ 4 * q * (L ∩ H).card) ∧
      ∀ f : Fin p → ℤ, Function.Injective f → ∀ X : Finset (Fin p), X.card ≤ e →
        ∃ H ∈ Hs, ∃ S : Finset (Fin p), Disjoint S X ∧
          (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (d : ℤ) < |f x - f y|) ∧
          ∀ L ∈ Ls, 2 * E * ((L ∩ H) \ S).card ≤ (L ∩ H).card := by
  have := Fact.mk hp
  obtain ⟨h, hh⟩ := family p (2 * r)
  have hq1 : 128 ≤ q := by
    have h0 : 0 < d * E := Nat.mul_pos hd hE
    rw [hq, mul_assoc]; omega
  have hqpos : 0 < q := by omega
  have hu1 : 1 ≤ p / q := (Nat.one_le_div_iff hqpos).2 hqp
  obtain ⟨U, -, hUc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin p)))
    (n := p / q) (by simpa using Nat.div_le_self p q)
  have hU1 : q * U.card ≤ p := by rw [hUc]; exact Nat.mul_div_le p q
  have hU2 : p ≤ 2 * q * U.card := by
    rw [hUc]
    have h1 := Nat.lt_mul_div_succ p hqpos
    have h2 := Nat.mul_le_mul_left q hu1
    linarith
  let Hf : (Fin (2 * r) → Fin p) → Finset (Fin p) :=
    fun ω => Finset.univ.filter (fun x => h ω x ∈ U)
  have hLH : ∀ (L : Finset (Fin p)) (ω : Fin (2 * r) → Fin p),
      L ∩ Hf ω = L.filter (fun x => h ω x ∈ U) := by
    intro L ω; ext x; simp [Hf]
  refine ⟨(Finset.univ.filter (fun ω => ∀ L ∈ Ls, L.card ≤ 4 * q * (L ∩ Hf ω).card)).image Hf,
    ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp
  · intro H hH L hL
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hH
    exact (Finset.mem_filter.1 hω).2 L hL
  · intro f hf X hX
    let B1 : Finset (Fin (2 * r) → Fin p) := Ls.biUnion (fun L => Finset.univ.filter
      (fun ω : Fin (2 * r) → Fin p => 4 * q * (L.filter (fun x => h ω x ∈ U)).card < L.card))
    let B2 : Finset (Fin (2 * r) → Fin p) :=
      (Ls ×ˢ (Finset.Icc 1 d ×ˢ ({0, 1} : Finset ℤ))).biUnion (fun i => Finset.univ.filter
        (fun ω : Fin (2 * r) → Fin p => i.1.card < 32 * q * d * E *
          (i.1.filter (fun x => h ω x ∈ U ∧ (f x / (i.2.1 : ℤ)) % 2 = i.2.2 ∧
            ∃ y, f y = f x + i.2.1 ∧ h ω y ∈ U)).card))
    have hb1 : B1.card * 2 ^ (4 * R) ≤ 2 ^ R * p ^ (2 * r) := by
      refine (h2_biUnion Ls _ _ (p ^ (2 * r)) ?_).trans (Nat.mul_le_mul_right _ hLs)
      intro L hL
      refine lowdeg p q R r hqpos hR hr h hh U hU2 L (le_trans ?_ (hL1 L hL))
      calc 16 * q * r = 2 * 128 * (q ^ 2 * R) := by rw [hr]; ring
        _ ≤ 8 * q * (q ^ 2 * R) := Nat.mul_le_mul_right _ (by omega)
        _ = 8 * q ^ 3 * R := by ring
    have hb2 : B2.card * 2 ^ r ≤ 2 ^ R * (d * 2) * p ^ (2 * r) := by
      have hI : (Ls ×ˢ (Finset.Icc 1 d ×ˢ ({0, 1} : Finset ℤ))).card ≤ 2 ^ R * (d * 2) := by
        rw [Finset.card_product, Finset.card_product, Nat.card_Icc]
        exact Nat.mul_le_mul_right _ hLs
      refine (h2_biUnion _ _ _ (p ^ (2 * r)) ?_).trans (Nat.mul_le_mul_right _ hI)
      rintro ⟨L, j, c⟩ hi
      rw [Finset.mem_product, Finset.mem_product] at hi
      exact conflict p q R r d E hd hE hq hR hr h hh U hU1 L (hL1 L hi.1) f hf j
        (Finset.mem_Icc.1 hi.2.1).1 c
    have hlt := h2_count d E q R r (p ^ (2 * r)) B1.card B2.card hd hE hq hR hr
      (pow_pos hp.pos _) hb1 hb2
    obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ B1 ∪ B2 := by
      by_contra hcon
      have hcon' : ∀ ω, ω ∈ B1 ∪ B2 := fun ω => by_contra fun h' => hcon ⟨ω, h'⟩
      have h3 : (Finset.univ : Finset (Fin (2 * r) → Fin p)).card ≤ (B1 ∪ B2).card :=
        Finset.card_le_card (fun ω _ => hcon' ω)
      have h4 := Finset.card_union_le B1 B2
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h3
      exact absurd (h3.trans h4) (not_le.2 hlt)
    rw [Finset.mem_union, not_or] at hω
    have hg : ∀ L ∈ Ls, L.card ≤ 4 * q * (L ∩ Hf ω).card := by
      intro L hL
      rw [hLH]
      by_contra hcon
      exact hω.1 (Finset.mem_biUnion.2
        ⟨L, hL, Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hcon⟩⟩)
    have hc : ∀ L ∈ Ls, ∀ j ∈ Finset.Icc 1 d, ∀ c ∈ ({0, 1} : Finset ℤ), 32 * q * d * E *
        (L.filter (fun x => h ω x ∈ U ∧ (f x / (j : ℤ)) % 2 = c ∧
          ∃ y, f y = f x + j ∧ h ω y ∈ U)).card ≤ L.card := by
      intro L hL j hj c hc
      by_contra hcon
      exact hω.2 (Finset.mem_biUnion.2 ⟨(L, j, c), Finset.mem_product.2
        ⟨hL, Finset.mem_product.2 ⟨hj, hc⟩⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hcon⟩⟩)
    obtain ⟨S, hSm⟩ : ∃ S : Finset (Fin p), ∀ x, x ∈ S ↔ (h ω x ∈ U ∧ x ∉ X ∧
        ∀ j ∈ Finset.Icc 1 d, ¬ ∃ y, f y = f x + (j : ℤ) ∧ h ω y ∈ U) :=
      ⟨(Set.toFinite {x | h ω x ∈ U ∧ x ∉ X ∧ ∀ j ∈ Finset.Icc 1 d,
        ¬ ∃ y, f y = f x + (j : ℤ) ∧ h ω y ∈ U}).toFinset, fun x => Set.Finite.mem_toFinset _⟩
    refine ⟨Hf ω, Finset.mem_image.2 ⟨ω, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩, rfl⟩,
      S, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx
      exact ((hSm x).1 hx).2.1
    · apply h2_sep S f hf d
      intro x hx y hy j hj1 hj2 hfy
      exact ((hSm x).1 hx).2.2 j (Finset.mem_Icc.2 ⟨hj1, hj2⟩)
        ⟨y, hfy, ((hSm y).1 hy).1⟩
    · intro L hL
      refine h2_loss L (Hf ω) X S d q E e hd hqpos _ ?_ hX (hL2 L hL) (hg L hL) (hc L hL)
      intro x hxL hxH hxS
      have hxU : h ω x ∈ U := (Finset.mem_filter.1 hxH).2
      by_cases hxX : x ∈ X
      · exact Or.inl hxX
      · right
        by_contra hcon
        apply hxS
        refine (hSm x).2 ⟨hxU, hxX, ?_⟩
        rintro j hj ⟨y, hy1, hy2⟩
        have hc' : (f x / (j : ℤ)) % 2 ∈ ({0, 1} : Finset ℤ) := by
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact Int.emod_two_eq_zero_or_one _
        exact hcon ⟨j, hj, _, hc', Finset.mem_filter.2 ⟨hxL, hxU, rfl, y, hy1, hy2⟩⟩

lemma h2_exp (C k : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, C * (n + 1) ^ k ≤ 2 ^ n := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (r := (2 : ℝ)) (by norm_num)
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * C + 1) by positivity))
  obtain ⟨n₀, hn⟩ := Filter.eventually_atTop.1 hev
  refine ⟨n₀, fun n hn' => ?_⟩
  have h1 := hn (n + 1) (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
  have h2 : (n + 1) ^ k * (2 * C + 1) < 1 * 2 ^ (n + 1) := by exact_mod_cast h1
  rw [pow_succ] at h2
  have h3 := Nat.zero_le ((n + 1) ^ k)
  linarith

/-- (helper 2) -/
lemma small_one : Small (fun _ => 1) := by
  intro C k
  obtain ⟨n₀, hn⟩ := h2_exp C k
  refine ⟨2 ^ n₀, fun p hp => ?_⟩
  have h0 : 0 < 2 ^ n₀ := by positivity
  have h1 : n₀ ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by norm_num) hp
  have h3 := Nat.pow_log_le_self 2 (show p ≠ 0 by omega)
  show C * 1 * (Nat.log 2 p + 1) ^ k ≤ p
  rw [mul_one]
  exact (hn _ h1).trans h3

/-- (helper 2) -/
lemma Q_zero (d e : ℕ) : Q d e 0 := by
  intro E hE
  refine ⟨1, le_rfl, fun _ => 1, small_one, fun _ => le_rfl, 0, fun p _ _ =>
    ⟨{Finset.univ}, by simp, ?_, fun i => i.elim0, fun i => i.elim0, ?_⟩⟩
  · intro L hL
    rw [Finset.mem_singleton] at hL
    subst hL
    simp
  · intro S _
    exact ⟨Finset.univ, Finset.mem_singleton_self _, by simp⟩

lemma h2_small (q : ℕ) (R : ℕ → ℕ) (hR : Small R) : Small (fun p => 33 * q * R p * Lg p) := by
  intro C k
  obtain ⟨p₀, h⟩ := hR (C * 33 * q) (k + 1)
  refine ⟨p₀, fun p hp => ?_⟩
  calc C * (33 * q * R p * Lg p) * Lg p ^ k = C * 33 * q * R p * Lg p ^ (k + 1) := by ring
    _ ≤ p := h p hp

lemma h2_card (p q R a b : ℕ) (hq : 0 < q) (ha : a ≤ 2 ^ R) (hb : b ≤ p ^ (2 * (16 * q * R))) :
    a * b ≤ 2 ^ (33 * q * R * Lg p) := by
  have h1 : p ≤ 2 ^ Lg p := (Nat.lt_pow_succ_log_self (by norm_num) p).le
  have h2 : b ≤ 2 ^ (Lg p * (2 * (16 * q * R))) := by
    rw [pow_mul]; exact hb.trans (Nat.pow_le_pow_left h1 _)
  have h3 : R ≤ q * Lg p * R :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos hq (Nat.succ_pos _))
  calc a * b ≤ 2 ^ R * 2 ^ (Lg p * (2 * (16 * q * R))) := Nat.mul_le_mul ha h2
    _ = 2 ^ (R + Lg p * (2 * (16 * q * R))) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by linarith)

lemma h2_merge {K : Type} [DecidableEq K] (M q E : ℕ) (hq : 0 < q) (L H : Finset K)
    (S : Fin (M + 1) → Finset K)
    (h1 : 8 * q * E * (L.filter (fun x => ∃ i : Fin M, x ∉ S i.succ)).card ≤ L.card)
    (h2 : L.card ≤ 4 * q * (L ∩ H).card)
    (h3 : 2 * E * ((L ∩ H) \ S 0).card ≤ (L ∩ H).card) :
    E * ((L ∩ H).filter (fun x => ∃ i, x ∉ S i)).card ≤ (L ∩ H).card := by
  have hsub : (L ∩ H).filter (fun x => ∃ i, x ∉ S i) ⊆
      L.filter (fun x => ∃ i : Fin M, x ∉ S i.succ) ∪ ((L ∩ H) \ S 0) := by
    intro x hx
    obtain ⟨hxLH, i, hi⟩ := Finset.mem_filter.1 hx
    rw [Finset.mem_union]
    revert hi
    refine Fin.cases ?_ ?_ i
    · intro hi
      exact Or.inr (Finset.mem_sdiff.2 ⟨hxLH, hi⟩)
    · intro i hi
      exact Or.inl (Finset.mem_filter.2 ⟨(Finset.mem_inter.1 hxLH).1, i, hi⟩)
  have h4 := Nat.mul_le_mul_left E ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  have h5 : 2 * E * (L.filter (fun x => ∃ i : Fin M, x ∉ S i.succ)).card ≤ (L ∩ H).card := by
    refine Nat.le_of_mul_le_mul_left (c := 4 * q) ?_ (by omega)
    refine le_trans (le_of_eq ?_) (h1.trans h2)
    ring
  linarith

/-- (helper 2) -/
lemma Q_succ (d e M : ℕ) (hd : 1 ≤ d) (hQ : Q d e M) : Q d e (M + 1) := by
  intro E hE
  obtain ⟨q, hq⟩ : ∃ q, q = 128 * d * E := ⟨_, rfl⟩
  have hq1 : 0 < q := by
    rw [hq]; exact Nat.mul_pos (by omega) hE
  obtain ⟨D, hD, R, hRs, hR1, p₀, hp₀⟩ := hQ (8 * q * E) (Nat.mul_pos (by omega) hE)
  obtain ⟨p₁, hp₁⟩ := hRs (D * (8 * q ^ 3)) 0
  refine ⟨4 * q * D, Nat.mul_pos (by omega) hD, fun p => 33 * q * R p * Lg p, h2_small q R hRs,
    fun p => Nat.mul_pos (Nat.mul_pos (by omega) (hR1 p)) (Nat.succ_pos _),
    max (max p₀ p₁) (max q (D * (16 * q * E * e))), ?_⟩
  intro p hp hpp
  have hpa : p₀ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp
  have hpb : p₁ ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp
  have hpc : q ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp
  have hpd : D * (16 * q * E * e) ≤ p :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp
  obtain ⟨Ls, hLs, hLD, A, hA, hcross⟩ := hp₀ p hpa hpp
  have hR2 := hp₁ p hpb
  rw [pow_zero, mul_one] at hR2
  have hL1 : ∀ L ∈ Ls, 8 * q ^ 3 * R p ≤ L.card := by
    intro L hL
    refine Nat.le_of_mul_le_mul_left (c := D) ?_ hD
    calc D * (8 * q ^ 3 * R p) = D * (8 * q ^ 3) * R p := by ring
      _ ≤ p := hR2
      _ ≤ _ := hLD L hL
  have hL2 : ∀ L ∈ Ls, 16 * q * E * e ≤ L.card := fun L hL =>
    Nat.le_of_mul_le_mul_left (c := D) (hpd.trans (hLD L hL)) hD
  obtain ⟨Hs, hHs, hHL, hrob⟩ := core p q (R p) (16 * q * R p) d E e hpp hd hE hq (hR1 p) rfl hpc
    Ls hLs hL1 hL2
  obtain ⟨Anew, hAr, hAn⟩ : ∃ Anew : Set (Finset (Fin p)), Robust d e Anew ∧
      ∀ S ∈ Anew, ∃ H ∈ Hs, ∀ L ∈ Ls, 2 * E * ((L ∩ H) \ S).card ≤ (L ∩ H).card := by
    refine ⟨{S | ∃ H ∈ Hs, ∀ L ∈ Ls, 2 * E * ((L ∩ H) \ S).card ≤ (L ∩ H).card}, ?_,
      fun S hS => hS⟩
    intro f hf X hX
    obtain ⟨H, hH, S, hSX, hsep, hS⟩ := hrob f hf X hX
    exact ⟨S, ⟨H, hH, hS⟩, hSX, hsep⟩
  refine ⟨(Ls ×ˢ Hs).image (fun LH => LH.1 ∩ LH.2), ?_, ?_, Fin.cons Anew A, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact h2_card p q (R p) _ _ hq1 hLs hHs
  · intro L' hL'
    obtain ⟨⟨L, H⟩, hLH, rfl⟩ := Finset.mem_image.1 hL'
    rw [Finset.mem_product] at hLH
    calc p ≤ D * L.card := hLD L hLH.1
      _ ≤ D * (4 * q * (L ∩ H).card) := Nat.mul_le_mul_left _ (hHL H hLH.2 L hLH.1)
      _ = _ := by ring
  · intro i
    refine Fin.cases ?_ ?_ i
    · exact hAr
    · intro i
      exact hA i
  · intro S hS
    obtain ⟨H, hH, hS0⟩ := hAn (S 0) (hS 0)
    obtain ⟨L, hL, hlost⟩ := hcross (fun i => S i.succ) (fun i => hS i.succ)
    exact ⟨L ∩ H, Finset.mem_image.2 ⟨(L, H), Finset.mem_product.2 ⟨hL, hH⟩, rfl⟩,
      h2_merge M q E hq1 L H S hlost (hHL H hH L hL) (hS0 L hL)⟩

/-- (helper 2) -/
lemma finite_lemma (M d e : ℕ) : ∃ (N : ℕ) (A : Fin M → Set (Finset (Fin N))),
    (∀ i, Robust d e (A i)) ∧
      ∀ S : Fin M → Finset (Fin N), (∀ i, S i ∈ A i) → ∃ x, ∀ i, x ∈ S i := by
  have hQ : ∀ M, Q (d + 1) e M := by
    intro M
    induction M with
    | zero => exact Q_zero _ _
    | succ n ih => exact Q_succ _ _ _ (by omega) ih
  obtain ⟨D, hD, R, -, -, p₀, hp₀⟩ := hQ M 2 (by norm_num)
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes p₀
  obtain ⟨Ls, -, hLD, A, hA, hcross⟩ := hp₀ p hp hpp
  refine ⟨p, A, fun i f hf X hX => ?_, fun S hS => ?_⟩
  · obtain ⟨S, hS, hSX, hsep⟩ := hA i f hf X hX
    refine ⟨S, hS, hSX, fun x hx y hy hxy => ?_⟩
    have h1 := hsep x hx y hy hxy
    push_cast at h1
    linarith
  · obtain ⟨L, hL, hlost⟩ := hcross S hS
    have h1 := hLD L hL
    have hpos := hpp.pos
    have hLpos : 0 < L.card := by
      rcases Nat.eq_zero_or_pos L.card with h | h
      · rw [h, mul_zero] at h1
        omega
      · exact h
    by_contra hcon
    have hcon' : ∀ x, ∃ i, x ∉ S i := by
      intro x
      by_contra hx
      exact hcon ⟨x, fun i => by_contra fun hi => hx ⟨i, hi⟩⟩
    rw [Finset.filter_true_of_mem (fun x _ => hcon' x)] at hlost
    omega

/-- The blocks: sizes `b n` and families indexed by the first `n` bits. -/
lemma h3_seq
    (hfin : ∀ M d e : ℕ, ∃ (N : ℕ) (A : Fin M → Set (Finset (Fin N))), (∀ i, Robust d e (A i)) ∧
      ∀ S : Fin M → Finset (Fin N), (∀ i, S i ∈ A i) → ∃ x, ∀ i, x ∈ S i) :
    ∃ (b : ℕ → ℕ) (F : ∀ n, (Fin n → Bool) → Set (Finset (Fin (b n)))),
      (∀ n i, Robust n ((2 * n + 1) * ∑ m ∈ Finset.range n, b m) (F n i)) ∧
      ∀ n, ∀ S : (Fin n → Bool) → Finset (Fin (b n)), (∀ i, S i ∈ F n i) → ∃ x, ∀ i, x ∈ S i := by
  have step : ∀ n e : ℕ, ∃ (N : ℕ) (A : (Fin n → Bool) → Set (Finset (Fin N))),
      (∀ i, Robust n e (A i)) ∧
      ∀ S : (Fin n → Bool) → Finset (Fin N), (∀ i, S i ∈ A i) → ∃ x, ∀ i, x ∈ S i := by
    intro n e
    obtain ⟨N, A, h1, h2⟩ := hfin (2 ^ n) n e
    let φ : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)
    refine ⟨N, fun i => A (φ i), fun i => h1 _, fun S hS => ?_⟩
    obtain ⟨x, hx⟩ := h2 (fun j => S (φ.symm j)) (fun j => by simpa using hS (φ.symm j))
    exact ⟨x, fun i => by simpa using hx (φ i)⟩
  choose N A h1 h2 using step
  let t : ℕ → ℕ := fun n => Nat.rec 0 (fun n tn => tn + N n ((2 * n + 1) * tn)) n
  have ht : ∀ n, ∑ m ∈ Finset.range n, N m ((2 * m + 1) * t m) = t n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, ih]
  refine ⟨fun n => N n ((2 * n + 1) * t n), fun n => A n _, fun n i => ?_, fun n => h2 n _⟩
  show Robust n ((2 * n + 1) * ∑ m ∈ Finset.range n, N m ((2 * m + 1) * t m)) _
  rw [ht n]
  exact h1 n _ i

/-- The choice in block `n` for one labelling. -/
lemma h3_select (b : ℕ → ℕ) (n : ℕ) (F : Set (Finset (Fin (b n))))
    (h : Robust n ((2 * n + 1) * ∑ m ∈ Finset.range n, b m) F)
    (g : (Σ n, Fin (b n)) → ℤ) (hg : Function.Injective g) :
    ∃ S ∈ F, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (n : ℤ) < |g ⟨n, x⟩ - g ⟨n, y⟩|) ∧
      ∀ x ∈ S, ∀ m < n, ∀ y : Fin (b m), (n : ℤ) < |g ⟨n, x⟩ - g ⟨m, y⟩| := by
  classical
  have hG : Function.Injective (fun x : Fin (b n) => g ⟨n, x⟩) := by
    intro x y hxy
    simpa using hg hxy
  let X : Finset (Fin (b n)) :=
    Finset.univ.filter (fun x => ∃ m < n, ∃ y : Fin (b m), |g ⟨n, x⟩ - g ⟨m, y⟩| ≤ (n : ℤ))
  let P : Finset (Σ n, Fin (b n)) := (Finset.range n).sigma (fun m => (Finset.univ : Finset (Fin (b m))))
  have hP : P.card = ∑ m ∈ Finset.range n, b m := by simp [P]
  have hX : X.card ≤ (2 * n + 1) * ∑ m ∈ Finset.range n, b m := by
    calc X.card = (X.image (fun x : Fin (b n) => g ⟨n, x⟩)).card :=
          (Finset.card_image_of_injective _ hG).symm
      _ ≤ ((P ×ˢ Finset.Icc (-(n : ℤ)) n).image (fun q => g q.1 + q.2)).card := by
          apply Finset.card_le_card
          intro z hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
          obtain ⟨m, hm, y, hy⟩ := (Finset.mem_filter.1 hx).2
          refine Finset.mem_image.2 ⟨(⟨m, y⟩, g ⟨n, x⟩ - g ⟨m, y⟩), ?_, by simp⟩
          refine Finset.mem_product.2 ⟨?_, Finset.mem_Icc.2 (abs_le.1 hy)⟩
          exact Finset.mem_sigma.2 ⟨Finset.mem_range.2 hm, Finset.mem_univ _⟩
      _ ≤ (P ×ˢ Finset.Icc (-(n : ℤ)) n).card := Finset.card_image_le
      _ = (2 * n + 1) * ∑ m ∈ Finset.range n, b m := by
          rw [Finset.card_product, Int.card_Icc, hP, mul_comm]
          congr 1
          omega
  obtain ⟨S, hS, hd, hs⟩ := h _ hG X hX
  refine ⟨S, hS, hs, fun x hx m hm y => ?_⟩
  by_contra hcon
  exact Finset.disjoint_left.1 hd hx
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, m, hm, y, not_lt.1 hcon⟩)

/-- An injective code of integer sequences by bit sequences. -/
lemma h3_code : ∃ c : (ℕ → ℤ) → (ℕ → Bool), Function.Injective c := by
  refine ⟨fun f k => decide (Equiv.intEquivNat (f k.unpair.1) = k.unpair.2), fun f g hfg => ?_⟩
  funext n
  have h := congrFun hfg (Nat.pair n (Equiv.intEquivNat (f n)))
  simp only [Nat.unpair_pair, decide_true] at h
  exact (Equiv.intEquivNat.injective (of_decide_eq_true h.symm)).symm

/-- Finitely many bit sequences are told apart by a long enough prefix. -/
lemma h3_prefix {I : Type} (c : I → ℕ → Bool) (hc : Function.Injective c) (T : Finset I) (n : ℕ) :
    ∃ n' ≥ n, ∀ f ∈ T, ∀ g ∈ T, (∀ i : Fin n', c f i = c g i) → f = g := by
  have hm : ∀ f g : I, ∃ m, f ≠ g → ∃ i < m, c f i ≠ c g i := by
    intro f g
    by_cases h : f = g
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 (hc.ne h)
      exact ⟨i + 1, fun _ => ⟨i, Nat.lt_succ_self i, hi⟩⟩
  choose m hm using hm
  refine ⟨max n ((T ×ˢ T).sup (fun p => m p.1 p.2)), le_max_left _ _, fun f hf g hg h => ?_⟩
  by_contra hne
  obtain ⟨i, hi, hi'⟩ := hm f g hne
  have h1 : m f g ≤ (T ×ˢ T).sup (fun p => m p.1 p.2) :=
    Finset.le_sup (f := fun p : I × I => m p.1 p.2) (Finset.mem_product.2 ⟨hf, hg⟩ : (f, g) ∈ T ×ˢ T)
  exact hi' (h ⟨i, lt_of_lt_of_le hi (h1.trans (le_max_right _ _))⟩)

/-- (helper 3) -/
theorem assembly
    (hfin : ∀ M d e : ℕ, ∃ (N : ℕ) (A : Fin M → Set (Finset (Fin N))), (∀ i, Robust d e (A i)) ∧
      ∀ S : Fin M → Finset (Fin N), (∀ i, S i ∈ A i) → ∃ x, ∀ i, x ∈ S i) :
    ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧ IsAsymptoticallyDiscreteUltrafilter 𝒰 := by
  classical
  obtain ⟨b, F, hR, hC⟩ := h3_seq hfin
  obtain ⟨c, hc⟩ := h3_code
  -- every family has a member, every block has a point
  have hmem : ∀ n i, ∃ S, S ∈ F n i := by
    intro n i
    obtain ⟨S, hS, -⟩ := hR n i (fun x => ((x : ℕ) : ℤ))
      (fun x y hxy => Fin.ext (Int.ofNat.inj hxy)) ∅ (by simp)
    exact ⟨S, hS⟩
  have hpt : ∀ n, Nonempty (Fin (b n)) := by
    intro n
    choose S hS using hmem n
    obtain ⟨x, -⟩ := hC n S hS
    exact ⟨x⟩
  have : Infinite (Σ n, Fin (b n)) :=
    Infinite.of_injective (fun n => (⟨n, (hpt n).some⟩ : Σ n, Fin (b n)))
      (fun n m h => congrArg Sigma.fst h)
  obtain ⟨ψ⟩ : Nonempty ((Σ n, Fin (b n)) ≃ ℕ) := nonempty_equiv_of_countable
  -- the choices
  have hsel := fun (f : {f : ℕ → ℤ // Function.Injective f}) (n : ℕ) =>
    h3_select b n (F n (fun i => c f.1 i)) (hR n _) (fun w => f.1 (ψ w)) (f.2.comp ψ.injective)
  choose S hSF hSa hSb using hsel
  -- the finite intersection property
  have hfip : ∀ p : Finset {f : ℕ → ℤ // Function.Injective f} × ℕ,
      ∃ w : Σ n, Fin (b n), p.2 ≤ w.1 ∧ ∀ f ∈ p.1, w.2 ∈ S f w.1 := by
    rintro ⟨T, n⟩
    obtain ⟨n', hn', hT⟩ := h3_prefix (fun f : {f : ℕ → ℤ // Function.Injective f} => c f.1)
      (hc.comp Subtype.val_injective) T n
    have hs : ∀ i : Fin n' → Bool, ∃ s ∈ F n' i, ∀ f ∈ T, (fun j : Fin n' => c f.1 j) = i → s = S f n' := by
      intro i
      by_cases h : ∃ f ∈ T, (fun j : Fin n' => c f.1 j) = i
      · obtain ⟨f, hf, rfl⟩ := h
        refine ⟨S f n', hSF f n', fun g hg hgf => ?_⟩
        rw [hT g hg f hf (fun j => congrFun hgf j)]
      · obtain ⟨s, hs⟩ := hmem n' i
        exact ⟨s, hs, fun f hf hfi => absurd ⟨f, hf, hfi⟩ h⟩
    choose s hsF hsS using hs
    obtain ⟨x, hx⟩ := hC n' s hsF
    refine ⟨⟨n', x⟩, hn', fun f hf => ?_⟩
    have := hx (fun j => c f.1 j)
    rwa [hsS _ f hf rfl] at this
  choose w hw1 hw2 using hfip
  -- the ultrafilter
  let l : Filter ℕ := Filter.map (fun p => ψ (w p)) Filter.atTop
  have hle : ((Ultrafilter.of l : Ultrafilter ℕ) : Filter ℕ) ≤ l := Ultrafilter.of_le l
  refine ⟨Ultrafilter.of l, hle.trans ?_, fun f hf => ?_⟩
  · rw [Filter.le_cofinite_iff_compl_singleton_mem]
    intro k
    refine Filter.mem_map.2 (Filter.mem_atTop_sets.2 ⟨(∅, (ψ.symm k).1 + 1), fun p hp => ?_⟩)
    have h1 : (ψ.symm k).1 + 1 ≤ (w p).1 := le_trans hp.2 (hw1 p)
    intro hk
    have hk' : ψ (w p) = k := hk
    rw [← hk', Equiv.symm_apply_apply] at h1
    omega
  · refine ⟨{k | (ψ.symm k).2 ∈ S ⟨f, hf⟩ (ψ.symm k).1}, hle ?_, fun r => ?_⟩
    · refine Filter.mem_map.2 (Filter.mem_atTop_sets.2 ⟨({⟨f, hf⟩}, 0), fun p hp => ?_⟩)
      have h1 := hw2 p ⟨f, hf⟩ (hp.1 (Finset.mem_singleton_self _))
      show (ψ.symm (ψ (w p))).2 ∈ S ⟨f, hf⟩ (ψ.symm (ψ (w p))).1
      rw [Equiv.symm_apply_apply]
      exact h1
    · have key : ∀ u v : Σ n, Fin (b n), u.2 ∈ S ⟨f, hf⟩ u.1 → v.2 ∈ S ⟨f, hf⟩ v.1 → r ≤ u.1 → r ≤ v.1 →
          f (ψ u) ≠ f (ψ v) → (r : ℤ) ≤ |f (ψ u) - f (ψ v)| := by
        rintro ⟨n, x⟩ ⟨m, y⟩ hu hv hn hm hne
        have hn' : (r : ℤ) ≤ n := by exact_mod_cast hn
        have hm' : (r : ℤ) ≤ m := by exact_mod_cast hm
        rcases lt_trichotomy n m with h | h | h
        · rw [abs_sub_comm]
          exact hm'.trans (hSb ⟨f, hf⟩ m y hv n h x).le
        · subst h
          refine hn'.trans (hSa ⟨f, hf⟩ n x hu y hv ?_).le
          rintro rfl
          exact hne rfl
        · exact hn'.trans (hSb ⟨f, hf⟩ n x hu m h y).le
      refine ⟨(fun u => f (ψ u)) '' (((Finset.range r).sigma
        (fun m => (Finset.univ : Finset (Fin (b m)))) : Finset (Σ n, Fin (b n))) : Set (Σ n, Fin (b n))),
        (Finset.finite_toSet _).image _, ?_⟩
      have hout : ∀ k, f k ∉ (fun u => f (ψ u)) '' (((Finset.range r).sigma
          (fun m => (Finset.univ : Finset (Fin (b m)))) : Finset (Σ n, Fin (b n))) : Set (Σ n, Fin (b n))) →
          r ≤ (ψ.symm k).1 := by
        intro k hk
        by_contra h
        exact hk ⟨ψ.symm k, Finset.mem_coe.2 (Finset.mem_sigma.2
          ⟨Finset.mem_range.2 (not_le.1 h), Finset.mem_univ _⟩), by simp⟩
      rintro _ ⟨⟨k, hk, rfl⟩, hkB⟩ _ ⟨⟨k', hk', rfl⟩, hkB'⟩ hne
      have := key (ψ.symm k) (ψ.symm k') hk hk' (hout k hkB) (hout k' hkB')
      simp only [Equiv.apply_symm_apply] at this
      exact this hne

end AD

theorem OMA.solution : type_of% @OMA.S_mo_326372.main :=
  AD.assembly AD.finite_lemma
