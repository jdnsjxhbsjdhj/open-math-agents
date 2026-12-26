import FormalConjectures.ErdosProblems.«835»

-- Reduction Erdos835.johnson_chromaticNumber.R3 of Erdős Problem 835 — johnson chromaticNumber
-- Credit: @lee-pedri
-- Proves k + 2 <= J(2 * k, k).chromaticNumber for all odd k >= 3 directly via a
-- fixed-point-free involution on the (k + 2)-element complement of a (k - 2)-subset,
-- and splits the remaining even k >= 4 into three regimes:
--   H1: small even cases 4 <= k <= 8
--   H2: composite-shifted even cases k >= 10 with ¬ (k + 1).Prime
--   H3: prime-shifted even cases k >= 10 with (k + 1).Prime

namespace OMA.R_Erdos835_johnson_chromaticNumber_R3

open Finset SimpleGraph

/-- Small even cases (4 <= k <= 8). -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 8 → Even k → k + 2 ≤ J(2 * k, k).chromaticNumber

/-- Composite-shifted even cases (k >= 10 with k + 1 composite). -/
def H2 : Prop :=
  ∀ k : ℕ, 10 ≤ k → Even k → ¬ (k + 1).Prime → k + 2 ≤ J(2 * k, k).chromaticNumber

/-- Prime-shifted even cases (k >= 10 with k + 1 prime). -/
def H3 : Prop :=
  ∀ k : ℕ, 10 ≤ k → Even k → (k + 1).Prime → k + 2 ≤ J(2 * k, k).chromaticNumber

lemma odd_card_no_fpf_involution {α : Type*} [LinearOrder α] (U : Finset α)
    (hodd : Odd U.card) (f : α → α) (hfU : ∀ x ∈ U, f x ∈ U)
    (hfne : ∀ x ∈ U, f x ≠ x) (hfinv : ∀ x ∈ U, f (f x) = x) : False := by
  let P := U.filter fun x => x < f x
  let Q := U.filter fun x => f x < x
  have hPQ_disj : Disjoint P Q := disjoint_filter.2 fun x _ h1 h2 => lt_asymm h1 h2
  have hPQ_union : P ∪ Q = U := by
    ext x
    simp only [P, Q, mem_union, mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases lt_trichotomy x (f x) with h | h | h
      · exact Or.inl ⟨hx, h⟩
      · exact absurd h.symm (hfne x hx)
      · exact Or.inr ⟨hx, h⟩
  have hcard_eq : P.card = Q.card := by
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxU, hxlt⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨hfU x hxU, ?_⟩
      rwa [hfinv x hxU]
    · intro x₁ hx₁ x₂ hx₂ h
      have hx₁U := (mem_filter.1 hx₁).1
      have hx₂U := (mem_filter.1 hx₂).1
      calc x₁ = f (f x₁) := (hfinv x₁ hx₁U).symm
        _ = f (f x₂) := by rw [h]
        _ = x₂ := hfinv x₂ hx₂U
    · intro y hy
      obtain ⟨hyU, hylt⟩ := mem_filter.1 hy
      refine ⟨f y, mem_filter.2 ⟨hfU y hyU, ?_⟩, hfinv y hyU⟩
      rwa [hfinv y hyU]
  have hUcard : U.card = P.card + Q.card := by
    rw [← hPQ_union, card_union_of_disjoint hPQ_disj]
  rw [hcard_eq] at hUcard
  rcases hodd with ⟨m, hm⟩
  omega

lemma johnson_odd_ge {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    ((k + 2 : ℕ) : ℕ∞) ≤ J(2 * k, k).chromaticNumber := by
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  intro m hm
  by_contra hlt
  have hm_le : m ≤ k + 1 := by omega
  obtain ⟨c⟩ := hm.mono hm_le
  have hex_unique : ∀ S : Finset (Fin (2 * k)), S.card = k - 1 →
      ∃! x : Fin (2 * k), x ∉ S ∧
        ∃ hcard : (insert x S).card = k, c ⟨insert x S, hcard⟩ = 0 := by
    intro S hS
    let R : Finset (Fin (2 * k)) := univ \ S
    have hRcard : R.card = k + 1 := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hS]
      omega
    let g : R → Fin (k + 1) := fun x =>
      c ⟨insert x.1 S, by
        have hxS : x.1 ∉ S := (mem_sdiff.1 x.2).2
        rw [card_insert_of_notMem hxS, hS]
        omega⟩
    have hg_inj : Function.Injective g := by
      intro x y hxy
      by_contra hne
      have hxS : x.1 ∉ S := (mem_sdiff.1 x.2).2
      have hyS : y.1 ∉ S := (mem_sdiff.1 y.2).2
      have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
      have hadj : J(2 * k, k).Adj
          ⟨insert x.1 S, by rw [card_insert_of_notMem hxS, hS]; omega⟩
          ⟨insert y.1 S, by rw [card_insert_of_notMem hyS, hS]; omega⟩ := by
        rw [SimpleGraph.johnson_adj]
        have hinter : insert x.1 S ∩ insert y.1 S = S := by
          ext z
          simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨hx1 | hz, hy1 | hz'⟩
            · exact absurd (hx1.symm.trans hy1) hne'
            · exact hz'
            · exact hz
            · exact hz
          · intro hz
            exact ⟨Or.inr hz, Or.inr hz⟩
        rw [hinter, hS]
        omega
      exact c.valid hadj hxy
    have hg_bij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).2 ⟨hg_inj, by simp [hRcard]⟩
    obtain ⟨x, hx⟩ := hg_bij.2 0
    have hxS : x.1 ∉ S := (mem_sdiff.1 x.2).2
    have hxcard : (insert x.1 S).card = k := by
      rw [card_insert_of_notMem hxS, hS]
      omega
    refine ⟨x.1, ⟨hxS, hxcard, hx⟩, ?_⟩
    rintro y ⟨hyS, hycard, hyc⟩
    have hyR : y ∈ R := mem_sdiff.2 ⟨mem_univ y, hyS⟩
    have hxy : g ⟨y, hyR⟩ = g x := by
      calc g ⟨y, hyR⟩ = c ⟨insert y S, _⟩ := rfl
        _ = 0 := hyc
        _ = g x := hx.symm
    exact congrArg Subtype.val (hg_inj hxy)
  let T : Finset (Fin (2 * k)) := univ.filter fun i : Fin (2 * k) => i.1 < k - 2
  have hTcard : T.card = k - 2 := by
    have hsub : T = (Finset.range (k - 2)).attach.image
        (fun i => ⟨i.1, by have := Finset.mem_range.1 i.2; omega⟩) := by
      ext x
      simp only [T, mem_filter, mem_univ, true_and, mem_image, mem_attach, Finset.mem_range,
        Subtype.exists]
      constructor
      · intro hx
        exact ⟨x.1, hx, Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha
    rw [hsub, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      card_attach, card_range]
  let U : Finset (Fin (2 * k)) := univ \ T
  have hUcard : U.card = k + 2 := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hTcard]
    omega
  have hUodd : Odd U.card := by
    rw [hUcard]
    exact hodd.add_even (by decide)
  classical
  let f : Fin (2 * k) → Fin (2 * k) := fun x =>
    if hx : x ∈ U then
      Classical.choose (hex_unique (insert x T) (by
        have hxT : x ∉ T := (mem_sdiff.1 hx).2
        rw [card_insert_of_notMem hxT, hTcard]
        omega)).exists
    else x
  have hf_spec : ∀ x ∈ U, f x ∉ insert x T ∧
      ∃ hcard : (insert (f x) (insert x T)).card = k,
        c ⟨insert (f x) (insert x T), hcard⟩ = 0 := by
    intro x hx
    simpa [f, dif_pos hx] using
      Classical.choose_spec (hex_unique (insert x T) (by
        have hxT : x ∉ T := (mem_sdiff.1 hx).2
        rw [card_insert_of_notMem hxT, hTcard]
        omega)).exists
  refine odd_card_no_fpf_involution U hUodd f ?_ ?_ ?_
  · intro x hx
    exact mem_sdiff.2 ⟨mem_univ _, fun h => (hf_spec x hx).1 (mem_insert_of_mem h)⟩
  · intro x hx
    intro heq
    exact (hf_spec x hx).1 (by rw [heq]; exact mem_insert_self x T)
  · intro x hx
    have hxT : x ∉ T := (mem_sdiff.1 hx).2
    have hfx_mem : f x ∈ U :=
      mem_sdiff.2 ⟨mem_univ _, fun h => (hf_spec x hx).1 (mem_insert_of_mem h)⟩
    have hfx_spec := hf_spec x hx
    have hfxT : f x ∉ T := (mem_sdiff.1 hfx_mem).2
    have hffx_spec := hf_spec (f x) hfx_mem
    have hx_ne_fx : x ≠ f x := fun h => hfx_spec.1 (h ▸ mem_insert_self x T)
    have hswap : insert x (insert (f x) T) = insert (f x) (insert x T) :=
      insert_comm x (f x) T
    obtain ⟨hcard_fx, hc_fx⟩ := hfx_spec.2
    have hx_spec : x ∉ insert (f x) T ∧
        ∃ hcard : (insert x (insert (f x) T)).card = k,
          c ⟨insert x (insert (f x) T), hcard⟩ = 0 := by
      refine ⟨fun h => ?_, ?_⟩
      · rcases mem_insert.1 h with h1 | h'
        · exact hx_ne_fx h1
        · exact hxT h'
      · refine ⟨by rw [hswap]; exact hcard_fx, ?_⟩
        convert hc_fx using 2
        exact Subtype.ext hswap
    exact (hex_unique (insert (f x) T) (by
      rw [card_insert_of_notMem hfxT, hTcard]; omega)).unique hffx_spec hx_spec

theorem main : H1 → H2 → H3 → type_of% @Erdos835.johnson_chromaticNumber := by
  intro h1 h2 h3 k hk
  rcases Nat.even_or_odd k with heven | hodd
  · obtain ⟨m, hm⟩ := heven
    by_cases hk8 : k ≤ 8
    · exact h1 k (by omega) hk8 ⟨m, hm⟩
    · by_cases hprime : (k + 1).Prime
      · exact h3 k (by omega) ⟨m, hm⟩ hprime
      · exact h2 k (by omega) ⟨m, hm⟩ hprime
  · exact johnson_odd_ge hk hodd

end OMA.R_Erdos835_johnson_chromaticNumber_R3
