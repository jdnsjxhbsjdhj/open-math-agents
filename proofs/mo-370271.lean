import OMAStatements.S_mo_370271
import Mathlib

namespace OMA370271

open OMA.S_mo_370271

lemma part1 (X : Type u) [Nonempty X] (r : ℕ) (Y : Fin r → Set X) (hproper : ∀ i : Fin r, Y i ≠ Set.univ) :
    (∀ s s' : Finset (Fin r), s' ⊆ s → interOf Y s ⊆ interOf Y s') ∧
    (∀ (Z₁ Z₂ : IntPoset Y), (Z₁.1 ∩ Z₂.1).Nonempty →
      ∃ Z : IntPoset Y, Z.1 = Z₁.1 ∩ Z₂.1) ∧
    (∀ x : X, x ∉ ⋃ i : Fin r, Y i ↔ ∀ Z : IntPoset Y, Z.1 ≠ Set.univ → x ∉ Z.1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s s' hsub x hx
    simp only [interOf, Set.mem_iInter] at hx ⊢
    intro i hi
    exact hx i (hsub hi)
  · rintro ⟨Z₁, s₁, rfl, _⟩ ⟨Z₂, s₂, rfl, _⟩ hne
    refine ⟨⟨interOf Y (s₁ ∪ s₂), ⟨s₁ ∪ s₂, rfl, ?_⟩⟩, ?_⟩
    · convert hne using 1
      ext x; simp [interOf, or_imp, forall_and]
    · ext x; simp [interOf, or_imp, forall_and]
  · intro x
    constructor
    · rintro hx ⟨Z, s, rfl, _⟩ hne hxZ
      rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · exact hne (by simp [interOf])
      · simp only [interOf, Set.mem_iInter] at hxZ
        exact hx (Set.mem_iUnion.mpr ⟨i, hxZ i hi⟩)
    · intro h hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      have hne : (interOf Y {i}).Nonempty := ⟨x, by simp [interOf, hi]⟩
      have hu : interOf Y {i} ≠ Set.univ := by simpa [interOf] using hproper i
      exact h ⟨interOf Y {i}, ⟨{i}, rfl, hne⟩⟩ hu (by simp [interOf, hi])

lemma exists_chain_max {P : Type u} [PartialOrder P] [DecidableEq P]
    (c : Finset P) (hne : c.Nonempty) (hch : IsChain (· ≤ ·) (c : Set P)) :
    ∃ m ∈ c, ∀ y ∈ c, y ≤ m := by
  induction c using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, Finset.mem_insert_self a ∅, fun y hy => by
        rw [Finset.mem_singleton.mp hy]⟩
    · have hch_s : IsChain (· ≤ ·) (s : Set P) :=
        hch.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
      obtain ⟨m, hm, hmax⟩ := ih hs hch_s
      have hne_am : a ≠ m := fun h => ha (h ▸ hm)
      rcases hch (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hm) hne_am with ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact ham
        · exact hmax y hys
      · refine ⟨a, Finset.mem_insert_self a s, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact le_rfl
        · exact le_trans (hmax y hys) hma

lemma part2_hall (P : Type u) [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableLE P] :
    IsMobius (fun x z : P =>
      open scoped Classical in
      if x = z then 1 else if x < z then negReducedEuler P x z else 0) := by
  classical
  let μH : P → P → ℤ := fun x z =>
    if x = z then 1 else if x < z then negReducedEuler P x z else 0
  have hcard_chain : ∀ (x z : P) (c : Finset P),
      (∀ y ∈ c, x < y ∧ y < z) → c.card < Fintype.card P := by
    intro x z c hc
    have hnx : x ∉ c := fun h => lt_irrefl x (hc x h).1
    have : c ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h => hnx (h ▸ Finset.mem_univ x)
    exact lt_of_lt_of_eq (Finset.card_lt_card this) (Finset.card_univ)
  have hmem_succ : ∀ (x z : P) (k : ℕ),
      (strictChains P x z (k + 1)).card =
      ∑ y ∈ (Finset.univ : Finset P).filter (fun y => x < y ∧ y < z),
        (strictChains P x y k).card := by
    intro x z k
    have hmax_of : ∀ (c : Finset P), c ∈ strictChains P x z (k + 1) →
        ∃ m ∈ c, ∀ y ∈ c, y ≤ m := fun c hc => by
      rcases (Finset.mem_filter.mp hc).2 with ⟨hcard, _, hchain⟩
      exact exists_chain_max c (Finset.card_pos.mp (by omega)) hchain
    have hmax_uniq : ∀ (c : Finset P) (m₁ m₂ : P),
        m₁ ∈ c → (∀ y ∈ c, y ≤ m₁) → m₂ ∈ c → (∀ y ∈ c, y ≤ m₂) → m₁ = m₂ :=
      fun _ _ _ h1 hm1 h2 hm2 => le_antisymm (hm2 _ h1) (hm1 _ h2)
    have hbij : (strictChains P x z (k + 1)).card =
        (((Finset.univ : Finset P).filter (fun y => x < y ∧ y < z)).sigma
          (fun y => strictChains P x y k)).card := by
      refine Finset.card_bij
        (fun c hc =>
          let m := (hmax_of c hc).choose
          ⟨m, c.erase m⟩)
        ?hi ?hinj ?hsurj
      case hi =>
        intro c hc
        rcases (Finset.mem_filter.mp hc).2 with ⟨hcard, hbounds, hchain⟩
        set m := (hmax_of c hc).choose
        have ⟨hm_mem, hm_le⟩ := (hmax_of c hc).choose_spec
        have hm_b : x < m ∧ m < z := hbounds m hm_mem
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_b⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · rw [Finset.card_erase_of_mem hm_mem, hcard]; omega
        · intro y hy
          have hye : y ≠ m := Finset.ne_of_mem_erase hy
          have hyc : y ∈ c := Finset.mem_of_mem_erase hy
          exact ⟨(hbounds y hyc).1, lt_of_le_of_ne (hm_le y hyc) hye⟩
        · exact hchain.mono (Finset.erase_subset m c)
      case hinj =>
        intro c₁ hc₁ c₂ hc₂ heq
        set m₁ := (hmax_of c₁ hc₁).choose
        set m₂ := (hmax_of c₂ hc₂).choose
        have hm₁ : m₁ ∈ c₁ := (hmax_of c₁ hc₁).choose_spec.1
        have hm₂ : m₂ ∈ c₂ := (hmax_of c₂ hc₂).choose_spec.1
        have hm_eq : m₁ = m₂ := congrArg Sigma.fst heq
        have her_eq : c₁.erase m₁ = c₂.erase m₂ := by
          have := congrArg Sigma.snd heq; simpa [hm_eq] using this
        have := congrArg (fun s => insert m₁ s) her_eq
        rw [Finset.insert_erase hm₁] at this
        have h2 : insert m₁ (c₂.erase m₂) = c₂ := by rw [hm_eq, Finset.insert_erase hm₂]
        exact this.trans h2
      case hsurj =>
        intro ⟨y, c'⟩ hmem
        obtain ⟨hy_f, hc'_f⟩ := Finset.mem_sigma.mp hmem
        have hy_b : x < y ∧ y < z := (Finset.mem_filter.mp hy_f).2
        rcases (Finset.mem_filter.mp hc'_f).2 with ⟨hcard', hbounds', hchain'⟩
        have hny : y ∉ c' := fun h => lt_irrefl y (hbounds' y h).2
        let c := insert y c'
        have hc_mem : c ∈ strictChains P x z (k + 1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hny, hcard']
          · intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact hy_b
            · exact ⟨(hbounds' w hw').1, lt_trans (hbounds' w hw').2 hy_b.2⟩
          · intro a ha b hb hab
            rcases Finset.mem_insert.mp ha with rfl | ha' <;>
              rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact absurd rfl hab
            · exact Or.inr (le_of_lt (hbounds' b hb').2)
            · exact Or.inl (le_of_lt (hbounds' a ha').2)
            · exact hchain' ha' hb' hab
        have hmax_y : (hmax_of c hc_mem).choose = y := by
          obtain ⟨hm_mem, hm_le⟩ := (hmax_of c hc_mem).choose_spec
          refine hmax_uniq c _ y hm_mem hm_le (Finset.mem_insert_self y c') fun w hw => ?_
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact le_rfl
          · exact le_of_lt (hbounds' w hw').2
        refine ⟨c, hc_mem, ?_⟩
        refine Sigma.ext hmax_y (heq_of_eq ?_)
        dsimp only
        rw [hmax_y]
        exact Finset.erase_insert hny
    rw [hbij, Finset.card_sigma]
  refine ⟨fun x => by simp [μH], fun x z h => ?_, fun x z hxz => ?_⟩
  · have hne : x ≠ z := fun heq => h (heq ▸ le_rfl)
    have hnlt : ¬ x < z := fun hlt => h (le_of_lt hlt)
    simp [μH, hne, hnlt]
  · have hsplit : (Finset.univ : Finset P).filter (fun y => x ≤ y ∧ y ≤ z) =
        insert x (insert z ((Finset.univ : Finset P).filter (fun y => x < y ∧ y < z))) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hxy, hyz⟩
        rcases eq_or_lt_of_le hxy with rfl | hlt1
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le hyz with rfl | hlt2
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨hlt1, hlt2⟩)
      · rintro (rfl | rfl | ⟨h1, h2⟩)
        · exact ⟨le_rfl, le_of_lt hxz⟩
        · exact ⟨le_of_lt hxz, le_rfl⟩
        · exact ⟨le_of_lt h1, le_of_lt h2⟩
    have hx_not : x ∉ insert z ((Finset.univ : Finset P).filter (fun y => x < y ∧ y < z)) := by
      simp [ne_of_lt hxz]
    have hz_not : z ∉ (Finset.univ : Finset P).filter (fun y => x < y ∧ y < z) := by
      simp
    rw [hsplit, Finset.sum_insert hx_not, Finset.sum_insert hz_not]
    have hμx : μH x x = 1 := by simp [μH]
    have hμz : μH x z = negReducedEuler P x z := by simp [μH, ne_of_lt hxz, hxz]
    have hmid : ∑ y ∈ (Finset.univ : Finset P).filter (fun y => x < y ∧ y < z), μH x y =
        ∑ k ∈ Finset.range (Fintype.card P + 1),
          (-1 : ℤ) ^ (k + 1) * ((strictChains P x z (k + 1)).card : ℤ) := by
      have h1 : ∑ y ∈ (Finset.univ : Finset P).filter (fun y => x < y ∧ y < z), μH x y =
          ∑ y ∈ (Finset.univ : Finset P).filter (fun y => x < y ∧ y < z),
            ∑ k ∈ Finset.range (Fintype.card P + 1),
              (-1 : ℤ) ^ (k + 1) * ((strictChains P x y k).card : ℤ) :=
        Finset.sum_congr rfl fun y hy => by
          have hxy : x < y := (Finset.mem_filter.mp hy).2.1
          simp [μH, ne_of_lt hxy, hxy, negReducedEuler]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, ← Nat.cast_sum, hmem_succ x z k]
    have htop0 : (strictChains P x z (Fintype.card P + 1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨hcard, hbounds, _⟩
      have := hcard_chain x z c hbounds; omega
    have hbot1 : (strictChains P x z 0).card = 1 := by
      have heq : strictChains P x z 0 = {∅} := by
        ext c; simp only [strictChains, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Finset.card_eq_zero]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, fun _ h => absurd h (Finset.notMem_empty _), fun _ ha => absurd ha (by simp)⟩
      rw [heq, Finset.card_singleton]
    change μH x x + (μH x z +
      ∑ y ∈ (Finset.univ : Finset P).filter (fun y => x < y ∧ y < z), μH x y) = 0
    rw [hμx, hμz, hmid]
    unfold negReducedEuler
    rw [Finset.sum_range_succ']
    rw [Finset.sum_range_succ]
    simp only [htop0, Nat.cast_zero, mul_zero, add_zero, hbot1, Nat.cast_one, mul_one,
      zero_add, pow_one]
    have hflip : ∑ k ∈ Finset.range (Fintype.card P),
        (-1 : ℤ) ^ (k + 1 + 1) * ((strictChains P x z (k + 1)).card : ℤ) =
        - ∑ k ∈ Finset.range (Fintype.card P),
          (-1 : ℤ) ^ (k + 1) * ((strictChains P x z (k + 1)).card : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ]; ring
    rw [hflip]; ring

lemma mobius_unique {P : Type u} [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableLE P]
    {μ₁ μ₂ : P → P → ℤ} (h₁ : IsMobius μ₁) (h₂ : IsMobius μ₂) : μ₁ = μ₂ := by
  classical
  have key : ∀ (n : ℕ) (x z : P),
      ((Finset.univ : Finset P).filter (fun y => x ≤ y ∧ y ≤ z)).card = n →
      μ₁ x z = μ₂ x z := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x z hcard
      by_cases hle : x ≤ z
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · rw [h₁.1, h₂.1]
        · have hs₁ := h₁.2.2 x z hlt
          have hs₂ := h₂.2.2 x z hlt
          have hz_mem : z ∈ (Finset.univ : Finset P).filter (fun y => x ≤ y ∧ y ≤ z) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hlt, le_rfl⟩
          rw [← Finset.add_sum_erase _ _ hz_mem] at hs₁ hs₂
          have hsum_eq : ∑ y ∈ ((Finset.univ : Finset P).filter (fun y => x ≤ y ∧ y ≤ z)).erase z, μ₁ x y =
              ∑ y ∈ ((Finset.univ : Finset P).filter (fun y => x ≤ y ∧ y ≤ z)).erase z, μ₂ x y := by
            refine Finset.sum_congr rfl fun y hy => ?_
            have hyz : y ≠ z := Finset.ne_of_mem_erase hy
            have hyf := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).2
            have hsub : (Finset.univ : Finset P).filter (fun w => x ≤ w ∧ w ≤ y) ⊂
                (Finset.univ : Finset P).filter (fun w => x ≤ w ∧ w ≤ z) := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
              · intro w hw
                have hwf := (Finset.mem_filter.mp hw).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwf.1, le_trans hwf.2 hyf.2⟩
              · intro heq
                have : z ∈ (Finset.univ : Finset P).filter (fun w => x ≤ w ∧ w ≤ y) := heq ▸ hz_mem
                have hzy : z ≤ y := (Finset.mem_filter.mp this).2.2
                exact hyz (le_antisymm hyf.2 hzy)
            exact ih _ (hcard ▸ Finset.card_lt_card hsub) x y rfl
          omega
      · rw [h₁.2.1 x z hle, h₂.2.1 x z hle]
  funext x z
  exact key _ x z rfl

lemma part2 (P : Type u) [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableLE P] :
    (∃! μ : P → P → ℤ, IsMobius μ) ∧
    (∀ μ : P → P → ℤ, IsMobius μ →
      (∀ f g : P → ℤ, (∀ z, g z = ∑ x ∈ Finset.univ.filter (fun x => x ≤ z), f x) →
        ∀ z, f z = ∑ x ∈ Finset.univ.filter (fun x => x ≤ z), g x * μ x z) ∧
      (∀ x z : P, x < z → μ x z = negReducedEuler P x z)) := by
  classical
  let μH : P → P → ℤ := fun x z =>
    if x = z then 1 else if x < z then negReducedEuler P x z else 0
  have hH : IsMobius μH := part2_hall P
  refine ⟨⟨μH, hH, fun μ hμ => mobius_unique hμ hH⟩, ?_⟩
  intro μ hμ
  have heq : μ = μH := mobius_unique hμ hH
  have hright : ∀ x z : P, x < z →
      ∑ y ∈ (Finset.univ : Finset P).filter (fun y => x ≤ y ∧ y ≤ z), μH y z = 0 := by
    intro x z hxz
    have hdual : ∀ a b : P, negReducedEuler P a b =
        negReducedEuler Pᵒᵈ (OrderDual.toDual b) (OrderDual.toDual a) := by
      intro a b
      unfold negReducedEuler
      rw [show Fintype.card Pᵒᵈ = Fintype.card P from Fintype.card_orderDual P]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have hcard_eq : (strictChains P a b k).card =
          (strictChains Pᵒᵈ (OrderDual.toDual b) (OrderDual.toDual a) k).card := by
        refine Finset.card_bij
          (fun c _ => c.image OrderDual.toDual) ?_ ?_ ?_
        · intro c hc
          rcases (Finset.mem_filter.mp hc).2 with ⟨hc_card, hc_b, hc_ch⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · rw [Finset.card_image_of_injective c OrderDual.toDual.injective, hc_card]
          · intro y hy
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
            exact ⟨(hc_b w hw).2, (hc_b w hw).1⟩
          · intro u hu v hv huv
            obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
            have hne : u' ≠ v' := fun h => huv (by rw [h])
            exact (hc_ch hu' hv' hne).symm
        · intro c₁ _ c₂ _ heq'
          exact Finset.image_injective OrderDual.toDual.injective heq'
        · intro d hd
          rcases (Finset.mem_filter.mp hd).2 with ⟨hd_card, hd_b, hd_ch⟩
          refine ⟨d.image OrderDual.ofDual, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
            · rw [Finset.card_image_of_injective d OrderDual.ofDual.injective, hd_card]
            · intro w hw
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
              exact ⟨(hd_b y hy).2, (hd_b y hy).1⟩
            · intro u hu v hv huv
              obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
              obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
              have hne : u' ≠ v' := fun h => huv (by rw [h])
              exact (hd_ch hu' hv' hne).symm
          · simp [Finset.image_image]
      exact congrArg (Nat.cast (R := ℤ)) hcard_eq
    have hD := (part2_hall Pᵒᵈ).2.2 (OrderDual.toDual z) (OrderDual.toDual x) hxz
    rw [← hD]
    refine Finset.sum_bij (fun y _ => OrderDual.toDual y) ?_ ?_ ?_ ?_
    · intro y hy
      have hf := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2, hf.1⟩
    · intro _ _ _ _ h; exact OrderDual.toDual.injective h
    · intro y hy
      have hf := (Finset.mem_filter.mp hy).2
      exact ⟨OrderDual.ofDual y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2, hf.1⟩, rfl⟩
    · intro y _
      by_cases hyz : y = z
      · subst hyz; simp [μH]
      · by_cases hlt : y < z
        · have hne_d : OrderDual.toDual z ≠ OrderDual.toDual y := fun h => hyz (OrderDual.toDual.injective h).symm
          simp only [μH, hyz, hlt, hne_d, ↓reduceIte, show OrderDual.toDual z < OrderDual.toDual y from hlt]
          exact hdual y z
        · have hne_d : OrderDual.toDual z ≠ OrderDual.toDual y := fun h => hyz (OrderDual.toDual.injective h).symm
          have hnlt : ¬ OrderDual.toDual z < OrderDual.toDual y := hlt
          simp only [μH, hyz, hlt, hne_d, hnlt, ↓reduceIte]
  refine ⟨?_, fun x z hxz => by rw [heq]; simp [μH, ne_of_lt hxz, hxz]⟩
  intro f g hg z
  rw [heq]
  have h1 : ∑ x ∈ (Finset.univ : Finset P).filter (fun x => x ≤ z), g x * μH x z =
      ∑ x ∈ (Finset.univ : Finset P).filter (fun x => x ≤ z),
        ∑ w ∈ (Finset.univ : Finset P).filter (fun w => w ≤ x), f w * μH x z :=
    Finset.sum_congr rfl fun x _ => by rw [hg x, Finset.sum_mul]
  rw [h1]
  have hswap : ∑ x ∈ (Finset.univ : Finset P).filter (fun x => x ≤ z),
      ∑ w ∈ (Finset.univ : Finset P).filter (fun w => w ≤ x), f w * μH x z =
      ∑ w ∈ (Finset.univ : Finset P).filter (fun w => w ≤ z),
        f w * ∑ x ∈ (Finset.univ : Finset P).filter (fun x => w ≤ x ∧ x ≤ z), μH x z := by
    have hs1 : ∑ x ∈ (Finset.univ : Finset P).filter (fun x => x ≤ z),
        ∑ w ∈ (Finset.univ : Finset P).filter (fun w => w ≤ x), f w * μH x z =
        ∑ x ∈ (Finset.univ : Finset P).filter (fun x => x ≤ z),
          ∑ w ∈ (Finset.univ : Finset P).filter (fun w => w ≤ z),
            if w ≤ x then f w * μH x z else 0 :=
      Finset.sum_congr rfl fun x hx => by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨le_trans h (Finset.mem_filter.mp hx).2, h⟩, fun h => h.2⟩
    rw [hs1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp [and_comm]
  rw [hswap]
  have hz_mem : z ∈ (Finset.univ : Finset P).filter (fun w => w ≤ z) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  rw [Finset.sum_eq_single z]
  · have hsing : (Finset.univ : Finset P).filter (fun x => z ≤ x ∧ x ≤ z) = {z} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨h ▸ le_rfl, h ▸ le_rfl⟩⟩
    rw [hsing, Finset.sum_singleton]; simp [μH]
  · intro w hw hne
    have hlt : w < z := lt_of_le_of_ne (Finset.mem_filter.mp hw).2 hne
    rw [hright w z hlt, mul_zero]
  · intro h; exact absurd hz_mem h

lemma part3 (r : ℕ) :
    (osDeriv r).comp (osDeriv r) = 0 ∧
    osDeriv 3 (Finsupp.single (Finset.univ : Finset (Fin 3)) 1) =
      Finsupp.single ({1, 2} : Finset (Fin 3)) 1 -
      Finsupp.single ({0, 2} : Finset (Fin 3)) 1 +
      Finsupp.single ({0, 1} : Finset (Fin 3)) 1 := by
  have hsq : (osDeriv r).comp (osDeriv r) = 0 := by
    apply Finsupp.lhom_ext'; intro s
    apply LinearMap.ext; intro c
    change (osDeriv r) ((osDeriv r) (Finsupp.single s c)) = 0
    have h1 : (osDeriv r) ((osDeriv r) (Finsupp.single s c)) =
        c • (osDeriv r) ((osDeriv r) (Finsupp.single s 1)) := by
      have : Finsupp.single s c = c • Finsupp.single s (1 : ℤ) := by simp
      rw [this, map_smul, map_smul]
    rw [h1]
    suffices h0 : (osDeriv r) ((osDeriv r) (Finsupp.single s 1)) = 0 by rw [h0, smul_zero]
    have hsort_lt : ∀ t : Finset (Fin r), (t.sort (· ≤ ·)).Pairwise (· < ·) := fun t =>
      ((t.pairwise_sort (· ≤ ·)).and (t.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
    let L := s.sort (· ≤ ·)
    have hsorted : L.Pairwise (· < ·) := hsort_lt s
    have hmem_L : ∀ x, x ∈ L ↔ x ∈ s := fun x => Finset.mem_sort (· ≤ ·)
    have hderiv_single : ∀ (t : Finset (Fin r)),
        osDeriv r (Finsupp.single t 1) =
          ∑ j : Fin (t.sort (· ≤ ·)).length,
            (-1 : ℤ) ^ j.1 • Finsupp.single (t.erase ((t.sort (· ≤ ·))[j.1]'j.2)) 1 := by
      intro t
      unfold osDeriv
      rw [Finsupp.linearCombination_single, one_smul]
      have hl : (t.sort (· ≤ ·)).length = t.card := Finset.length_sort (· ≤ ·)
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun a b _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ => by simp [j.2])
    have hsort_erase : ∀ (j : Fin L.length),
        (s.erase (L[j.1]'j.2)).sort (· ≤ ·) = L.eraseIdx j.1 := by
      intro j
      have hpw : (L.eraseIdx j.1).Pairwise (· < ·) := hsorted.eraseIdx j.1
      have hnodup : L.Nodup := hsorted.imp ne_of_lt
      have heq_set : (L.eraseIdx j.1).toFinset = s.erase (L[j.1]'j.2) := by
        ext x
        rw [List.mem_toFinset, Finset.mem_erase, ← hmem_L]
        constructor
        · intro hx
          refine ⟨fun hxeq => ?_, List.mem_of_mem_eraseIdx hx⟩
          subst hxeq
          have hnd_eq : (L.eraseIdx j.1).count (L[j.1]'j.2) + 1 = L.count (L[j.1]'j.2) := by
            let x0 := L[j.1]'j.2
            have he := List.eraseIdx_eq_take_drop_succ L j.1
            have hL_eq : L = L.take j.1 ++ [x0] ++ L.drop (j.1 + 1) := by
              rw [List.append_assoc, List.singleton_append]
              rw [show x0 :: L.drop (j.1 + 1) = L.drop j.1 from (List.drop_eq_getElem_cons j.2).symm]
              exact (List.take_append_drop j.1 L).symm
            change (L.eraseIdx j.1).count x0 + 1 = L.count x0
            calc (L.eraseIdx j.1).count x0 + 1
                = (L.take j.1 ++ L.drop (j.1 + 1)).count x0 + 1 := by rw [he]
              _ = (L.take j.1).count x0 + (L.drop (j.1 + 1)).count x0 + 1 := by
                  rw [List.count_append]
              _ = (L.take j.1).count x0 + ([x0].count x0) + (L.drop (j.1 + 1)).count x0 := by
                  rw [List.count_singleton_self]; omega
              _ = (L.take j.1 ++ [x0] ++ L.drop (j.1 + 1)).count x0 := by
                  rw [List.count_append, List.count_append]
              _ = L.count x0 := by rw [← hL_eq]
          have hc1 : L.count (L[j.1]'j.2) = 1 :=
            List.count_eq_one_of_mem hnodup (List.getElem_mem j.2)
          have hc2 : 1 ≤ (L.eraseIdx j.1).count (L[j.1]'j.2) := List.count_pos_iff.mpr hx
          omega
        · rintro ⟨hne, hx⟩
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
          have hkj : k ≠ j.1 := fun h => hne (by subst h; rfl)
          rw [List.eraseIdx_eq_take_drop_succ, List.mem_append]
          by_cases hlt : k < j.1
          · left
            refine List.mem_iff_getElem.mpr ⟨k, by simp [hlt, hk], ?_⟩
            simp [List.getElem_take]
          · right
            refine List.mem_iff_getElem.mpr ⟨k - (j.1 + 1), by simp; omega, ?_⟩
            simp [List.getElem_drop]; congr 1; omega
      have hperm : ((s.erase (L[j.1]'j.2)).sort (· ≤ ·)).Perm (L.eraseIdx j.1) := by
        rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (hpw.imp ne_of_lt)]
        intro x; rw [Finset.mem_sort, ← heq_set, List.mem_toFinset]
      exact hperm.eq_of_pairwise' (hsort_lt _) hpw
    rw [hderiv_single s, map_sum]
    have hexpand : ∑ j : Fin L.length,
        osDeriv r ((-1 : ℤ) ^ j.1 • Finsupp.single (s.erase (L[j.1]'j.2)) 1) =
        ∑ p ∈ (Finset.univ : Finset (Fin L.length × Fin L.length)).filter (fun p => p.1 < p.2),
          ((-1 : ℤ) ^ (p.1.1 + p.2.1) + (-1 : ℤ) ^ (p.1.1 + p.2.1 + 1)) •
            Finsupp.single ((s.erase (L[p.1.1]'p.1.2)).erase (L[p.2.1]'p.2.2)) 1 := by
      have hinner : ∀ j : Fin L.length,
          osDeriv r ((-1 : ℤ) ^ j.1 • Finsupp.single (s.erase (L[j.1]'j.2)) 1) =
          ∑ i ∈ (Finset.univ : Finset (Fin L.length)).filter (fun i => i ≠ j),
            (-1 : ℤ) ^ (j.1 + if i.1 < j.1 then i.1 else i.1 - 1) •
              Finsupp.single ((s.erase (L[j.1]'j.2)).erase (L[i.1]'i.2)) 1 := by
        intro j
        rw [map_smul, hderiv_single, Finset.smul_sum]
        have hlen_e : ((s.erase (L[j.1]'j.2)).sort (· ≤ ·)).length = L.length - 1 := by
          rw [hsort_erase j, List.length_eraseIdx_of_lt j.2]
        refine Finset.sum_bij
          (fun k _ => if h : k.1 < j.1 then ⟨k.1, by have := k.2; omega⟩
                      else ⟨k.1 + 1, by have := k.2; omega⟩)
          ?_ ?_ ?_ ?_
        · intro k _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h
          · exact fun heq => by have : k.1 = j.1 := congrArg Fin.val heq; omega
          · exact fun heq => by have : k.1 + 1 = j.1 := congrArg Fin.val heq; omega
        · intro a _ b _ hab
          split_ifs at hab
          · exact Fin.ext (by
              have := congrArg (fun x : Fin L.length => x.1) hab
              exact this)
          · have : a.1 = b.1 + 1 := congrArg Fin.val hab; omega
          · have : a.1 + 1 = b.1 := congrArg Fin.val hab; omega
          · exact Fin.ext (by have : a.1 + 1 = b.1 + 1 := congrArg Fin.val hab; omega)
        · intro i hi
          have hne : i ≠ j := (Finset.mem_filter.mp hi).2
          by_cases hlt : i.1 < j.1
          · refine ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_⟩
            simp [hlt]
          · have hgt : j.1 < i.1 := by
              have := i.2; have := j.2
              by_contra hle; exact hne (Fin.ext (by omega))
            refine ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            have : ¬ i.1 - 1 < j.1 := by omega
            simp [this, Fin.ext_iff]; omega
        · intro k _
          have hs_e := hsort_erase j
          have hk_lt : k.1 < (L.eraseIdx j.1).length := by rw [← hs_e]; exact k.2
          have hget : ((s.erase (L[j.1]'j.2)).sort (· ≤ ·))[k.1]'k.2 = (L.eraseIdx j.1)[k.1]'hk_lt := by
            congr 1
          rw [hget]
          by_cases hlt : k.1 < j.1
          · simp only [hlt, dite_true, ite_true]
            rw [List.getElem_eraseIdx_of_lt hk_lt hlt, smul_smul, ← pow_add]
          · have hge : j.1 ≤ k.1 := by omega
            simp only [hlt, dite_false]
            rw [List.getElem_eraseIdx_of_ge hk_lt hge, smul_smul, ← pow_add]
            have hnot : ¬ k.1 + 1 < j.1 := by omega
            congr 2; rw [if_neg hnot]; omega
      calc ∑ j : Fin L.length, osDeriv r ((-1 : ℤ) ^ j.1 • Finsupp.single (s.erase (L[j.1]'j.2)) 1)
          = ∑ j : Fin L.length, ∑ i ∈ (Finset.univ : Finset (Fin L.length)).filter (fun i => i ≠ j),
              (-1 : ℤ) ^ (j.1 + if i.1 < j.1 then i.1 else i.1 - 1) •
                Finsupp.single ((s.erase (L[j.1]'j.2)).erase (L[i.1]'i.2)) 1 :=
            Finset.sum_congr rfl fun j _ => hinner j
        _ = ∑ p ∈ (Finset.univ : Finset (Fin L.length × Fin L.length)).filter (fun p => p.1 ≠ p.2),
              (-1 : ℤ) ^ (p.2.1 + if p.1.1 < p.2.1 then p.1.1 else p.1.1 - 1) •
                Finsupp.single ((s.erase (L[p.2.1]'p.2.2)).erase (L[p.1.1]'p.1.2)) 1 := by
            simp_rw [Finset.sum_filter]
            rw [← Finset.sum_product']
            refine Finset.sum_bij (fun p _ => (p.2, p.1))
              (fun _ _ => Finset.mem_univ _)
              (fun ⟨a, b⟩ _ ⟨c, d⟩ _ h => by cases h; rfl)
              (fun ⟨a, b⟩ _ => ⟨(b, a), Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
        _ = (∑ p ∈ (Finset.univ : Finset (Fin L.length × Fin L.length)).filter (fun p => p.1 < p.2),
              (-1 : ℤ) ^ (p.2.1 + p.1.1) •
                Finsupp.single ((s.erase (L[p.1.1]'p.1.2)).erase (L[p.2.1]'p.2.2)) 1) +
            (∑ p ∈ (Finset.univ : Finset (Fin L.length × Fin L.length)).filter (fun p => p.1 < p.2),
              (-1 : ℤ) ^ (p.1.1 + (p.2.1 - 1)) •
                Finsupp.single ((s.erase (L[p.1.1]'p.1.2)).erase (L[p.2.1]'p.2.2)) 1) := by
            have hpart : (Finset.univ : Finset (Fin L.length × Fin L.length)).filter (fun p => p.1 ≠ p.2) =
                (Finset.univ.filter (fun p => p.1 < p.2)) ∪ (Finset.univ.filter (fun p => p.2 < p.1)) := by
              ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              exact ne_iff_lt_or_gt
            have hdisj : Disjoint
                ((Finset.univ : Finset (Fin L.length × Fin L.length)).filter (fun p => p.1 < p.2))
                (Finset.univ.filter (fun p => p.2 < p.1)) := by
              rw [Finset.disjoint_left]; intro p h1 h2
              exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
            rw [hpart, Finset.sum_union hdisj]
            congr 1
            · refine Finset.sum_congr rfl fun p hp => ?_
              have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
              rw [if_pos hlt, Finset.erase_right_comm]
            · refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
              · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
              · intro ⟨a, b⟩ _ ⟨c, d⟩ _ h; cases h; rfl
              · intro ⟨a, b⟩ hp; exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
              · intro p hp
                have hgt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
                have hnlt : ¬ p.1.1 < p.2.1 := by omega
                rw [if_neg hnlt]
        _ = _ := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
            rw [← add_smul]
            congr 1
            rw [add_comm p.2.1 p.1.1]
            have hpow_eq : (-1 : ℤ) ^ (p.1.1 + (p.2.1 - 1)) = (-1 : ℤ) ^ (p.1.1 + p.2.1 + 1) := by
              calc (-1 : ℤ) ^ (p.1.1 + (p.2.1 - 1))
                  = (-1 : ℤ) ^ (p.1.1 + (p.2.1 - 1)) * (-1 : ℤ) ^ 2 := by norm_num
                _ = (-1 : ℤ) ^ (p.1.1 + (p.2.1 - 1) + 2) := (pow_add _ _ _).symm
                _ = (-1 : ℤ) ^ (p.1.1 + p.2.1 + 1) := by congr 1; omega
            rw [hpow_eq]
    rw [hexpand]
    refine Finset.sum_eq_zero fun p _ => ?_
    have h0 : (-1 : ℤ) ^ (p.1.1 + p.2.1) + (-1 : ℤ) ^ (p.1.1 + p.2.1 + 1) = 0 := by
      rw [pow_succ]; ring
    rw [h0, zero_smul]
  refine ⟨hsq, ?_⟩
  unfold osDeriv
  rw [Finsupp.linearCombination_single, one_smul]
  have hsort3 : (Finset.univ : Finset (Fin 3)).sort (· ≤ ·) = [0, 1, 2] := by
    have hperm : ((Finset.univ : Finset (Fin 3)).sort (· ≤ ·)).Perm [0, 1, 2] :=
      (List.perm_ext_iff_of_nodup ((Finset.univ : Finset (Fin 3)).sort_nodup (· ≤ ·))
        (by decide)).mpr fun x => by fin_cases x <;> simp
    have hlt3 : ((Finset.univ : Finset (Fin 3)).sort (· ≤ ·)).Pairwise (· < ·) :=
      (((Finset.univ : Finset (Fin 3)).pairwise_sort (· ≤ ·)).and
        ((Finset.univ : Finset (Fin 3)).sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
    exact hperm.eq_of_pairwise' hlt3 (by decide)
  rw [show (Finset.univ : Finset (Fin 3)).card = 3 by decide]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [hsort3, List.length_cons, List.length_nil]
  norm_num
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  simp [he0, he1, he2]; abel

lemma part4 (n : ℕ) (μ : Finset (Fin n) → Finset (Fin n) → ℤ)
    (hμ : IsMobius μ) (s : Finset (Fin n)) :
    μ s Finset.univ = (-1 : ℤ) ^ (n - s.card) := by
  let μB : Finset (Fin n) → Finset (Fin n) → ℤ :=
    fun t u => if t ⊆ u then (-1 : ℤ) ^ (u.card - t.card) else 0
  have hB : IsMobius μB := by
    refine ⟨fun t => by simp [μB], fun t u h => by simp [μB, show ¬ t ⊆ u from h], fun t u htu => ?_⟩
    have hsub : t ⊆ u := le_of_lt htu
    have hdiff_ne : (u \ t).Nonempty :=
      Finset.sdiff_nonempty.mpr (fun h => ne_of_lt htu (Finset.Subset.antisymm hsub h))
    have hsum_eq : ∑ y ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun y => t ≤ y ∧ y ≤ u), μB t y =
        ∑ d ∈ (u \ t).powerset, (-1 : ℤ) ^ d.card := by
      refine Finset.sum_bij (fun y _ => y \ t) ?_ ?_ ?_ ?_
      · intro y hy
        have hf := (Finset.mem_filter.mp hy).2
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hf.2 subset_rfl)
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 : t ⊆ y₁ := (Finset.mem_filter.mp hy₁).2.1
        have h2 : t ⊆ y₂ := (Finset.mem_filter.mp hy₂).2.1
        rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
      · intro d hd
        have hds : d ⊆ u \ t := Finset.mem_powerset.mp hd
        have hdisj : Disjoint d t := Disjoint.mono_left hds Finset.sdiff_disjoint
        refine ⟨d ∪ t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right,
          Finset.union_subset (hds.trans Finset.sdiff_subset) hsub⟩, ?_⟩
        exact Finset.union_sdiff_cancel_right hdisj
      · intro y hy
        have h1 : t ⊆ y := (Finset.mem_filter.mp hy).2.1
        simp [μB, h1, Finset.card_sdiff, Finset.inter_eq_left.mpr h1]
    rw [hsum_eq]
    have hbin : ∑ d ∈ (u \ t).powerset, (-1 : ℤ) ^ d.card =
        ∑ k ∈ Finset.range ((u \ t).card + 1), (Nat.choose (u \ t).card k : ℤ) * (-1 : ℤ) ^ k := by
      rw [Finset.sum_powerset_apply_card (f := fun k => (-1 : ℤ) ^ k)]
      refine Finset.sum_congr rfl fun k _ => by rw [nsmul_eq_mul]
    have := add_pow (-1 : ℤ) (1 : ℤ) (u \ t).card
    rw [show (-1 : ℤ) + 1 = 0 by norm_num, zero_pow (by have := hdiff_ne.card_pos; omega)] at this
    have hrew : ∑ d ∈ (u \ t).powerset, (-1 : ℤ) ^ d.card =
        ∑ k ∈ Finset.range ((u \ t).card + 1),
          (-1 : ℤ) ^ k * 1 ^ ((u \ t).card - k) * ((u \ t).card.choose k : ℤ) := by
      rw [hbin]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew, ← this]
  have heq : μ = μB := mobius_unique hμ hB
  rw [heq]
  simp [μB, Finset.subset_univ]

lemma part5 (μ : Pi3 → Pi3 → ℤ) (hμ : IsMobius μ) :
    μ Pi3.top Pi3.top = 1 ∧ μ Pi3.d01 Pi3.top = -1 ∧ μ Pi3.d02 Pi3.top = -1 ∧
    μ Pi3.d12 Pi3.top = -1 ∧ μ Pi3.bot Pi3.top = 2 ∧
    ∑ Z : Pi3, Polynomial.C (|μ Z Pi3.top|) * Polynomial.X ^ pi3Rank Z =
      (1 + Polynomial.X) * (1 + 2 * Polynomial.X) := by
  let μ3 : Pi3 → Pi3 → ℤ
    | Pi3.bot, Pi3.bot => 1
    | Pi3.bot, Pi3.d01 => -1
    | Pi3.bot, Pi3.d02 => -1
    | Pi3.bot, Pi3.d12 => -1
    | Pi3.bot, Pi3.top => 2
    | Pi3.d01, Pi3.d01 => 1
    | Pi3.d01, Pi3.top => -1
    | Pi3.d02, Pi3.d02 => 1
    | Pi3.d02, Pi3.top => -1
    | Pi3.d12, Pi3.d12 => 1
    | Pi3.d12, Pi3.top => -1
    | Pi3.top, Pi3.top => 1
    | _, _ => 0
  have h3 : IsMobius μ3 := by
    refine ⟨fun x => by cases x <;> rfl,
            fun x z h => by cases x <;> cases z <;> simp_all [μ3, LE.le, pi3Le],
            fun x z h => by
              rw [lt_iff_le_and_ne] at h
              cases x <;> cases z <;>
                first
                | exact absurd h.2 (by decide)
                | exact absurd h.1 (by change ¬ pi3Le _ _; decide)
                | decide⟩
  have heq : μ = μ3 := mobius_unique hμ h3
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  change (∑ Z ∈ ({Pi3.bot, Pi3.d01, Pi3.d02, Pi3.d12, Pi3.top} : Finset Pi3),
    Polynomial.C (|μ3 Z Pi3.top|) * Polynomial.X ^ pi3Rank Z) =
    (1 + Polynomial.X) * (1 + 2 * Polynomial.X)
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [μ3, pi3Rank]; ring

end OMA370271

theorem OMA.solution : type_of% @OMA.S_mo_370271.main :=
  ⟨OMA370271.part1, OMA370271.part2, OMA370271.part3, OMA370271.part4, OMA370271.part5⟩
