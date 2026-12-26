import OMAStatements.S_mo_398104
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_398104 Ordinal Order

theorem close {ι : Type} [Countable ι] (S : ι → Set Ordinal.{0}) (β : Ordinal.{0}) (hβ : β < ω₁) :
    ∃ δ, β < δ ∧ δ < ω₁ ∧ IsSuccLimit δ ∧
      ∀ i, (∀ γ < ω₁, ∃ α, γ < α ∧ α < ω₁ ∧ α ∈ S i) → ∀ γ < δ, ∃ α, γ < α ∧ α < δ ∧ α ∈ S i := by
  have hl : IsSuccLimit (ω₁ : Ordinal.{0}) := Cardinal.isSuccLimit_omega 1
  have key : ∀ b : Set.Iio (ω₁ : Ordinal.{0}), ∃ b' : Set.Iio (ω₁ : Ordinal.{0}), b.1 < b'.1 ∧
      ∀ i, (∀ γ < ω₁, ∃ α, γ < α ∧ α < ω₁ ∧ α ∈ S i) → ∃ α, b.1 < α ∧ α < b'.1 ∧ α ∈ S i := by
    rintro ⟨b, hb⟩
    have h1 : ∀ i, ∃ a, a < ω₁ ∧
        ((∀ γ < ω₁, ∃ α, γ < α ∧ α < ω₁ ∧ α ∈ S i) → b < a ∧ a ∈ S i) := by
      intro i
      by_cases h : ∀ γ < ω₁, ∃ α, γ < α ∧ α < ω₁ ∧ α ∈ S i
      · obtain ⟨α, h1, h2, h3⟩ := h b hb
        exact ⟨α, h2, fun _ => ⟨h1, h3⟩⟩
      · exact ⟨b, hb, fun h' => absurd h' h⟩
    choose a ha ha' using h1
    refine ⟨⟨max (succ b) (succ (⨆ i, a i)), max_lt (hl.succ_lt hb)
      (hl.succ_lt (iSup_lt_omega_one ha))⟩, lt_max_of_lt_left (lt_succ b), fun i hi => ?_⟩
    exact ⟨a i, (ha' i hi).1, lt_max_of_lt_right (lt_succ_iff.2 (Ordinal.le_iSup a i)),
      (ha' i hi).2⟩
  choose f hf hf' using key
  let u : ℕ → Set.Iio (ω₁ : Ordinal.{0}) := fun n => f^[n] ⟨β, hβ⟩
  have hu : ∀ n, u (n + 1) = f (u n) := fun n => Function.iterate_succ_apply' f n _
  have hlt : ∀ n, (u n).1 < ⨆ n, (u n).1 := fun n =>
    lt_of_lt_of_le (by rw [hu]; exact hf _) (Ordinal.le_iSup (fun n => (u n).1) (n + 1))
  refine ⟨⨆ n, (u n).1, hlt 0, iSup_lt_omega_one fun n => (u n).2, ?_, ?_⟩
  · rw [Ordinal.isSuccLimit_iff, isSuccPrelimit_iff_succ_lt]
    refine ⟨(lt_of_le_of_lt zero_le (hlt 0)).ne', fun c hc => ?_⟩
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hc
    exact lt_of_le_of_lt (succ_le_of_lt hn) (hlt n)
  · intro i hi γ hγ
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hγ
    obtain ⟨α, h1, h2, h3⟩ := hf' (u n) i hi
    refine ⟨α, hn.trans h1, ?_, h3⟩
    rw [← hu] at h2
    exact h2.trans (hlt _)

theorem stab {ι : Type} [Countable ι] (S : ι → Set Ordinal.{0}) :
    ∃ β < (ω₁ : Ordinal.{0}), ∀ i, (∀ γ < ω₁, ∃ α, γ < α ∧ α < ω₁ ∧ α ∈ S i) ∨
      ∀ α, β < α → α < ω₁ → α ∉ S i := by
  have h : ∀ i, ∃ b < (ω₁ : Ordinal.{0}), (∀ γ < ω₁, ∃ α, γ < α ∧ α < ω₁ ∧ α ∈ S i) ∨
      ∀ α, b < α → α < ω₁ → α ∉ S i := by
    intro i
    by_cases h : ∀ γ < ω₁, ∃ α, γ < α ∧ α < ω₁ ∧ α ∈ S i
    · exact ⟨0, (Cardinal.isSuccLimit_omega 1).bot_lt, Or.inl h⟩
    · push Not at h
      obtain ⟨g, hg, h⟩ := h
      exact ⟨g, hg, Or.inr h⟩
  choose b hb hb' using h
  refine ⟨⨆ i, b i, iSup_lt_omega_one hb, fun i => (hb' i).imp id fun h α h1 => ?_⟩
  exact h α (lt_of_le_of_lt (Ordinal.le_iSup b i) h1)

variable {n : ℕ} {P : Program n} {x : ℕ → Bool}

theorem run_unique {c d : Ordinal.{0} → Cfg n} (hc : IsRun P x c) (hd : IsRun P x d) : c = d := by
  funext t
  induction t using Ordinal.limitRecOn with
  | zero => exact hc.1.trans hd.1.symm
  | add_one t ih => rw [hc.2.1, hd.2.1, ih]
  | limit t ht ih =>
    obtain ⟨a1, a2, a3⟩ := hc.2.2 t ht
    obtain ⟨b1, b2, b3⟩ := hd.2.2 t ht
    refine Prod.ext (a1.trans b1.symm) (Prod.ext (a2.trans b2.symm) ?_)
    funext k i
    rw [Bool.eq_iff_iff, a3, b3]
    refine forall_congr' fun s => forall_congr' fun hs => exists_congr fun u =>
      and_congr_right fun _ => and_congr_right fun hu => ?_
    rw [ih u hu]

open Classical in
noncomputable def run (P : Program n) (x : ℕ → Bool) (o : Ordinal.{0}) : Cfg n :=
  Ordinal.limitRecOn (motive := fun _ => Cfg n) o (init n x) (fun _ c => step P c)
    (fun l _ f => (1, 0, fun k i =>
      decide (∀ β < l, ∃ α, ∃ h : α < l, β < α ∧ (f α h).2.2 k i = true)))

theorem run_isRun (P : Program n) (x : ℕ → Bool) : IsRun P x (run P x) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Ordinal.limitRecOn_zero ..
  · intro t
    exact Ordinal.limitRecOn_add_one (motive := fun _ => Cfg n) ..
  · intro l hl
    have h : run P x l = _ := Ordinal.limitRecOn_limit (motive := fun _ => Cfg n) _ _ _ _ hl
    rw [h]
    refine ⟨rfl, rfl, fun k i => ?_⟩
    simp only [decide_eq_true_eq]
    refine forall_congr' fun s => forall_congr' fun hs => exists_congr fun u => ?_
    exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨a, b, c⟩ => ⟨b, a, c⟩⟩

theorem cell_add {c : Ordinal.{0} → Cfg n} (hc : IsRun P x c) (a l : Ordinal.{0})
    (hl : IsSuccLimit l) (k : Fin 3) (i : ℕ) :
    (c (a + l)).2.2 k i = true ↔ ∀ β < l, ∃ α, β < α ∧ α < l ∧ (c (a + α)).2.2 k i = true := by
  rw [(hc.2.2 _ (isSuccLimit_add a hl)).2.2]
  constructor
  · intro h β hβ
    obtain ⟨α, h1, h2, h3⟩ := h (a + β) (by gcongr)
    have e : a + (α - a) = α := Ordinal.add_sub_cancel_of_le (le_self_add.trans h1.le)
    rw [← e] at h1 h2 h3
    exact ⟨α - a, lt_of_add_lt_add_left h1, lt_of_add_lt_add_left h2, h3⟩
  · intro h β hβ
    obtain ⟨d, hd, hd'⟩ := (lt_add_iff_of_isSuccLimit hl).1 hβ
    obtain ⟨α, h1, h2, h3⟩ := h d hd
    exact ⟨a + α, hd'.trans (by gcongr), by gcongr, h3⟩

theorem shift {c : Ordinal.{0} → Cfg n} (hc : IsRun P x c) {a b : Ordinal.{0}} (h : c a = c b)
    (t : Ordinal.{0}) : c (a + t) = c (b + t) := by
  induction t using Ordinal.limitRecOn with
  | zero => simpa using h
  | add_one t ih => rw [← add_assoc, ← add_assoc, hc.2.1, hc.2.1, ih]
  | limit t ht ih =>
    obtain ⟨a1, a2, -⟩ := hc.2.2 _ (isSuccLimit_add a ht)
    obtain ⟨b1, b2, -⟩ := hc.2.2 _ (isSuccLimit_add b ht)
    refine Prod.ext (a1.trans b1.symm) (Prod.ext (a2.trans b2.symm) ?_)
    funext k i
    rw [Bool.eq_iff_iff, cell_add hc a t ht, cell_add hc b t ht]
    refine forall_congr' fun s => forall_congr' fun hs => exists_congr fun u =>
      and_congr_right fun _ => and_congr_right fun hu => ?_
    rw [ih u hu]

theorem periodic {c : Ordinal.{0} → Cfg n} (hc : IsRun P x c) :
    ∃ δ ρ : Ordinal.{0}, δ < ω₁ ∧ ρ < ω₁ ∧ 0 < ρ ∧ ∀ ξ η, c (δ + ρ * ξ + η) = c (δ + η) := by
  let S : Fin 3 × ℕ → Set Ordinal.{0} := fun p => {α | (c α).2.2 p.1 p.2 = true}
  obtain ⟨β, hβ, hS⟩ := stab S
  obtain ⟨δ, h1, h2, h3, h4⟩ := close S β hβ
  obtain ⟨δ', h1', h2', h3', h4'⟩ := close S δ h2
  have e : δ + (δ' - δ) = δ' := Ordinal.add_sub_cancel_of_le h1'.le
  have hρ : 0 < δ' - δ := by
    rw [pos_iff_ne_zero]
    intro h
    rw [h, add_zero] at e
    exact h1'.ne e
  have hρ' : δ' - δ ≤ δ' := Ordinal.sub_le_self _ _
  generalize δ' - δ = ρ at e hρ hρ'
  have dich : ∀ k i, ((c δ).2.2 k i = true ∧ (c δ').2.2 k i = true) ∨
      ∀ α, δ ≤ α → α ≤ δ' → (c α).2.2 k i ≠ true := by
    intro k i
    rcases hS (k, i) with h | h
    · exact Or.inl ⟨((hc.2.2 δ h3).2.2 k i).2 (h4 (k, i) h),
        ((hc.2.2 δ' h3').2.2 k i).2 (h4' (k, i) h)⟩
    · exact Or.inr fun α ha hb => h α (h1.trans_le ha) (hb.trans_lt h2')
  have hdd : c (δ + ρ) = c δ := by
    rw [e]
    obtain ⟨a1, a2, -⟩ := hc.2.2 _ h3
    obtain ⟨b1, b2, -⟩ := hc.2.2 _ h3'
    refine Prod.ext (b1.trans a1.symm) (Prod.ext (b2.trans a2.symm) ?_)
    funext k i
    rw [Bool.eq_iff_iff]
    rcases dich k i with h | h
    · exact iff_of_true h.2 h.1
    · exact iff_of_false (h _ h1'.le le_rfl) (h _ le_rfl h1'.le)
  refine ⟨δ, ρ, h2, hρ'.trans_lt h2', hρ, fun ξ => ?_⟩
  suffices H : c (δ + ρ * ξ) = c δ from fun η => shift hc H η
  induction ξ using Ordinal.limitRecOn with
  | zero => simp
  | add_one t ih => rw [mul_add_one, ← add_assoc, shift hc ih, hdd]
  | limit t ht ih =>
    have hm : IsSuccLimit (ρ * t) := isSuccLimit_mul_right hρ ht
    obtain ⟨a1, a2, -⟩ := hc.2.2 _ h3
    obtain ⟨b1, b2, -⟩ := hc.2.2 _ (isSuccLimit_add δ hm)
    refine Prod.ext (b1.trans a1.symm) (Prod.ext (b2.trans a2.symm) ?_)
    funext k i
    rw [Bool.eq_iff_iff, cell_add hc _ _ hm]
    rcases dich k i with h | h
    · refine iff_of_true (fun γ hγ => ?_) h.1
      obtain ⟨d, hd, hd'⟩ := (lt_mul_iff_of_isSuccLimit ht).1 hγ
      refine ⟨ρ * d, hd', mul_lt_mul_of_pos_left hd hρ, ?_⟩
      rw [ih d hd]
      exact h.1
    · refine iff_of_false (fun H => ?_) (h _ le_rfl h1'.le)
      obtain ⟨α, -, ha, hv⟩ := H 0 hm.bot_lt
      obtain ⟨d, hd, hd'⟩ := (lt_mul_iff_of_isSuccLimit ht).1 ha
      have hq : α / ρ < t := lt_of_le_of_lt
        ((Ordinal.lt_mul_iff_div_lt hρ.ne').1 hd').le hd
      rw [← Ordinal.div_add_mod α ρ, ← add_assoc, shift hc (ih _ hq)] at hv
      refine h _ le_self_add ?_ hv
      rw [← e]
      have := Ordinal.mod_lt α hρ.ne'
      gcongr

theorem const {c : Ordinal.{0} → Cfg n} (hc : IsRun P x c) (t : ℕ → Bool)
    (h : ∃ γ, ∀ α, γ ≤ α → (c α).2.2 2 = t) :
    ∃ γ, γ < ω₁ ∧ ∀ α, γ ≤ α → (c α).2.2 2 = t := by
  obtain ⟨γ, h⟩ := h
  obtain ⟨δ, ρ, h1, -, h3, h4⟩ := periodic hc
  refine ⟨δ, h1, fun α ha => ?_⟩
  rw [← Ordinal.add_sub_cancel_of_le ha, ← h4 γ]
  exact h _ ((Ordinal.le_mul_right γ h3).trans (le_add_self.trans le_self_add))

theorem countable_sets : {A : Set (ℕ → Bool) | EventuallySemiDecidable A}.Countable := by
  apply (Set.countable_range (fun p : Σ n, Program n =>
    {x | ∃ c, IsRun p.2 x c ∧ ∃ γ, ∀ α, γ ≤ α → (c α).2.2 2 = oneTape})).mono
  rintro A ⟨n, P, h⟩
  exact ⟨⟨n, P⟩, Set.ext fun x => (h x).symm⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_398104.main := by
  refine ⟨fun n P x => ⟨run P x, run_isRun P x, fun d hd => run_unique hd (run_isRun P x)⟩,
    fun n P x c hc => periodic hc, fun n P x c hc => const hc, fun A => ?_, countable_sets,
    countable_sets.preimage Set.singleton_injective⟩
  refine exists_congr fun n => exists_congr fun P => forall_congr' fun x =>
    iff_congr Iff.rfl (exists_congr fun c => and_congr_right fun hc => ?_)
  exact ⟨const hc _, fun ⟨γ, _, h⟩ => ⟨γ, h⟩⟩
