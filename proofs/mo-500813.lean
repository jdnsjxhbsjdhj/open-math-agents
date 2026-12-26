import OMAStatements.S_mo_500813
import Mathlib

namespace OMA_Helpers

open Cardinal

theorem inj_choice {ι β γ : Type} (h : #ι ≤ #β) (G : ι → β → γ)
    (hG : ∀ i, Function.Injective (G i)) :
    ∃ k : ι → β, Function.Injective (fun i => G i (k i)) := by
  classical
  obtain ⟨r, wo, hr⟩ := Cardinal.ord_eq ι
  have step : ∀ (i : ι) (p : ∀ j, r j i → β), ∃ b : β, ∀ j (hj : r j i), G i b ≠ G j (p j hj) := by
    intro i p
    by_contra hcon
    push Not at hcon
    choose j hj e using hcon
    have hinj : Function.Injective (fun b : β => (⟨j b, hj b⟩ : {x // r x i})) := by
      intro b c hbc
      have h1 : j b = j c := congrArg Subtype.val hbc
      apply hG i
      rw [e b, e c]
      congr 1 <;> simp [h1]
    have h2 := Cardinal.mk_le_of_injective hinj
    have h3 : #{x // r x i} < #ι := Cardinal.card_typein_lt (r := r) i hr
    exact absurd (h.trans h2) (not_le.mpr h3)
  choose F hF using step
  let k : ι → β := wo.wf.fix F
  have hk : ∀ i, k i = F i (fun j _ => k j) := fun i => wo.wf.fix_eq F i
  have key : ∀ i j, r j i → G i (k i) ≠ G j (k j) := by
    intro i j hj
    rw [hk i]
    exact hF i (fun j _ => k j) j hj
  refine ⟨k, fun i j hij => ?_⟩
  by_contra hne
  rcases trichotomous_of r i j with h1 | h1 | h1
  · exact key j i h1 hij.symm
  · exact hne h1
  · exact key i j h1 hij

def T : ℕ → Type
  | 0 => ℕ
  | n + 1 => Set (T n)

end OMA_Helpers

open Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_500813.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α _ hα
    classical
    let ι := {A : Set α // #A = #α} × α
    have hι : #ι ≤ #(ℕ → α) := by
      refine le_trans ?_ hα
      have h1 : #ι ≤ #(Set α × Set α) := by
        refine Cardinal.mk_le_of_injective (f := fun x : ι => (x.1.1, ({x.2} : Set α))) ?_
        rintro ⟨⟨A, hA⟩, x⟩ ⟨⟨B, hB⟩, y⟩ h
        simp only [Prod.mk.injEq, Set.singleton_eq_singleton_iff] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      refine h1.trans (le_of_eq ?_)
      rw [← Cardinal.mul_def]
      exact Cardinal.mul_eq_self (Cardinal.aleph0_le_mk _)
    have he : ∀ i : ι, Nonempty (ℕ × α ≃ i.1.1) := by
      intro i
      rw [← Cardinal.eq, i.1.2]
      simp
    let e : ∀ i : ι, ℕ × α ≃ i.1.1 := fun i => (he i).some
    let G : ι → (ℕ → α) → Set α := fun i g => Set.range (fun n => ((e i (n, g n) : i.1.1) : α))
    have hG : ∀ i, Function.Injective (G i) := by
      intro i g g' h
      funext n
      have h1 : ((e i (n, g n) : i.1.1) : α) ∈ G i g' := by
        rw [← h]; exact ⟨n, rfl⟩
      obtain ⟨m, hm⟩ := h1
      have h2 := (e i).injective (Subtype.val_injective hm)
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, h3⟩ := h2
      exact h3.symm
    obtain ⟨k, hk⟩ := OMA_Helpers.inj_choice hι G hG
    refine ⟨fun s => if h : ∃ i, G i (k i) = s then h.choose.2 else Classical.arbitrary α, ?_⟩
    intro A hA ξ
    let i : ι := (⟨A, hA⟩, ξ)
    refine ⟨G i (k i), ?_, Set.countable_range _, Set.infinite_range_of_injective ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact (e i (n, k i n)).2
    · intro m n h
      exact congrArg Prod.fst ((e i).injective (Subtype.val_injective h))
    · have h : ∃ j, G j (k j) = G i (k i) := ⟨i, rfl⟩
      have h2 : h.choose = i := hk h.choose_spec
      simp only [dif_pos h, h2]
      rfl
  · intro α B hB h
    have h' : ∀ n, ∃ f : Set (B n) → α, Function.Injective f := by
      intro n
      obtain ⟨f⟩ := h n
      exact ⟨f, f.injective⟩
    choose f hf using h'
    refine Cardinal.mk_le_of_injective
      (f := fun (X : Set α) n => f n (Subtype.val ⁻¹' X)) ?_
    intro X Y hXY
    ext x
    have hx : x ∈ ⋃ n, B n := by rw [hB]; trivial
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    have h1 := hf n (congrFun hXY n)
    exact Set.ext_iff.mp h1 ⟨x, hn⟩
  · refine ⟨Σ n, OMA_Helpers.T n, fun n => Set.range (Sigma.mk n), ?_, ?_, ?_⟩
    · exact Infinite.of_injective (fun n : ℕ => (⟨0, n⟩ : Σ n, OMA_Helpers.T n))
        (fun a b h => sigma_mk_injective h)
    · ext ⟨n, x⟩
      simp
    · intro n
      refine Cardinal.mk_le_of_injective
        (f := fun X => (⟨n + 1, (fun t => (⟨⟨n, t⟩, t, rfl⟩ : Set.range (Sigma.mk n))) ⁻¹' X⟩ :
          Σ n, OMA_Helpers.T n)) ?_
      intro X Y h
      have h1 := sigma_mk_injective h
      ext ⟨_, t, rfl⟩
      exact Set.ext_iff.mp h1 t
