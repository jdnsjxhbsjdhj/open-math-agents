import OMAStatements.S_weak_exponential_time_hypothesis

open Turing StateTransition OMA.S_weak_exponential_time_hypothesis

namespace OMAPf

lemma iterate_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih

lemma flip_bind_halt (M : FinTM2) (o : List (M.Γ M.k₁)) :
    flip bind M.step (some (haltList M o)) = none := rfl

lemma haltList_stk_k1 (M : FinTM2) (o : List (M.Γ M.k₁)) :
    (haltList M o).stk M.k₁ = o := by
  simp [haltList]

lemma halted_stuck (M : FinTM2) (o : List (M.Γ M.k₁)) (d : ℕ) (x : M.Cfg)
    (h : (flip bind M.step)^[d] (some (haltList M o)) = some x) : x = haltList M o := by
  cases d with
  | zero =>
    have h' : some (haltList M o) = some x := h
    exact (Option.some.inj h').symm
  | succ d =>
    rw [Function.iterate_succ_apply, flip_bind_halt, iterate_none] at h
    cases h

lemma halted_unique_aux (M : FinTM2) (a : M.Cfg) (o1 o2 : List (M.Γ M.k₁)) (n1 n2 : ℕ)
    (hle : n1 ≤ n2)
    (e1 : (flip bind M.step)^[n1] (some a) = some (haltList M o1))
    (e2 : (flip bind M.step)^[n2] (some a) = some (haltList M o2)) : o1 = o2 := by
  obtain ⟨d, rfl⟩ : ∃ d, n2 = d + n1 := ⟨n2 - n1, by omega⟩
  rw [Function.iterate_add_apply, e1] at e2
  have hx := halted_stuck M o1 d _ e2
  have hs := congrArg (fun c : M.Cfg => c.stk M.k₁) hx
  simp only [haltList_stk_k1] at hs
  exact hs.symm

lemma halted_unique (M : FinTM2) (a : M.Cfg) (o1 o2 : List (M.Γ M.k₁))
    (h1 : EvalsTo M.step a (some (haltList M o1)))
    (h2 : EvalsTo M.step a (some (haltList M o2))) : o1 = o2 := by
  obtain ⟨n1, e1⟩ := h1
  obtain ⟨n2, e2⟩ := h2
  rcases le_total n1 n2 with h | h
  · exact halted_unique_aux M a o1 o2 n1 n2 h e1 e2
  · exact (halted_unique_aux M a o2 o1 n2 n1 h e2 e1).symm

def phi1 : CNF := [[(0, false), (0, false)], [(0, false)]]

def phi2 : CNF := [[(0, false), (2, false)], []]

lemma enc_eq : encode phi1 = encode phi2 := by decide

lemma len1 : ∀ cl ∈ phi1, cl.length ≤ 3 := by decide

lemma len2 : ∀ cl ∈ phi2, cl.length ≤ 3 := by decide

lemma sat1 : IsSat phi1 := ⟨fun _ => false, by unfold Sat; decide⟩

lemma unsat2 : ¬ IsSat phi2 := by
  rintro ⟨a, ha⟩
  have hmem : ([] : List Lit) ∈ phi2 := by decide
  obtain ⟨l, hl, _⟩ := ha [] hmem
  simp at hl

lemma map_single_inj {α β : Type*} (f : α ≃ β) (b1 b2 : β)
    (h : [b1].map f.invFun = [b2].map f.invFun) : b1 = b2 := by
  have h' : f.invFun b1 = f.invFun b2 := (List.cons.inj h).1
  exact f.symm.injective h'

end OMAPf

theorem OMA.solution : type_of% @OMA.S_weak_exponential_time_hypothesis.main := by
  rintro ε _ _ ⟨M, e, e', C, c, _, h⟩
  obtain ⟨b1, h1, hb1⟩ := h OMAPf.phi1 OMAPf.len1
  obtain ⟨b2, h2, hb2⟩ := h OMAPf.phi2 OMAPf.len2
  unfold AnswersIn at h1 h2
  obtain ⟨h1⟩ := h1
  obtain ⟨h2⟩ := h2
  rw [OMAPf.enc_eq] at h1
  have hout := OMAPf.halted_unique M _ ([b1].map e'.invFun) ([b2].map e'.invFun)
    h1.toEvalsTo h2.toEvalsTo
  have hb : b1 = b2 := OMAPf.map_single_inj e' b1 b2 hout
  have hb1' : b1 = true := hb1.mpr OMAPf.sat1
  have hb2' : b2 = true := by rw [← hb]; exact hb1'
  exact OMAPf.unsat2 (hb2.mp hb2')
