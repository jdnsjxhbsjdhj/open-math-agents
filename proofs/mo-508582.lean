import OMAStatements.S_mo_508582
import Mathlib

namespace OMA_Helpers
open Nat.Partrec (Code)
open Nat.Partrec.Code Encodable
open OMA.S_mo_508582

lemma part1 : ∃ f : Code → Code, Computable f ∧
      ∀ e : Code, Halts (f e) ↔ (e.eval (Encodable.encode (f e))).Dom := by
  have hp : Partrec₂ (fun (c : Code) (m : ℕ) =>
      eval (Denumerable.ofNat Code m.unpair.1) (encode (curry c m.unpair.1))) := by
    have h1 : Computable (fun p : Code × ℕ => p.2.unpair.1) :=
      Computable.fst.comp (Computable.unpair.comp Computable.snd)
    exact eval_part.comp ((Computable.ofNat Code).comp h1)
      (Computable.encode.comp ((Primrec₂.to_comp primrec₂_curry).comp Computable.fst h1))
  obtain ⟨c, hc⟩ := fixed_point₂ hp
  refine ⟨fun e => curry c (encode e),
    (Primrec₂.to_comp primrec₂_curry).comp (Computable.const c) Computable.encode, fun e => ?_⟩
  unfold Halts
  rw [eval_curry, hc]
  simp

lemma re_code {α : Type*} [Primcodable α] {p : α → Prop} (h : REPred p) :
    ∃ e : Code, ∀ a, (e.eval (encode a)).Dom ↔ p a := by
  obtain ⟨e, he⟩ := exists_code.1 h
  refine ⟨e, fun a => ?_⟩
  rw [he]
  simp [Part.assert]

lemma key (t : Code → ℕ → Option ℕ) (ht : Computable₂ t)
    (h : ∀ c n, (t c n).isSome → ¬ Halts c) : ∃ c, ¬ Halts c ∧ ∀ n, t c n = none := by
  obtain ⟨f, -, hf⟩ := part1
  obtain ⟨e, he⟩ := exists_code.1 (Partrec.rfindOpt ht)
  have h2 : Halts (f e) ↔ ∃ n a, a ∈ t (f e) n := by
    rw [hf, he, ← Nat.rfindOpt_dom]
    simp
  have h3 : ¬ Halts (f e) := fun h4 => by
    obtain ⟨n, a, ha⟩ := h2.1 h4
    exact h (f e) n (Option.isSome_iff_exists.2 ⟨a, ha⟩) h4
  refine ⟨f e, h3, fun n => ?_⟩
  by_contra h5
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 h5
  exact h3 (h2.2 ⟨n, a, ha⟩)

lemma dom_iff (e : Code) (m : ℕ) : (e.eval m).Dom ↔ ∃ s, (evaln s e m).isSome := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := evaln_complete.1 (Part.get_mem h)
    exact ⟨s, Option.isSome_iff_exists.2 ⟨_, hs⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hs
    exact Part.dom_iff_mem.2 ⟨a, evaln_sound ha⟩

lemma halts_BB {c : Code} (h : Halts c) {n k : ℕ} (hn : encode c ≤ n) (hk : BB n ≤ k) :
    (evaln k c 0).isSome := by
  have h1 : (evaln (time c) c 0).isSome := Nat.sInf_mem ((dom_iff c 0).1 h)
  have h2 : time c ≤ BB n := by
    have := Finset.le_sup (f := fun i => time (Denumerable.ofNat Code i))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    simp only [Denumerable.ofNat_encode] at this
    exact this
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h1
  exact Option.isSome_iff_exists.2 ⟨a, evaln_mono (h2.trans hk) ha⟩

lemma part3 (N : ℕ → Set Code) (hN : REPred (fun p : ℕ × Code => p.2 ∈ N p.1))
    (h : ∀ i, ∀ c ∈ N i, ¬ Halts c) : ∃ c, ¬ Halts c ∧ ∀ i, c ∉ N i := by
  obtain ⟨e, he⟩ := re_code hN
  have ht : Computable₂ (fun (c : Code) (n : ℕ) =>
      evaln n.unpair.1 e (encode (n.unpair.2, c))) := by
    have hu : Primrec (fun p : Code × ℕ => p.2.unpair) := Primrec.unpair.comp Primrec.snd
    exact (primrec_evaln.comp (((Primrec.fst.comp hu).pair (Primrec.const e)).pair
      (Primrec.encode.comp ((Primrec.snd.comp hu).pair Primrec.fst)))).to_comp
  obtain ⟨c, h1, h2⟩ := key _ ht (fun c n hs =>
    h _ c ((he (n.unpair.2, c)).1 ((dom_iff _ _).2 ⟨_, hs⟩)))
  refine ⟨c, h1, fun i hi => ?_⟩
  obtain ⟨s, hs⟩ := (dom_iff _ _).1 ((he (i, c)).2 hi)
  have := h2 (Nat.pair s i)
  simp only [Nat.unpair_pair] at this
  rw [this] at hs
  simp at hs

lemma part4 (B : Set (ℕ × ℕ)) (hB : REPred (fun p => p ∈ B))
    (h : ∀ p ∈ B, BB p.1 ≤ p.2) : ∃ u, ∀ n, u ≤ n → ∀ k, (n, k) ∉ B := by
  obtain ⟨e, he⟩ := re_code hB
  have ht : Computable₂ (fun (c : Code) (n : ℕ) =>
      if encode c ≤ n.unpair.2.unpair.1 ∧ evaln n.unpair.2.unpair.2 c 0 = none
      then evaln n.unpair.1 e (encode n.unpair.2.unpair) else none) := by
    have hu : Primrec (fun p : Code × ℕ => p.2.unpair) := Primrec.unpair.comp Primrec.snd
    have hv : Primrec (fun p : Code × ℕ => p.2.unpair.2.unpair) :=
      Primrec.unpair.comp (Primrec.snd.comp hu)
    have h1 : PrimrecPred (fun p : Code × ℕ => encode p.1 ≤ p.2.unpair.2.unpair.1) :=
      Primrec.nat_le.comp (Primrec.encode.comp Primrec.fst) (Primrec.fst.comp hv)
    have h2 : PrimrecPred (fun p : Code × ℕ => evaln p.2.unpair.2.unpair.2 p.1 0 = none) :=
      Primrec.eq.comp (primrec_evaln.comp (((Primrec.snd.comp hv).pair Primrec.fst).pair
        (Primrec.const 0))) (Primrec.const none)
    exact (Primrec.ite (h1.and h2) (primrec_evaln.comp
      (((Primrec.fst.comp hu).pair (Primrec.const e)).pair (Primrec.encode.comp hv)))
      (Primrec.const none)).to_comp
  obtain ⟨c, h1, h2⟩ := key _ ht (fun c n hs hc => by
    split_ifs at hs with hq
    · have hb := h _ ((he n.unpair.2.unpair).1 ((dom_iff _ _).2 ⟨_, hs⟩))
      have := halts_BB hc hq.1 hb
      simp [hq.2] at this
    · simp at hs)
  refine ⟨encode c, fun n hn k hk => ?_⟩
  obtain ⟨s, hs⟩ := (dom_iff _ _).1 ((he (n, k)).2 hk)
  have h3 := h2 (Nat.pair s (Nat.pair n k))
  have h4 : evaln k c 0 = none := by
    by_contra h5
    exact h1 ((dom_iff _ _).2 ⟨k, Option.isSome_iff_ne_none.2 h5⟩)
  simp only [Nat.unpair_pair] at h3
  rw [if_pos ⟨hn, h4⟩] at h3
  rw [h3] at hs
  simp at hs

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_508582.main := by
  refine ⟨OMA_Helpers.part1, ?_, OMA_Helpers.part3, OMA_Helpers.part4⟩
  intro N H hN hH hd
  obtain ⟨f, -, hf⟩ := OMA_Helpers.part1
  obtain ⟨e, he⟩ := OMA_Helpers.re_code hN
  have h1 := (hf e).trans (he (f e))
  have h2 : ¬ OMA.S_mo_508582.Halts (f e) := fun h => hd _ ⟨h1.1 h, hH _ h⟩
  exact ⟨f e, h2, fun h => h2 (h1.2 h)⟩
