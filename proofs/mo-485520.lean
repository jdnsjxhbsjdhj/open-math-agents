import OMAStatements.S_mo_485520
import Mathlib

namespace OMA_H_S

open OMA.S_mo_485520

theorem gen {P : Type} [Preorder P] (E : ℕ → Set P) (hE : ∀ n, IsDense (E n)) (p : P) :
    ∃ G : Set P, p ∈ G ∧ IsGeneric E G := by
  classical
  choose f hf1 hf2 using hE
  let c : ℕ → P := fun n => Nat.rec p (fun k a => f k a) n
  have hc : Antitone c := antitone_nat_of_succ_le (fun n => hf1 n (c n))
  refine ⟨{q | ∃ n, c n ≤ q}, ⟨0, le_refl p⟩, ⟨⟨p, 0, le_refl p⟩, ?_, ?_⟩, ?_⟩
  · rintro a b ⟨n, hn⟩ hab
    exact ⟨n, le_trans hn hab⟩
  · rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨c (max n m), ⟨max n m, le_rfl⟩, le_trans (hc (le_max_left _ _)) hn,
      le_trans (hc (le_max_right _ _)) hm⟩
  · intro n
    exact ⟨c (n+1), ⟨n+1, le_rfl⟩, hf2 n (c n)⟩

theorem two {P : Type} [Preorder P] (D₁ D₂ : ℕ → Set P)
    (h1 : ∀ n, IsDense (D₁ n)) (h2 : ∀ n, IsDense (D₂ n)) (p : P) :
    ∃ G : Set P, p ∈ G ∧ IsGeneric D₁ G ∧ IsGeneric D₂ G := by
  obtain ⟨G, hp, hF, hG⟩ := gen (fun n => if n % 2 = 0 then D₁ (n/2) else D₂ (n/2))
    (fun n => by
      split
      · exact h1 _
      · exact h2 _) p
  refine ⟨G, hp, ⟨hF, fun n => ?_⟩, ⟨hF, fun n => ?_⟩⟩
  · obtain ⟨q, hq, hq'⟩ := hG (2*n)
    have a : (2*n) % 2 = 0 := by omega
    have b : (2*n) / 2 = n := by omega
    simp only [a, b, if_true] at hq'
    exact ⟨q, hq, hq'⟩
  · obtain ⟨q, hq, hq'⟩ := hG (2*n+1)
    have a : ¬ (2*n+1) % 2 = 0 := by omega
    have b : (2*n+1) / 2 = n := by omega
    simp only [a, b, if_false] at hq'
    exact ⟨q, hq, hq'⟩

theorem real {G : Set CohenCond} (hG : IsFilter G) {q : CohenCond} (hq : q ∈ G)
    (i : ℕ) (hi : i < q.bits.length) : cohenReal G i = q.bits[i] := by
  classical
  unfold cohenReal
  split
  · rename_i h
    obtain ⟨p, hp, hi', ht⟩ := h
    obtain ⟨r, _, h1, h2⟩ := hG.2.2 hp hq
    have e1 := List.IsPrefix.getElem (show p.bits <+: r.bits from h1) hi'
    have e2 := List.IsPrefix.getElem (show q.bits <+: r.bits from h2) hi
    rw [e2, ← e1, ht]
  · rename_i h
    cases hb : q.bits[i]
    · rfl
    · exact (h ⟨q, hq, hi, hb⟩).elim

end OMA_H_S

open OMA.S_mo_485520 in
theorem OMA.solution : type_of% @OMA.S_mo_485520.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P _ D₁ D₂ h1 h2 p
    exact OMA_H_S.two D₁ D₂ h1 h2 p
  · intro P Φ _ Gen Sat neg hF hex hneg
    refine ⟨?_, ?_⟩
    · intro p q φ hqp h G hG hq
      exact h G hG ((hF G hG).2.1 hq hqp)
    · rintro p φ ⟨h1, h2⟩
      obtain ⟨G, hG, hp⟩ := hex p
      exact (hneg G hG φ).1 (h2 G hG hp) (h1 G hG hp)
  · intro L U M N _ _ _ fM fN P Φ ιM ιN hι GenM GenN SatM SatN neg φ ψ hex hneg hM hN p
    rintro ⟨h1, h2⟩
    have a := (fM.map_formula ψ ![ιM p])
    have b := (fN.map_formula ψ ![ιN p])
    have e : (fM ∘ ![ιM p]) = (fN ∘ ![ιN p]) := by
      funext i
      have : i = 0 := Subsingleton.elim _ _
      subst this
      simpa using hι p
    rw [e] at a
    have h3 : SemForces GenN SatN p φ := (hN p).2 (b.1 (a.2 ((hM p).1 h1)))
    obtain ⟨G, hG, hp⟩ := hex p
    exact (hneg G hG).1 (h2 G hG hp) (h3 G hG hp)
  · intro R p
    obtain ⟨G, hp, hF, hG⟩ := OMA_H_S.gen
      (fun n => {q : CohenCond | ∃ i, ∃ hi : i < q.bits.length, q.bits[i] ≠ R n i})
      (fun n s => by
        refine ⟨⟨s.bits ++ [!(R n s.bits.length)]⟩, List.prefix_append _ _,
          s.bits.length, by simp, ?_⟩
        simp) p
    refine ⟨G, hp, hF, fun i hi => OMA_H_S.real hF hp i hi, fun n h => ?_⟩
    obtain ⟨q, hq, i, hi, hne⟩ := hG n
    apply hne
    rw [← OMA_H_S.real hF hq i hi, h]
  · rintro p X ⟨⟨D1, d1, f1⟩, ⟨D2, d2, f2⟩⟩
    obtain ⟨G, hp, g1, g2⟩ := OMA_H_S.two D1 D2 d1 d2 p
    exact f2 G g2 hp (f1 G g1 hp)
  · intro U hU p
    by_cases h : ∃ q : CohenCond, q ≤ p ∧
        ∀ x : ℕ → Bool, (∀ i (hi : i < q.bits.length), x i = q.bits[i]) → x ∈ U
    · obtain ⟨q, hq, hc⟩ := h
      refine ⟨q, hq, Or.inl ⟨fun _ => Set.univ, fun _ s => ⟨s, le_refl s, trivial⟩, ?_⟩⟩
      intro G hG hqG
      exact hc _ (fun i hi => OMA_H_S.real hG.1 hqG i hi)
    · refine ⟨p, le_refl p, Or.inr ⟨fun n => {q | n ≤ q.bits.length}, fun n s => ?_, ?_⟩⟩
      · exact ⟨⟨s.bits ++ List.replicate n false⟩, List.prefix_append _ _, by simp⟩
      intro G hG hpG hx
      obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hU _ hx
      obtain ⟨q, hq, hlen⟩ := hG.2 (I.sup id + 1)
      have hlen' : I.sup id + 1 ≤ q.bits.length := hlen
      obtain ⟨r, hr, h1, h2⟩ := hG.1.2.2 hpG hq
      apply h
      refine ⟨r, h1, fun x hxr => hsub ?_⟩
      intro a ha
      have ha' : a ≤ I.sup id := Finset.le_sup (f := id) ha
      have haq : a < q.bits.length := by omega
      have har : a < r.bits.length :=
        lt_of_lt_of_le haq (List.IsPrefix.length_le (show q.bits <+: r.bits from h2))
      have : x a = cohenReal G a := by
        rw [hxr a har, OMA_H_S.real hG.1 hr a har]
      rw [this]
      exact (hu a ha).2
