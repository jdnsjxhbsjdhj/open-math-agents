import OMAReductions.R_Erdos155_erdos_155_R2

namespace OMA.R_Erdos155_erdos_155_R2_H2_R1

private theorem pair (S : Finset ℕ) (h : 1 < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a < b := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, ha, b, hb, hlt⟩
  · exact ⟨b, hb, a, ha, hgt⟩

/-- Translation of a Sidon set in any interval of length N preserves its size. -/
def H1 : Prop :=
  ∀ t N : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.Icc (t + 1) (N + t) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a + b = c + d → a = c ∨ a = d) →
    ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 N ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d → a = c ∨ a = d) ∧
      B.card = S.card

/-- For a fixed pair of marks at each end with unequal gaps, a ruler with
unique positive differences can eventually lose one mark and fit in N positions.
The threshold may depend on all four offsets. -/
def H2 : Prop :=
  ∀ k a b c d : ℕ, 1 ≤ a → a < b → b ≤ k → 1 ≤ c → c < d → d ≤ k →
    b - a ≠ d - c →
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (N + k) →
      a ∈ A → b ∈ A → N + c ∈ A → N + d ∈ A →
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
        y < x → w < z → x - y = z - w → x = z) →
      ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 N ∧
        (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B, x + y = z + w → x = z ∨ x = w) ∧
        A.card ≤ B.card + 1

theorem main : H1 → H2 → OMA.R_Erdos155_erdos_155_R2.H2 := by
  intro shift fixed k hk
  let P := Fin (k+1) × Fin (k+1) × Fin (k+1) × Fin (k+1)
  have uniform : ∀ p : P, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (N+k) →
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A, x + y = z + w → x = z ∨ x = w) →
      let a := p.1.val
      let b := p.2.1.val
      let c := p.2.2.1.val
      let d := p.2.2.2.val
      1 ≤ a → a < b → 1 ≤ c → c < d → b-a ≠ d-c →
      a ∈ A → b ∈ A → N+c ∈ A → N+d ∈ A →
      ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 N ∧
        (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B, x + y = z + w → x = z ∨ x = w) ∧
        A.card ≤ B.card + 1 := by
    rintro ⟨a,b,c,d⟩
    dsimp only
    by_cases h : 1 ≤ a.val ∧ a.val < b.val ∧ 1 ≤ c.val ∧ c.val < d.val ∧
        b.val-a.val ≠ d.val-c.val
    · obtain ⟨ha,hb,hc,hd,he⟩ := h
      obtain ⟨M,hm⟩ := fixed k a b c d ha hb (by omega) hc hd (by omega) he
      refine ⟨M, ?_⟩
      intro N hn A sub sid _ _ _ _ _ ma mb mc md
      apply hm N hn A sub ma mb mc md
      intro x hx y hy z hz w hw hyx hwz eq
      exact (sid x hx w hw z hz y hy (by omega)).resolve_right (by omega)
    · refine ⟨0, ?_⟩
      intro N hn A sub sid ha hb hc hd he
      exact (h ⟨ha,hb,hc,hd,he⟩).elim
  choose M hm using uniform
  refine ⟨max k (Finset.univ.sup M), ?_⟩
  intro N hn A sub tail sid
  have kn := (max_le_iff.mp hn).1
  by_cases left : 1 < (A.filter (fun x => x ≤ k)).card
  · obtain ⟨a,ma,b,mb,ab⟩ := pair _ left
    obtain ⟨u,mu,v,mv,uv⟩ := pair _ tail
    obtain ⟨ha,ak⟩ := Finset.mem_filter.mp ma
    obtain ⟨hb,bk⟩ := Finset.mem_filter.mp mb
    obtain ⟨hu,nu⟩ := Finset.mem_filter.mp mu
    obtain ⟨hv,nv⟩ := Finset.mem_filter.mp mv
    have al := (Finset.mem_Icc.mp (sub ha)).1
    have vk := (Finset.mem_Icc.mp (sub hv)).2
    let p : P := (⟨a,by omega⟩,⟨b,by omega⟩,⟨u-N,by omega⟩,⟨v-N,by omega⟩)
    have bound : M p ≤ N :=
      (Finset.le_sup (f := M) (Finset.mem_univ p)).trans (max_le_iff.mp hn).2
    have gap : b-a ≠ (v-N)-(u-N) := by
      intro eq
      have := sid b hb u hu a ha v hv (by omega)
      omega
    exact hm p N bound A sub sid al ab (by dsimp [p]; omega) (by dsimp [p]; omega)
      gap ha hb (by dsimp [p]; rwa [Nat.add_sub_of_le nu.le])
      (by dsimp [p]; rwa [Nat.add_sub_of_le nv.le])
  · let S := A.filter (fun x => ¬ x ≤ k)
    have incl : S ⊆ A := Finset.filter_subset _ _
    have interval : S ⊆ Finset.Icc (k+1) (N+k) := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2,
        (Finset.mem_Icc.mp (sub (incl hx))).2⟩
    obtain ⟨B,subB,sidB,card⟩ := shift k N S interval
      (fun x hx y hy z hz w hw => sid x (incl hx) y (incl hy) z (incl hz) w (incl hw))
    refine ⟨B,subB,sidB,?_⟩
    have sum := Finset.card_filter_add_card_filter_not (s := A) (fun x => x ≤ k)
    unfold S at card
    omega

end OMA.R_Erdos155_erdos_155_R2_H2_R1
