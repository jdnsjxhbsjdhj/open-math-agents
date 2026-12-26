import OMAReductions.R_mo_21520_R3

-- Reduction mo-21520.R3.H2.R1 of step mo-21520.R3.H2
-- Credit: @qixingyiguan

namespace OMA.R_mo_21520_R3_H2_R1

/-!
For fixed w,d,r the parameter t in the binomial weights is unbounded.
We reduce this to a finite range and a separate unweighted obstruction.
The latter should follow by taking a path constant at i until r*i
and then increasing as fast as possible to d. If covered, use r-1
copies of its cover with a row violating cut i in the mixed condition.
-/

open scoped Classical

private lemma ratio {t d N i j : ℕ} (hn : 1 ≤ N) (big : d * (N+1) < t)
    (hi : i ≤ d) (hj : j < i) : N * t.choose j ≤ t.choose i := by
  have step (a : ℕ) (ha : a < d) : N * t.choose a ≤ t.choose (a+1) := by
    have hmul := Nat.mul_le_mul_right N (show a+1 ≤ d by omega)
    have room : (a+1)*N ≤ t-a := by
      rw [Nat.mul_add, Nat.mul_one] at big
      omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos a)
    rw [Nat.choose_succ_right_eq]
    calc
      N * t.choose a * (a+1) = t.choose a * ((a+1)*N) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ room
  have grow : ∀ k, j+1 ≤ k → k ≤ d → N * t.choose j ≤ t.choose k := by
    intro k hk
    induction hk with
    | refl => exact fun h => step j h
    | @step k _ ih =>
      intro h
      exact (ih (by omega)).trans ((Nat.le_mul_of_pos_left _ hn).trans (step k h))
  exact grow i hj hi

private lemma pay {α : Type} [Fintype α] [DecidableEq α] (D T : Finset α)
    (a : α → ℕ) (t d i : ℕ) (hi : i ≤ d)
    (big : d * (Fintype.card α + 1) < t)
    (low : ∀ f ∈ D \ T, a f < i)
    (q : α) (hq : q ∈ T \ D) (top : a q = i) :
    (∑ f ∈ D, t.choose (a f)) ≤ ∑ f ∈ T, t.choose (a f) := by
  apply Finset.sum_sdiff_le_sum_sdiff.mp
  have hn : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨q⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun f => t.choose (a f))
    (fun _ _ => Nat.zero_le _) hq)
  rw [top]
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _f ∈ D \ T, t.choose i :=
      Finset.sum_le_sum fun f hf => ratio hn big hi (low f hf)
    _ = (D \ T).card * t.choose i := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_univ _)

/-- At any feasible cut there is an uncovered path in its top initial layer.
No weights, antichain condition or saturation are needed here. -/
def H1 : Prop :=
  ∀ w d r : ℕ, 3 ≤ r → 1 ≤ d → 2*d+r < w+3 → w < r*d →
    let walk := fun f : Fin (w+1) → Fin (d+1) =>
      (f (Fin.last w)).val = d ∧
      ∀ j : Fin w, (f j.castSucc).val ≤ (f j.succ).val ∧
        (f j.succ).val ≤ (f j.castSucc).val + 1
    ∀ M : Finset (Fin (w+1) → Fin (d+1)),
      (∀ f ∈ M, walk f) →
      (∀ b : Fin r → Fin (w+1) → Fin (d+1), (∀ j, b j ∈ M) →
        ∃ m : Fin (w+1), (∑ j, (b j m).val) ≤ m.val) →
      ∀ i : ℕ, ∀ hi : r*i ≤ w,
        (∃ g ∈ M, (g ⟨r*i,by omega⟩).val ≤ i) →
        (∃ g ∈ M, i < (g ⟨r*i,by omega⟩).val) →
        ∃ q, walk q ∧ (q 0).val = i ∧ (q ⟨r*i,by omega⟩).val ≤ i ∧
          ∀ f ∈ M, ¬ q ≤ f

/-- Only finitely many weights for each fixed path space and arity. -/
def H2 : Prop :=
  ∀ w d r t : ℕ, 3 ≤ r → 1 ≤ t → 1 ≤ d →
    2*d+r < w+3 → w < r*d → t ≤ d * ((d+1)^(w+1) + 1) →
    let path := fun f : Fin (w+1) → Fin (d+1) =>
      (f 0).val ≤ t ∧ (f (Fin.last w)).val = d ∧
      ∀ j : Fin w, (f j.castSucc).val ≤ (f j.succ).val ∧
        (f j.succ).val ≤ (f j.castSucc).val + 1
    ∀ M : Finset (Fin (w+1) → Fin (d+1)),
      (∀ f ∈ M, path f) →
      (∀ f ∈ M, ∀ g ∈ M, f ≤ g → f = g) →
      (∀ s ≤ r, ∀ b : Fin s → Fin (w+1) → Fin (d+1), (∀ i, b i ∈ M) →
        ∃ m : Fin (w+1), r-s + ∑ i, (b i m).val ≤ m.val) →
      (∀ i : ℕ, ∀ hi : r*i ≤ w,
        ∃ f ∈ M, i < (f ⟨r*i,by omega⟩).val) →
      (∀ q, path q → (∀ f ∈ M, ¬ q ≤ f) →
        ∃ (b : Fin r → Fin (w+1) → Fin (d+1)) (z : Fin r),
          (∀ j, b j ∈ M) ∧ ∀ m : Fin (w+1),
            m.val < (q m).val + ∑ j ∈ Finset.univ.erase z, (b j m).val) →
      ∃ i : ℕ, ∃ hi : r*i ≤ w,
        (∑ f ∈ Finset.univ.filter (fun f : Fin (w+1) → Fin (d+1) =>
          path f ∧ ∃ g ∈ M, f ≤ g), t.choose (f 0).val) ≤
        ∑ f ∈ Finset.univ.filter (fun f : Fin (w+1) → Fin (d+1) =>
          path f ∧ (f ⟨r*i,by omega⟩).val ≤ i), t.choose (f 0).val

theorem main : H1 → H2 → OMA.R_mo_21520_R3.H2 := by
  intro gap bounded w d r t hr ht hd wide tight
  by_cases small : t ≤ d * ((d+1)^(w+1) + 1)
  · exact bounded w d r t hr ht hd wide tight small
  intro path M valid _anti mixed barrier _sat
  have rows (b : Fin r → Fin (w+1) → Fin (d+1)) (hb : ∀ j, b j ∈ M) :
      ∃ m : Fin (w+1), (∑ j, (b j m).val) ≤ m.val := by
    simpa only [Nat.sub_self, zero_add] using mixed r le_rfl b hb
  have mono (g) (hg : g ∈ M) : Monotone g :=
    Fin.monotone_iff_le_succ.mpr fun j => ( (valid g hg).2.2 j).1
  have rep (g) (hg : g ∈ M) : ∃ m : Fin (w+1), r * (g m).val ≤ m.val := by
    obtain ⟨m,hm⟩ := rows (fun _ => g) (fun _ => hg)
    exact ⟨m,by simpa using hm⟩
  choose! m hm using rep
  obtain ⟨g₀,h₀,_⟩ := barrier 0 (by simp)
  obtain ⟨G,hG,hmax⟩ := M.exists_max_image (fun g => (g (m g)).val) ⟨g₀,h₀⟩
  let i := (G (m G)).val
  have hi : r*i ≤ w := (hm G hG).trans (Nat.le_of_lt_succ (m G).isLt)
  let c : Fin (w+1) := ⟨r*i,by omega⟩
  have good : (G c).val ≤ i := mono G hG (show c ≤ m G from hm G hG)
  obtain ⟨q,hq,top,cut,miss⟩ := gap w d r hr hd wide tight M
    (fun f hf => (valid f hf).2) rows i hi ⟨G,hG,good⟩ (barrier i hi)
  have idim : i ≤ d := Nat.le_of_lt_succ (G (m G)).isLt
  have dt : d ≤ t := by
    have aux := Nat.le_mul_of_pos_right d (Nat.succ_pos ((d+1)^(w+1)))
    exact aux.trans (lt_of_not_ge small).le
  refine ⟨i,hi,?_⟩
  apply pay _ _ (fun f : Fin (w+1) → Fin (d+1) => (f 0).val) t d i idim
    (by simpa only [Fintype.card_fun, Fintype.card_fin] using lt_of_not_ge small) _ q _ top
  · intro f hf
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨pf,g,hg,fg⟩ := (Finset.mem_filter.mp mem).2
    have up : (f 0).val ≤ (g (m g)).val :=
      le_trans (show (f 0).val ≤ (g 0).val from fg 0)
        (show (g 0).val ≤ (g (m g)).val from mono g hg (Fin.zero_le _))
    have mx : (g (m g)).val ≤ i := hmax g hg
    by_contra! high
    have same : (g (m g)).val = i := le_antisymm mx (high.trans up)
    have cm : c ≤ m g := by
      have h := hm g hg
      rw [same] at h
      exact h
    exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pf,
      show (f c).val ≤ i from le_trans (show (f c).val ≤ (g (m g)).val from
        (fg c).trans (mono g hg cm)) mx⟩)
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨top.le.trans (idim.trans dt),hq⟩,cut⟩,?_⟩
    intro mem
    obtain ⟨g,hg,le⟩ := (Finset.mem_filter.mp mem).2.2
    exact miss g hg le

end OMA.R_mo_21520_R3_H2_R1
