import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1

/-!
A necessary condition at n = 30719 for the identity-plus-transpositions
case of Fang and Xia, Conjecture 4.1. Normalize a center to the identity.
Counting the 3-cycles modulo four then constrains the missing neighbors
in the odd class of cycle type (3,2). Eliminate all odd indicator variables
by taking two steps in the transposition graph.
-/

-- Credit: @kumagi

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1

open OMA.S_arxiv_2506_00360 Finset Equiv Perm

/-- Local cycle calculation. Away from the punctured radius-two ball,
a center of type (3,2) should cover one 3-cycle, a 4-cycle should
cover four, and all other centers should cover none. -/
def H1 : Prop := by
  classical
  exact
    let S := univ.filter (fun g : SymmetricGroup 30719 =>
      g ∈ insert 1 (transpositions 30719))
    ∀ g : SymmetricGroup 30719,
      (∀ a ∈ S, ∀ b ∈ S, a*g = b → g = 1) →
      (∑ a ∈ S, if (a*g).cycleType = {3} then 1 else 0) ≡
        (if g.cycleType = {2,3} then 1 else 0) [MOD 4]

/-- Binary feasibility on the even permutations. The last condition
counts type (3,2) permutations with no selected neighbor, modulo four. -/
def H2 : Prop := by
  classical
  exact
    let T := univ.filter (fun g : SymmetricGroup 30719 => g ∈ transpositions 30719)
    ¬ ∃ f : SymmetricGroup 30719 → ℕ, f 1 = 1 ∧
      (∀ g, f g ≤ 1) ∧ (∀ g, sign g ≠ 1 → f g = 0) ∧
      (∀ g, sign g = 1 →
        (∑ a ∈ T, ∑ b ∈ T, f (b*(a*g))) + 1 = T.card + f g) ∧
      (∑ g : SymmetricGroup 30719, if g.cycleType = {2,3}
        then 1 - (∑ a ∈ T, f (a*g)) else 0) ≡ 2 [MOD 4]

theorem normalize {G : Type} [Group G] (S : Finset G)
    (inv : ∀ a ∈ S, a * a = 1) (Y : Set G)
    (tile : ∀ g : G, ∃! p : G × G, p.1 ∈ S ∧ p.2 ∈ Y ∧ p.1*p.2 = g) :
    ∃ F : G → ℕ, F 1 = 1 ∧ (∀ g, F g ≤ 1) ∧
      (∀ g, (∑ a ∈ S, F (a*g)) = 1) ∧
      ∀ g, F g ≠ 0 → ∀ a ∈ S, ∀ b ∈ S, a*g = b → g = 1 := by
  classical
  obtain ⟨⟨_,y⟩,⟨_,hy,_⟩,_⟩ := tile 1
  let F : G → ℕ := fun g => if g*y ∈ Y then 1 else 0
  refine ⟨F, by simp [F,hy], fun g => by unfold F; split <;> decide, ?_, ?_⟩
  · intro g
    obtain ⟨⟨a,z⟩,⟨ha,hz,eq⟩,unique⟩ := tile (g*y)
    change a*z = g*y at eq
    have az : a*g*y = z := by rw [mul_assoc, ← eq, ← mul_assoc, inv a ha, one_mul]
    rw [sum_eq_single_of_mem a ha]
    · simp [F,az,hz]
    · intro b hb ne
      have no : b*g*y ∉ Y := by
        intro mem
        have p := unique (b,b*g*y) ⟨hb,mem,by
          change b*(b*g*y) = g*y
          rw [← mul_assoc, ← mul_assoc, inv b hb, one_mul]⟩
        exact ne (congrArg Prod.fst p)
      simp [F,no]
  · intro g hg a ha b hb ab
    have gy : g*y ∈ Y := by simpa [F] using hg
    obtain ⟨p,_,unique⟩ := tile (b*y)
    have e := (unique (a,g*y) ⟨ha,gy,by
      change a*(g*y) = b*y
      rw [← mul_assoc,ab]⟩).trans (unique (b,y) ⟨hb,hy,rfl⟩).symm
    have h : g*y = y := congrArg Prod.snd e
    exact mul_right_cancel (h.trans (one_mul y).symm)

theorem incidence {G : Type} [Group G] [Fintype G] (S : Finset G)
    (inv : ∀ a ∈ S, a*a = 1) (F D : G → ℕ)
    (cover : ∀ g, (∑ a ∈ S, F (a*g)) = 1) :
    (∑ g, F g * (∑ a ∈ S, D (a*g))) = ∑ g, D g := by
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ a ∈ S, ∑ g, F (a*g) * D g := by
      apply sum_congr rfl
      intro a ha
      apply Fintype.sum_equiv (Equiv.mulLeft a)
      intro g
      change F g * D (a*g) = F (a*(a*g)) * D (a*g)
      rw [← mul_assoc, inv a ha, one_mul]
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul, cover, one_mul]

theorem three :
    (∑ g : SymmetricGroup 30719, if g.cycleType = {3} then 1 else 0) ≡ 2 [MOD 4] := by
  rw [sum_boole, Nat.cast_id, card_of_cycleType_singleton (by decide : 2 ≤ 3)
    (by rw [Fintype.card_fin]; decide), Fintype.card_fin]
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide

theorem eliminate {n : ℕ} (T : Finset (SymmetricGroup n))
    (neg : ∀ a ∈ T, sign a = -1) (F : SymmetricGroup n → ℕ)
    (h1 : F 1 = 1) (hb : ∀ g, F g ≤ 1)
    (cover : ∀ g, F g + (∑ a ∈ T, F (a*g)) = 1)
    (holes : (∑ g : SymmetricGroup n, if g.cycleType = {2,3} then F g else 0) ≡ 2 [MOD 4]) :
    ∃ f : SymmetricGroup n → ℕ, f 1 = 1 ∧
      (∀ g, f g ≤ 1) ∧ (∀ g, sign g ≠ 1 → f g = 0) ∧
      (∀ g, sign g = 1 →
        (∑ a ∈ T, ∑ b ∈ T, f (b*(a*g))) + 1 = T.card + f g) ∧
      (∑ g : SymmetricGroup n, if g.cycleType = {2,3}
        then 1 - (∑ a ∈ T, f (a*g)) else 0) ≡ 2 [MOD 4] := by
  let f := fun g : SymmetricGroup n => if sign g = 1 then F g else 0
  have odd (g : SymmetricGroup n) (hg : sign g = -1) :
      F g + (∑ a ∈ T, f (a*g)) = 1 := by
    refine Eq.trans (congrArg (F g + ·) (sum_congr rfl ?_)) (cover g)
    intro a ha
    simp [f, Perm.sign_mul, neg a ha, hg]
  refine ⟨f, by simp [f,h1], fun g => by unfold f; split; exact hb g; decide,
    fun g h => if_neg h, ?_, ?_⟩
  · intro g hg
    have h : (∑ a ∈ T, (F (a*g) + ∑ b ∈ T, f (b*(a*g)))) = T.card := by
      calc
        _ = ∑ _a ∈ T, 1 := by
          apply sum_congr rfl
          intro a ha
          exact odd _ (by rw [Perm.sign_mul, neg a ha, hg, mul_one])
        _ = _ := by simp
    rw [sum_add_distrib] at h
    have he : f g = F g := if_pos hg
    rw [he]
    have := cover g
    omega
  · refine Nat.ModEq.trans (Nat.ModEq.sum ?_) holes
    intro g _
    split
    · rename_i hg
      have ho : sign g = -1 := by
        rw [sign_of_cycleType, hg]
        decide
      have := odd g ho
      unfold Nat.ModEq
      omega
    · rfl

open scoped Classical in
theorem reduceAt (n : ℕ)
    (total : (∑ g : SymmetricGroup n, if g.cycleType = {3} then 1 else 0) ≡ 2 [MOD 4])
    (counts :
    let S := univ.filter (fun g : SymmetricGroup n =>
      g ∈ insert 1 (transpositions n))
    ∀ g : SymmetricGroup n,
      (∀ a ∈ S, ∀ b ∈ S, a*g = b → g = 1) →
      (∑ a ∈ S, if (a*g).cycleType = {3} then 1 else 0) ≡
        (if g.cycleType = {2,3} then 1 else 0) [MOD 4])
    (impossible :
    let T := univ.filter (fun g : SymmetricGroup n => g ∈ transpositions n)
    ¬ ∃ f : SymmetricGroup n → ℕ, f 1 = 1 ∧
      (∀ g, f g ≤ 1) ∧ (∀ g, sign g ≠ 1 → f g = 0) ∧
      (∀ g, sign g = 1 →
        (∑ a ∈ T, ∑ b ∈ T, f (b*(a*g))) + 1 = T.card + f g) ∧
      (∑ g : SymmetricGroup n, if g.cycleType = {2,3}
        then 1 - (∑ a ∈ T, f (a*g)) else 0) ≡ 2 [MOD 4])
    (Y : Set (SymmetricGroup n))
    (tile : ∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
      ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1*ty.2 = g) : False := by
  let T := univ.filter (fun g : SymmetricGroup n => g ∈ transpositions n)
  let S := univ.filter (fun g : SymmetricGroup n =>
    g ∈ insert 1 (transpositions n))
  have neg : ∀ a ∈ T, sign a = -1 := by
    intro a ha
    obtain ⟨i,j,hij,rfl⟩ := (mem_filter.mp ha).2
    exact sign_swap hij
  have no : 1 ∉ T := by
    intro h
    have e := neg 1 h
    rw [map_one] at e
    exact (by decide : (1 : ℤˣ) ≠ -1) e
  have inv : ∀ a ∈ S, a*a = 1 := by
    intro a ha
    rcases (mem_filter.mp ha).2 with rfl | ⟨i,j,_,rfl⟩
    · exact one_mul _
    · exact swap_mul_self i j
  obtain ⟨F, h1, hb, cover, sep⟩ := normalize S inv Y (by
    intro g
    simpa only [S, mem_filter, mem_univ, true_and] using tile g)
  apply impossible
  apply eliminate T neg F h1 hb
  · intro g
    have eq : S = insert 1 T := by
      ext x
      simp [S,T]
    simpa only [eq, sum_insert no, one_mul] using cover g
  · let D := fun g : SymmetricGroup n => if g.cycleType = {3} then 1 else 0
    have tot : (∑ g, F g * (∑ a ∈ S, D (a*g))) ≡ 2 [MOD 4] := by
      rw [incidence S inv F D cover]
      exact total
    refine Nat.ModEq.trans (Nat.ModEq.sum ?_) tot
    intro g _
    by_cases h : F g = 0
    · simp [h, Nat.ModEq]
    have c := (counts g (sep g h)).symm
    have p := (Nat.ModEq.refl (F g)).mul c
    simpa only [D, mul_ite, mul_one, mul_zero] using p

theorem main : H1 → H2 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
  classical
  rintro counts impossible _ _ ⟨Y,tile,_⟩
  exact reduceAt 30719 three counts impossible Y tile

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1
