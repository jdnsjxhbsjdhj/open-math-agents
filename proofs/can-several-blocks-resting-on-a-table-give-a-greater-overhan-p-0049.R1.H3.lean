import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1

namespace OMA.Grow

open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049
open Finset

/-- An assembly of `n` blocks whose bottom row consists of `m` blocks with centres `c`, total
loads `W` and first moments `Q`. All higher blocks are balanced. Some centre is at least `z`. -/
def Open (n m : ℕ) (z : ℝ) (c W Q : Fin m → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℝ) (l : ι → ℕ) (F p : ι → ι → ℝ) (R r : ι → Fin m → ℝ),
    Fintype.card ι + m = n ∧
    (∀ i, 2 ≤ l i ∧ l i ≤ n) ∧
    (∀ i j, i ≠ j → l i = l j → 1 ≤ |x i - x j|) ∧
    (∀ s t, s ≠ t → 1 ≤ |c s - c t|) ∧
    ((∃ i, z ≤ x i) ∨ ∃ s, z ≤ c s) ∧
    (∀ i j, 0 ≤ F i j) ∧ (∀ i s, 0 ≤ R i s) ∧
    (∀ i j, F i j ≠ 0 → l i = l j + 1 ∧ p i j ∈ Set.Icc (x i - 1/2) (x i + 1/2) ∧
      p i j ∈ Set.Icc (x j - 1/2) (x j + 1/2)) ∧
    (∀ i s, R i s ≠ 0 → l i = 2 ∧ r i s ∈ Set.Icc (x i - 1/2) (x i + 1/2) ∧
      r i s ∈ Set.Icc (c s - 1/2) (c s + 1/2)) ∧
    (∀ i, ∑ j, F i j + ∑ s, R i s = 1 + ∑ k, F k i) ∧
    (∀ i, ∑ j, F i j * p i j + ∑ s, R i s * r i s = x i + ∑ k, F k i * p k i) ∧
    (∀ s, W s = 1 + ∑ k, R k s) ∧ (∀ s, Q s = c s + ∑ k, R k s * r k s)

/-- Translate an assembly. -/
lemma shift {n m : ℕ} {z : ℝ} {c W Q : Fin m → ℝ} (h : Open n m z c W Q) (a : ℝ) :
    Open n m (z + a) (fun s => c s + a) W (fun s => Q s + W s * a) := by
  obtain ⟨ι,_,x,l,F,p,R,r,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := h
  refine ⟨ι,inferInstance,fun i => x i + a,l,F,fun i j => p i j + a,R,fun i s => r i s + a,
    h1,h2,?_,?_,?_,h6,h7,?_,?_,h10,?_,h12,?_⟩
  · intro i j ij e
    simpa using h3 i j ij e
  · intro i j ij
    simpa using h4 i j ij
  · rcases h5 with ⟨i,h⟩ | ⟨i,h⟩
    · exact Or.inl ⟨i,by linarith⟩
    · exact Or.inr ⟨i,by linarith⟩
  · intro i j hf
    obtain ⟨u,⟨v1,v2⟩,w1,w2⟩ := h8 i j hf
    exact ⟨u,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · intro i j hf
    obtain ⟨u,⟨v1,v2⟩,w1,w2⟩ := h9 i j hf
    exact ⟨u,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · intro i
    have e := h11 i
    have e' := congrArg (· * a) (h10 i)
    simp only [mul_add,add_mul,sum_add_distrib,← sum_mul] at e' ⊢
    linarith
  · intro s
    have e := h13 s
    have e' := h12 s
    simp only [mul_add,sum_add_distrib,← sum_mul]
    rw [e,e']
    ring

/-- Put a new bottom row under an assembly. Contact forces are `f`, their moments are `g`. -/
lemma step {n m m' : ℕ} {z : ℝ} {c W Q : Fin m → ℝ} (h : Open n m z c W Q) (hm : 1 ≤ m')
    (c' W' Q' : Fin m' → ℝ) (f g : Fin m → Fin m' → ℝ)
    (sp : ∀ s t, s ≠ t → 1 ≤ |c' s - c' t|)
    (f0 : ∀ s t, 0 ≤ f s t)
    (up : ∀ s t, f s t * (c s - 1/2) ≤ g s t ∧ g s t ≤ f s t * (c s + 1/2))
    (dn : ∀ s t, f s t * (c' t - 1/2) ≤ g s t ∧ g s t ≤ f s t * (c' t + 1/2))
    (ws : ∀ s, ∑ t, f s t = W s) (qs : ∀ s, ∑ t, g s t = Q s)
    (we : ∀ t, W' t = 1 + ∑ s, f s t) (qe : ∀ t, Q' t = c' t + ∑ s, g s t) :
    Open (n + m') m' z c' W' Q' := by
  obtain ⟨ι,_,x,l,F,p,R,r,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := h
  have fg : ∀ s t, f s t * (g s t / f s t) = g s t := by
    intro s t
    by_cases hf : f s t = 0
    · have a := up s t
      rw [hf] at a ⊢
      linarith [a.1,a.2]
    · field_simp
  have mid : ∀ a u v : ℝ, 0 ≤ a → a ≠ 0 → a * (v - 1/2) ≤ u ∧ u ≤ a * (v + 1/2) →
      u / a ∈ Set.Icc (v - 1/2) (v + 1/2) := by
    intro a u v a0 a1 ⟨e1,e2⟩
    have ap : 0 < a := lt_of_le_of_ne a0 (Ne.symm a1)
    exact ⟨by rw [le_div_iff₀ ap]; linarith,by rw [div_le_iff₀ ap]; linarith⟩
  refine ⟨ι ⊕ Fin m,inferInstance,Sum.elim x c,Sum.elim (fun i => l i + 1) (fun _ => 2),
    Sum.elim (fun i => Sum.elim (F i) (R i)) (fun _ _ => 0),
    Sum.elim (fun i => Sum.elim (p i) (r i)) (fun _ _ => 0),
    Sum.elim (fun _ _ => 0) f,
    Sum.elim (fun _ _ => 0) (fun s t => g s t / f s t),?_,?_,?_,sp,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [h1]
  · rintro (i | s)
    · have := h2 i
      simp only [Sum.elim_inl]
      omega
    · have := s.pos
      simp only [Sum.elim_inr]
      omega
  · rintro (i | s) (j | t) ij e
    · simp only [Sum.elim_inl] at e ⊢
      exact h3 i j (fun h => ij (by rw [h])) (by omega)
    · have := h2 i
      simp only [Sum.elim_inl,Sum.elim_inr] at e
      omega
    · have := h2 j
      simp only [Sum.elim_inl,Sum.elim_inr] at e
      omega
    · exact h4 s t (fun h => ij (by rw [h]))
  · rcases h5 with ⟨i,h⟩ | ⟨i,h⟩
    · exact Or.inl ⟨Sum.inl i,h⟩
    · exact Or.inl ⟨Sum.inr i,h⟩
  · rintro (i | s) (j | t)
    · exact h6 i j
    · exact h7 i t
    · exact le_rfl
    · exact le_rfl
  · rintro (i | s) t
    · exact le_rfl
    · exact f0 s t
  · rintro (i | s) (j | t) hf
    · obtain ⟨a,b⟩ := h8 i j hf
      exact ⟨by simp only [Sum.elim_inl]; omega,b⟩
    · obtain ⟨a,b⟩ := h9 i t hf
      exact ⟨by simp only [Sum.elim_inl,Sum.elim_inr]; omega,b⟩
    · exact (hf rfl).elim
    · exact (hf rfl).elim
  · rintro (i | s) t hf
    · exact (hf rfl).elim
    · exact ⟨rfl,mid _ _ _ (f0 s t) hf (up s t),mid _ _ _ (f0 s t) hf (dn s t)⟩
  · rintro (i | s)
    · simpa [Fintype.sum_sum_type] using h10 i
    · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero,zero_add]
      rw [ws,h12]
  · rintro (i | s)
    · simpa [Fintype.sum_sum_type] using h11 i
    · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero,zero_add,
        zero_mul,fg]
      rw [qs,h13]
  · intro t
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const_zero,zero_add]
    exact we t
  · intro t
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const_zero,zero_add,zero_mul,fg]
    exact qe t

/-- A single base stack of `n` blocks, moved so that the table reaction acts at `0`. -/
def One (n : ℕ) (z : ℝ) : Prop :=
  ∃ c : ℝ, -1/2 ≤ c ∧ c ≤ 1/2 ∧ Open n 1 z (fun _ => c) (fun _ => n) (fun _ => 0)

lemma close {n : ℕ} {z c q : ℝ} (hn : 0 < n)
    (h : Open n 1 z (fun _ => c) (fun _ => n) (fun _ => q))
    (lo : n * (c - 1/2) ≤ q) (hi : q ≤ n * (c + 1/2)) : One n (z - q / n) := by
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have e1 : c - 1/2 ≤ q / n := by rw [le_div_iff₀ np]; linarith
  have e2 : q / n ≤ c + 1/2 := by rw [div_le_iff₀ np]; linarith
  have k := shift h (-(q/n))
  refine ⟨c + -(q/n),by linarith,by linarith,?_⟩
  have z0 : q + (n:ℝ) * -(q/n) = 0 := by field_simp; ring
  simp only [z0] at k
  exact k

/-- One new block below gains `1/(2(n+1))`. -/
lemma one_block {n : ℕ} {z : ℝ} (h : One n z) : One (n+1) (z + (1/2) / ((n:ℝ)+1)) := by
  obtain ⟨c,c1,c2,h⟩ := h
  have np : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have k := step h le_rfl (fun _ => -1/2) (fun _ => ((n+1:ℕ):ℝ)) (fun _ => -1/2) (fun _ _ => n)
    (fun _ _ => 0) (fun s t st => (st (Subsingleton.elim s t)).elim) (fun _ _ => np)
    (fun _ _ => ⟨by nlinarith,by nlinarith⟩) (fun _ _ => ⟨by nlinarith,by nlinarith⟩)
    (fun _ => by simp) (fun _ => by simp) (fun _ => by push_cast; simp; ring) (fun _ => by simp)
  have k' := close (Nat.succ_pos n) k (by push_cast; nlinarith) (by push_cast; nlinarith)
  convert k' using 1
  push_cast
  ring

/-- Realise an assembly as a stack in the sense of the problem. -/
lemma finish {n : ℕ} {z : ℝ} (hn : 0 < n) (h : One n z) :
    ∃ t : Stack n, IsBalanced t ∧ HasSingleBase t ∧ z + 1/2 ≤ overhang hn t := by
  obtain ⟨c,c1,c2,ι,_,x,l,F,p,R,r,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := h
  have hc : Fintype.card (ι ⊕ Fin 1) = n := by simp [h1]
  let e : Fin n ≃ ι ⊕ Fin 1 := (Fintype.equivFinOfCardEq hc).symm
  let X : ι ⊕ Fin 1 → ℝ := Sum.elim x (fun _ => c)
  let L : ι ⊕ Fin 1 → ℕ := Sum.elim l (fun _ => 1)
  let G : ι ⊕ Fin 1 → ι ⊕ Fin 1 → ℝ :=
    Sum.elim (fun i => Sum.elim (F i) (R i)) (fun _ _ => 0)
  let P : ι ⊕ Fin 1 → ι ⊕ Fin 1 → ℝ :=
    Sum.elim (fun i => Sum.elim (p i) (r i)) (fun _ _ => 0)
  let T : ι ⊕ Fin 1 → ℝ := Sum.elim (fun _ => 0) (fun _ => n)
  let t : Stack n := ⟨fun i => X (e i),fun i => L (e i)⟩
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have G0 : ∀ a b, 0 ≤ G a b := by
    rintro (i | s) (j | u)
    · exact h6 i j
    · exact h7 i u
    · exact le_rfl
    · exact le_rfl
  have T0 : ∀ a, 0 ≤ T a := by
    rintro (i | s)
    · exact le_rfl
    · exact np.le
  have contact : ∀ a b, G a b ≠ 0 → L a = L b + 1 ∧ P a b ∈ Set.Icc (X a - 1/2) (X a + 1/2) ∧
      P a b ∈ Set.Icc (X b - 1/2) (X b + 1/2) := by
    rintro (i | s) (j | u) hf
    · exact h8 i j hf
    · exact h9 i u hf
    · exact (hf rfl).elim
    · exact (hf rfl).elim
  have table : ∀ a, T a ≠ 0 → L a = 0 + 1 ∧ (0:ℝ) ∈ Set.Icc (X a - 1/2) (X a + 1/2) := by
    rintro (i | s) hf
    · exact (hf rfl).elim
    · exact ⟨rfl,by simp only [X,Sum.elim_inr]; linarith,by simp only [X,Sum.elim_inr]; linarith⟩
  have force : ∀ a, T a + ∑ b, G a b = 1 + ∑ k, G k a := by
    rintro (i | s)
    · simpa [T,G,Fintype.sum_sum_type] using h10 i
    · have := h12 s
      simp only [T,G,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero]
      exact this
  have moment : ∀ a, ∑ b, G a b * P a b = X a + ∑ k, G k a * P k a := by
    rintro (i | s)
    · simpa [T,G,P,X,Fintype.sum_sum_type] using h11 i
    · have := h13 s
      simp only [G,P,X,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero,
        zero_mul]
      exact this
  refine ⟨t,⟨⟨?_,?_⟩,fun i j => j.elim (T (e i)) (fun b => G (e i) (e b)),
    fun i j => j.elim 0 (fun b => P (e i) (e b)),?_,?_,?_,?_⟩,?_,?_⟩
  · intro i
    change 1 ≤ L (e i) ∧ L (e i) ≤ n
    rcases e i with j | s
    · have := h2 j
      simp only [L,Sum.elim_inl]
      omega
    · simp only [L,Sum.elim_inr]
      omega
  · intro i j ij
    change L (e i) = L (e j) → 1 ≤ |X (e i) - X (e j)|
    have ne : e i ≠ e j := fun h => ij (e.injective h)
    revert ne
    rcases e i with a | a <;> rcases e j with b | b
    · intro ne q
      exact h3 a b (fun h => ne (by rw [h])) q
    · intro ne q
      have := h2 a
      simp only [L,Sum.elim_inl,Sum.elim_inr] at q
      omega
    · intro ne q
      have := h2 b
      simp only [L,Sum.elim_inl,Sum.elim_inr] at q
      omega
    · intro ne
      exact (ne (by rw [Subsingleton.elim a b])).elim
  · rintro i (_ | b)
    · exact T0 _
    · exact G0 _ _
  · rintro i (_ | b) hf
    · obtain ⟨a,b⟩ := table (e i) hf
      exact ⟨a,b,le_refl (0:ℝ)⟩
    · exact contact (e i) (e b) hf
  · intro i
    rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [Equiv.sum_comp e (fun b => G (e i) b),Equiv.sum_comp e (fun b => G b (e i))]
    exact force (e i)
  · intro i
    rw [Fintype.sum_option]
    simp only [Option.elim,mul_zero,zero_add]
    rw [Equiv.sum_comp e (fun b => G (e i) b * P (e i) b),
      Equiv.sum_comp e (fun b => G b (e i) * P b (e i))]
    exact moment (e i)
  · refine ⟨e.symm (Sum.inr 0),?_,?_⟩
    · change L (e (e.symm (Sum.inr 0))) = 1
      rw [Equiv.apply_symm_apply]
      rfl
    · intro i hi
      change L (e i) = 1 at hi
      rw [Equiv.eq_symm_apply]
      revert hi
      rcases e i with a | a
      · intro hi
        have := h2 a
        simp only [L,Sum.elim_inl] at hi
        omega
      · intro _
        rw [Subsingleton.elim a 0]
  · have key : ∀ a, z ≤ X a → z + 1/2 ≤ overhang hn t := by
      intro a ha
      have := le_sup' (fun i => t.x i + 1/2) (mem_univ (e.symm a))
      have ex : t.x (e.symm a) = X a := by
        change X (e (e.symm a)) = X a
        rw [Equiv.apply_symm_apply]
      simp only [ex] at this
      unfold overhang
      linarith
    rcases h5 with ⟨i,h⟩ | ⟨i,h⟩
    · exact key (Sum.inl i) h
    · exact key (Sum.inr i) h

/-- Any balanced single base stack is such an assembly. -/
lemma start {n : ℕ} (hn : 0 < n) (s : Stack n) (hs : IsBalanced s) (hb : HasSingleBase s) :
    One n (overhang hn s - 1/2) := by
  obtain ⟨⟨hl,hx⟩,F,p,F0,hF,hf,hp⟩ := hs
  obtain ⟨b,b1,bu⟩ := hb
  have big : ∀ i, i ≠ b → 2 ≤ s.layer i := by
    intro i hi
    have := (hl i).1
    have : s.layer i ≠ 1 := fun h => hi (bu i h)
    omega
  have tn : ∀ i, i ≠ b → F i none = 0 := by
    intro i hi
    by_contra h
    have := (hF i none h).1
    have := big i hi
    simp only [supportLayer] at *
    omega
  have bs : ∀ j, F b (some j) = 0 := by
    intro j
    by_contra h
    have := (hF b (some j) h).1
    have := (hl j).1
    have := b1
    simp only [supportLayer] at *
    omega
  have total : F b none = n := by
    have a : ∑ i, ∑ j : Option (Fin n), F i j = ∑ i : Fin n, (1 + ∑ k, F k (some i)) :=
      sum_congr rfl fun i _ => hf i
    simp only [Fintype.sum_option,sum_add_distrib] at a
    rw [sum_comm (f := fun i j => F i (some j))] at a
    have c : ∑ i, F i none = F b none :=
      sum_eq_single b (fun i _ hi => tn i hi) (fun h => (h (mem_univ b)).elim)
    rw [c] at a
    simp at a
    linarith
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have cb := hF b none (by rw [total]; exact np.ne')
  obtain ⟨_,cb,cb0⟩ := cb
  simp only [supportInterval,Set.mem_Icc,Set.mem_Iic] at cb cb0
  have split : ∀ v : Fin n → ℝ, ∑ i, v i = v b + ∑ i : {i // i ≠ b}, v i := by
    intro v
    exact Fintype.sum_eq_add_sum_subtype_ne v b
  obtain ⟨u,_,hu⟩ := exists_mem_eq_sup' (s := (univ : Finset (Fin n))) ⟨⟨0,hn⟩,mem_univ _⟩
    (fun i => s.x i + 1/2)
  have hu' : overhang hn s = s.x u + 1/2 := hu
  have h : Open n 1 (overhang hn s - 1/2) (fun _ => s.x b) (fun _ => n)
      (fun _ => n * p b none) := by
    refine ⟨{i // i ≠ b},inferInstance,fun i => s.x i,fun i => s.layer i,
      fun i j => F i (some j),fun i j => p i (some j),fun i _ => F i (some b),
      fun i _ => p i (some b),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · have := Fintype.card_subtype_compl (fun i : Fin n => i = b)
      simp only [Fintype.card_fin,Fintype.card_unique] at this
      have e : Fintype.card {i // i ≠ b} = n - 1 := by
        simpa using this
      rw [e]
      omega
    · exact fun i => ⟨big i i.2,(hl i).2⟩
    · exact fun i j ij => hx i j (fun h => ij (Subtype.ext h))
    · exact fun i j ij => (ij (Subsingleton.elim i j)).elim
    · by_cases ub : u = b
      · exact Or.inr ⟨0,by rw [hu',ub]; linarith⟩
      · exact Or.inl ⟨⟨u,ub⟩,by rw [hu']; linarith⟩
    · exact fun i j => F0 i (some j)
    · exact fun i _ => F0 i (some b)
    · exact fun i j h => hF i (some j) h
    · intro i _ h
      obtain ⟨a,c⟩ := hF i (some b) h
      change s.layer i = s.layer b + 1 at a
      exact ⟨by change s.layer i = 2; omega,c⟩
    · intro i
      have a := hf i
      rw [Fintype.sum_option,tn i i.2,split (fun j => F i (some j)),split (fun j => F j (some i)),
        bs i] at a
      simp only [univ_unique,sum_singleton]
      linarith
    · intro i
      have a := hp i
      rw [Fintype.sum_option,tn i i.2,split (fun j => F i (some j) * p i (some j)),
        split (fun j => F j (some i) * p j (some i)),bs i] at a
      simp only [univ_unique,sum_singleton]
      linarith
    · intro _
      have a := hf b
      rw [Fintype.sum_option,split (fun j => F j (some b)),bs b] at a
      simp only [bs,sum_const_zero] at a
      linarith
    · intro _
      have a := hp b
      rw [Fintype.sum_option,split (fun j => F j (some b) * p j (some b)),bs b,total] at a
      simp only [bs,sum_const_zero,zero_mul] at a
      linarith
  have k := close hn h (by nlinarith [cb.2]) (by nlinarith [cb.1])
  have e : (n:ℝ) * p b none / n = p b none := by field_simp
  rw [e] at k
  obtain ⟨c,c1,c2,ι,i1,x,l,F',p',R,r,h1,h2,h3,h4,h5,h6⟩ := k
  refine ⟨c,c1,c2,ι,i1,x,l,F',p',R,r,h1,h2,h3,h4,?_,h6⟩
  rcases h5 with ⟨i,h⟩ | ⟨i,h⟩
  · exact Or.inl ⟨i,by linarith⟩
  · exact Or.inr ⟨i,by linarith⟩

end OMA.Grow

namespace OMA.Grow

lemma third {α : Type} (a b c : α) : (![a,b,c] : Fin 3 → α) 2 = c := rfl

lemma sum2 (f : Fin 2 → ℝ) : ∑ i, f i = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0,1} from rfl,Finset.sum_insert (by decide),
    Finset.sum_singleton]

lemma sum3 (f : Fin 3 → ℝ) : ∑ i, f i = f 0 + (f 1 + f 2) := by
  rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} from rfl,Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton]

lemma sp1 (c : Fin 1 → ℝ) : ∀ s t, s ≠ t → 1 ≤ |c s - c t| :=
  fun s t h => (h (Subsingleton.elim s t)).elim

lemma sp2 {a b : ℝ} (h : 1 ≤ a - b) :
    ∀ s t : Fin 2, s ≠ t → 1 ≤ |(![a,b] : Fin 2 → ℝ) s - (![a,b] : Fin 2 → ℝ) t| := by
  have h1 : 1 ≤ |a - b| := h.trans (le_abs_self _)
  have h2 : 1 ≤ |b - a| := by rwa [abs_sub_comm]
  intro s t st
  fin_cases s <;> fin_cases t <;> first | exact (st rfl).elim | exact h1 | exact h2

lemma sp3 {a b c : ℝ} (h : 1 ≤ a - b) (k : 1 ≤ b - c) :
    ∀ s t : Fin 3, s ≠ t → 1 ≤ |(![a,b,c] : Fin 3 → ℝ) s - (![a,b,c] : Fin 3 → ℝ) t| := by
  have h1 : 1 ≤ |a - b| := h.trans (le_abs_self _)
  have h2 : 1 ≤ |b - a| := by rwa [abs_sub_comm]
  have h3 : 1 ≤ |b - c| := k.trans (le_abs_self _)
  have h4 : 1 ≤ |c - b| := by rwa [abs_sub_comm]
  have h5 : 1 ≤ |a - c| := (by linarith : 1 ≤ a - c).trans (le_abs_self _)
  have h6 : 1 ≤ |c - a| := by rwa [abs_sub_comm]
  intro s t st
  fin_cases s <;> fin_cases t <;>
    first | exact (st rfl).elim | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

/-- 4 new blocks in rows 1, 2, 1 (bottom first). -/
lemma group4 {M : ℕ} {z : ℝ} (hM : 247 ≤ M) (h : One M z) :
    One (M+4) (z + 23/9 / ((M:ℝ)+4)) := by
  obtain ⟨c,c1,c2,h⟩ := h
  have v : (247:ℝ) ≤ M := by exact_mod_cast hM
  have a1 : (M:ℝ) * (c - 1/2) ≤ 0 := by nlinarith
  have a2 : 0 ≤ (M:ℝ) * (c + 1/2) := by nlinarith
  have h1 := step h (by norm_num) ![-4/9] ![(M:ℝ) + 1] ![-4/9]
    (fun _ => ![(M:ℝ)])
    (fun _ => ![0])
    (by exact sp1 _)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have h2 := step h1 (by norm_num) ![-1/3, -4/3] ![(M:ℝ) - 13, 16] ![110/9, -43/3]
    (![![(M:ℝ) - 14, 15]])
    (![![113/9, -13]])
    (by apply sp2; norm_num)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have h3 := step h2 (by norm_num) (fun _ => -4/9) (fun _ => ((M+1+2+1 : ℕ):ℝ)) (fun _ => -23/9)
    (![![(M:ℝ) - 13], ![16]])
    (![![110/9], ![-43/3]])
    (by exact sp1 _)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have k := close (by omega) h3 (by push_cast; linarith) (by push_cast; linarith)
  have e : M+1+2+1 = M+4 := by omega
  rw [e] at k
  convert k using 1
  push_cast
  ring

/-- 5 new blocks in rows 1, 2, 2 (bottom first). -/
lemma group5 {M : ℕ} {z : ℝ} (hM : 247 ≤ M) (h : One M z) :
    One (M+5) (z + 153/38 / ((M:ℝ)+5)) := by
  obtain ⟨c,c1,c2,h⟩ := h
  have v : (247:ℝ) ≤ M := by exact_mod_cast hM
  have a1 : (M:ℝ) * (c - 1/2) ≤ 0 := by nlinarith
  have a2 : 0 ≤ (M:ℝ) * (c + 1/2) := by nlinarith
  have h1 := step h (by norm_num) ![-17/38, -55/38] ![(M:ℝ) + 1, 1] ![-17/38, -55/38]
    (fun _ => ![(M:ℝ), 0])
    (fun _ => ![0, 0])
    (by apply sp2; norm_num)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have h2 := step h1 (by norm_num) ![-13/38, -51/38] ![(M:ℝ) - 13, 17] ![677/57, -881/57]
    (![![(M:ℝ) - 14, 15], ![0, 1]])
    (![![1393/114, -38/3], ![0, -55/38]])
    (by apply sp2; norm_num)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have h3 := step h2 (by norm_num) (fun _ => -17/38) (fun _ => ((M+2+2+1 : ℕ):ℝ)) (fun _ => -153/38)
    (![![(M:ℝ) - 13], ![17]])
    (![![677/57], ![-881/57]])
    (by exact sp1 _)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have k := close (by omega) h3 (by push_cast; linarith) (by push_cast; linarith)
  have e : M+2+2+1 = M+5 := by omega
  rw [e] at k
  convert k using 1
  push_cast
  ring

/-- 7 new blocks in rows 1, 2, 2, 2 (bottom first). -/
lemma group7 {M : ℕ} {z : ℝ} (hM : 247 ≤ M) (h : One M z) :
    One (M+7) (z + 61/10 / ((M:ℝ)+7)) := by
  obtain ⟨c,c1,c2,h⟩ := h
  have v : (247:ℝ) ≤ M := by exact_mod_cast hM
  have a1 : (M:ℝ) * (c - 1/2) ≤ 0 := by nlinarith
  have a2 : 0 ≤ (M:ℝ) * (c + 1/2) := by nlinarith
  have h1 := step h (by norm_num) ![-1/2, -8/5] ![(M:ℝ) + 1, 1] ![-1/2, -8/5]
    (fun _ => ![(M:ℝ), 0])
    (fun _ => ![0, 0])
    (by apply sp2; norm_num)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have h2 := step h1 (by norm_num) ![-2/5, -8/5] ![(M:ℝ) + 2, 2] ![-9/10, -16/5]
    (![![(M:ℝ) + 1, 0], ![0, 1]])
    (![![-1/2, 0], ![0, -8/5]])
    (by apply sp2; norm_num)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have h3 := step h2 (by norm_num) ![-3/10, -13/10] ![(M:ℝ) - 43/2, 55/2] ![94/5, -49/2]
    (![![(M:ℝ) - 45/2, 49/2], ![0, 2]])
    (![![191/10, -20], ![0, -16/5]])
    (by apply sp2; norm_num)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have h4 := step h3 (by norm_num) (fun _ => -2/5) (fun _ => ((M+2+2+2+1 : ℕ):ℝ)) (fun _ => -61/10)
    (![![(M:ℝ) - 43/2], ![55/2]])
    (![![94/5], ![-49/2]])
    (by exact sp1 _)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have k := close (by omega) h4 (by push_cast; linarith) (by push_cast; linarith)
  have e : M+2+2+2+1 = M+7 := by omega
  rw [e] at k
  convert k using 1
  push_cast
  ring

/-- 9 new blocks in rows 1, 2, 2, 2, 2 (bottom first). -/
lemma group9 {M : ℕ} {z : ℝ} (hM : 247 ≤ M) (h : One M z) :
    One (M+9) (z + 84/11 / ((M:ℝ)+9)) := by
  obtain ⟨c,c1,c2,h⟩ := h
  have v : (247:ℝ) ≤ M := by exact_mod_cast hM
  have a1 : (M:ℝ) * (c - 1/2) ≤ 0 := by nlinarith
  have a2 : 0 ≤ (M:ℝ) * (c + 1/2) := by nlinarith
  have h1 := step h (by norm_num) ![-5/11, -17/11] ![(M:ℝ) + 1, 1] ![-5/11, -17/11]
    (fun _ => ![(M:ℝ), 0])
    (fun _ => ![0, 0])
    (by apply sp2; norm_num)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have h2 := step h1 (by norm_num) ![-5/11, -17/11] ![(M:ℝ) + 2, 2] ![-10/11, -34/11]
    (![![(M:ℝ) + 1, 0], ![0, 1]])
    (![![-5/11, 0], ![0, -17/11]])
    (by apply sp2; norm_num)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have h3 := step h2 (by norm_num) ![-4/11, -16/11] ![(M:ℝ) + 3, 3] ![-14/11, -50/11]
    (![![(M:ℝ) + 2, 0], ![0, 2]])
    (![![-10/11, 0], ![0, -34/11]])
    (by apply sp2; norm_num)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have h4 := step h3 (by norm_num) ![-2/11, -13/11] ![(M:ℝ) - 4, 12] ![89/22, -247/22]
    (![![(M:ℝ) - 5, 8], ![0, 3]])
    (![![93/22, -11/2], ![0, -50/11]])
    (by apply sp2; norm_num)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have h5 := step h4 (by norm_num) (fun _ => -5/11) (fun _ => ((M+2+2+2+2+1 : ℕ):ℝ)) (fun _ => -84/11)
    (![![(M:ℝ) - 4], ![12]])
    (![![89/22], ![-247/22]])
    (by exact sp1 _)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have k := close (by omega) h5 (by push_cast; linarith) (by push_cast; linarith)
  have e : M+2+2+2+2+1 = M+9 := by omega
  rw [e] at k
  convert k using 1
  push_cast
  ring

/-- 10 new blocks in rows 1, 2, 2, 3, 2 (bottom first). -/
lemma group10 {M : ℕ} {z : ℝ} (hM : 247 ≤ M) (h : One M z) :
    One (M+10) (z + 161/16 / ((M:ℝ)+10)) := by
  obtain ⟨c,c1,c2,h⟩ := h
  have v : (247:ℝ) ≤ M := by exact_mod_cast hM
  have a1 : (M:ℝ) * (c - 1/2) ≤ 0 := by nlinarith
  have a2 : 0 ≤ (M:ℝ) * (c + 1/2) := by nlinarith
  have h1 := step h (by norm_num) ![-1/2, -7/4] ![(M:ℝ) + 1, 1] ![-1/2, -7/4]
    (fun _ => ![(M:ℝ), 0])
    (fun _ => ![0, 0])
    (by apply sp2; norm_num)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have h2 := step h1 (by norm_num) ![-1/4, -5/4, -9/4] ![(M:ℝ) + 3/2, 2, 3/2] ![-1/4, -5/2, -13/4]
    (![![(M:ℝ) + 1/2, 1/2, 0], ![0, 1/2, 1/2]])
    (![![0, -1/2, 0], ![0, -3/4, -1]])
    (by apply sp3 <;> norm_num)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have h3 := step h2 (by norm_num) ![-7/16, -27/16] ![(M:ℝ) + 5/2, 9/2] ![-11/16, -119/16]
    (![![(M:ℝ) + 3/2, 0], ![0, 2], ![0, 3/2]])
    (![![-1/4, 0], ![0, -5/2], ![0, -13/4]])
    (by apply sp2; norm_num)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have h4 := step h3 (by norm_num) ![-1/4, -5/4] ![(M:ℝ) - 33/2, 51/2] ![225/16, -379/16]
    (![![(M:ℝ) - 35/2, 20], ![0, 9/2]])
    (![![229/16, -15], ![0, -119/16]])
    (by apply sp2; norm_num)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have h5 := step h4 (by norm_num) (fun _ => -7/16) (fun _ => ((M+2+3+2+2+1 : ℕ):ℝ)) (fun _ => -161/16)
    (![![(M:ℝ) - 33/2], ![51/2]])
    (![![225/16], ![-379/16]])
    (by exact sp1 _)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s t; fin_cases s <;> fin_cases t <;> norm_num <;> (try constructor) <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
    (by intro s; fin_cases s <;> norm_num [sum2, sum3, third] <;> linarith)
  have k := close (by omega) h5 (by push_cast; linarith) (by push_cast; linarith)
  have e : M+2+3+2+2+1 = M+10 := by omega
  rw [e] at k
  convert k using 1
  push_cast
  ring

end OMA.Grow

namespace OMA.Grow

open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049
open Finset

lemma One.mono {n : ℕ} {z z' : ℝ} (h : One n z) (le : z' ≤ z) : One n z' := by
  obtain ⟨c,c1,c2,ι,i1,x,l,F,p,R,r,h1,h2,h3,h4,h5,h6⟩ := h
  refine ⟨c,c1,c2,ι,i1,x,l,F,p,R,r,h1,h2,h3,h4,?_,h6⟩
  rcases h5 with ⟨i,h⟩ | ⟨i,h⟩
  · exact Or.inl ⟨i,le.trans h⟩
  · exact Or.inr ⟨i,le.trans h⟩

/-- The column: one block at a time. -/
lemma column {M N : ℕ} {z : ℝ} (hMN : M ≤ N) (h : One M z) :
    One N (z + (∑ k ∈ range N, (1/2:ℝ)/((k:ℝ)+1) - ∑ k ∈ range M, (1/2:ℝ)/((k:ℝ)+1))) := by
  induction N, hMN using Nat.le_induction with
  | base => simpa using h
  | succ n hn ih =>
    have k := one_block ih
    rw [sum_range_succ]
    convert k using 1
    ring

/-- Compare two fractions with positive denominators. -/
lemma frac {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) : a / b ≤ c / d := by
  rwa [div_le_div_iff₀ hb hd]

/-- From `247` blocks on, `k` further blocks gain at least `(k-3/2)/(M+k-1)`. -/
lemma large (k : ℕ) : ∀ (M : ℕ) (z : ℝ), 247 ≤ M → One M z →
    One (M+k) (z + ((k:ℝ)-3/2)/((M:ℝ)+k-1)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro M z hM h
    have v : (247:ℝ) ≤ M := by exact_mod_cast hM
    by_cases big : 10 ≤ k
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le big
      have g := ih j (by omega) (M+10) _ (by omega) (group10 hM h)
      have e : M+10+j = M+(10+j) := by omega
      rw [e] at g
      refine g.mono ?_
      have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
      push_cast
      have a : (10:ℝ)/((M:ℝ)+(10+j)-1) ≤ 161/16/((M:ℝ)+10) :=
        frac (by linarith) (by linarith) (by nlinarith)
      have b : ((10:ℝ)+j-3/2)/((M:ℝ)+(10+j)-1) =
          10/((M:ℝ)+(10+j)-1) + ((j:ℝ)-3/2)/((M:ℝ)+10+j-1) := by
        rw [show (M:ℝ)+10+j-1 = (M:ℝ)+(10+j)-1 by ring,← add_div]
        ring
      rw [b]
      linarith
    · have o1 := one_block h
      have small : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by
        omega
      rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine h.mono ?_
        have : (((0:ℕ):ℝ)-3/2)/((M:ℝ)+(0:ℕ)-1) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by norm_num) (by push_cast; linarith)
        linarith
      · refine o1.mono ?_
        have a : (((1:ℕ):ℝ)-3/2)/((M:ℝ)+(1:ℕ)-1) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by norm_num) (by push_cast; linarith)
        have b : 0 ≤ (1/2:ℝ)/((M:ℝ)+1) := by positivity
        linarith
      · refine (one_block o1).mono ?_
        push_cast
        have a : ((2:ℝ)-3/2)/((M:ℝ)+2-1) ≤ (1/2)/((M:ℝ)+1) :=
          frac (by linarith) (by linarith) (by nlinarith)
        have b : 0 ≤ (1/2:ℝ)/((M:ℝ)+1+1) := by positivity
        linarith
      · refine (one_block (one_block o1)).mono ?_
        push_cast
        have a : ((3:ℝ)-3/2)/((M:ℝ)+3-1) ≤
            (1/2)/((M:ℝ)+1) + (1/2)/((M:ℝ)+1+1) + (1/2)/((M:ℝ)+1+1+1) := by
          have p1 : (0:ℝ) < (M:ℝ)+1 := by linarith
          have p2 : (0:ℝ) < (M:ℝ)+1+1 := by linarith
          have p3 : (0:ℝ) < (M:ℝ)+1+1+1 := by linarith
          have e : (1/2)/((M:ℝ)+1) + (1/2)/((M:ℝ)+1+1) + (1/2)/((M:ℝ)+1+1+1) -
              ((3:ℝ)-3/2)/((M:ℝ)+3-1) = 1/(((M:ℝ)+1)*((M:ℝ)+1+1)*((M:ℝ)+1+1+1)) := by
            rw [show (M:ℝ)+3-1 = (M:ℝ)+1+1 by ring]
            field_simp
            ring
          have q : 0 ≤ 1/(((M:ℝ)+1)*((M:ℝ)+1+1)*((M:ℝ)+1+1+1)) := by positivity
          linarith
        linarith
      · refine (group4 hM h).mono ?_
        push_cast
        have a : ((4:ℝ)-3/2)/((M:ℝ)+4-1) ≤ 23/9/((M:ℝ)+4) :=
          frac (by linarith) (by linarith) (by nlinarith)
        linarith
      · refine (group5 hM h).mono ?_
        push_cast
        have a : ((5:ℝ)-3/2)/((M:ℝ)+5-1) ≤ 153/38/((M:ℝ)+5) :=
          frac (by linarith) (by linarith) (by nlinarith)
        linarith
      · refine (one_block (group5 hM h)).mono ?_
        push_cast
        have a : (4:ℝ)/((M:ℝ)+6-1) ≤ 153/38/((M:ℝ)+5) :=
          frac (by linarith) (by linarith) (by nlinarith)
        have b : (1/2-153/38+4:ℝ)/((M:ℝ)+6-1) ≤ (1/2)/((M:ℝ)+5+1) :=
          frac (by linarith) (by linarith) (by nlinarith)
        have c : (153/38:ℝ)/((M:ℝ)+5) = 153/38/((M:ℝ)+6-1) := by congr 1; ring
        have d : ((6:ℝ)-3/2)/((M:ℝ)+6-1) =
            153/38/((M:ℝ)+6-1) + (1/2-153/38+4)/((M:ℝ)+6-1) := by
          rw [← add_div]; ring
        linarith
      · refine (group7 hM h).mono ?_
        push_cast
        have a : ((7:ℝ)-3/2)/((M:ℝ)+7-1) ≤ 61/10/((M:ℝ)+7) :=
          frac (by linarith) (by linarith) (by nlinarith)
        linarith
      · refine (one_block (group7 hM h)).mono ?_
        push_cast
        have b : (1/2-61/10+6:ℝ)/((M:ℝ)+8-1) ≤ (1/2)/((M:ℝ)+7+1) :=
          frac (by linarith) (by linarith) (by nlinarith)
        have c : (61/10:ℝ)/((M:ℝ)+7) = 61/10/((M:ℝ)+8-1) := by congr 1; ring
        have d : ((8:ℝ)-3/2)/((M:ℝ)+8-1) =
            61/10/((M:ℝ)+8-1) + (1/2-61/10+6)/((M:ℝ)+8-1) := by
          rw [← add_div]; ring
        linarith
      · refine (group9 hM h).mono ?_
        push_cast
        have a : ((9:ℝ)-3/2)/((M:ℝ)+9-1) ≤ 84/11/((M:ℝ)+9) :=
          frac (by linarith) (by linarith) (by nlinarith)
        linarith

/-- Below `247` blocks, single blocks suffice until `247` is reached if `N` is at least `495`. -/
lemma small {N : ℕ} (hN : 495 ≤ N) (j : ℕ) : ∀ (M : ℕ) (z : ℝ), 247 ≤ M + j → M ≤ N → One M z →
    One N (z + ((N:ℝ)-M-3/2)/((N:ℝ)-1)) := by
  have w : (495:ℝ) ≤ N := by exact_mod_cast hN
  induction j with
  | zero =>
    intro M z hM hMN h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hMN
    have g := large k M z (by omega) h
    convert g using 2
    push_cast
    congr 1
    ring
  | succ j ih =>
    intro M z hM hMN h
    by_cases c : 247 ≤ M + j
    · exact ih M z c hMN h
    have c' : M + 1 ≤ 247 := by omega
    have v : (M:ℝ) + 1 ≤ 247 := by exact_mod_cast c'
    have m0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
    refine (ih (M+1) _ (by omega) (by omega) (one_block h)).mono ?_
    push_cast
    have a : (1:ℝ)/((N:ℝ)-1) ≤ (1/2)/((M:ℝ)+1) :=
      frac (by linarith) (by linarith) (by linarith)
    have b : ((N:ℝ)-M-3/2)/((N:ℝ)-1) = ((N:ℝ)-(M+1)-3/2)/((N:ℝ)-1) + 1/((N:ℝ)-1) := by
      rw [← add_div]; ring
    linarith

end OMA.Grow

theorem OMA.solution : OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1.H3 := by
  intro M N hM hN hMN s hs hb C d hd
  have h := OMA.Grow.start hM s hs hb
  have key : OMA.Grow.One N
      (OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049.overhang hM s - 1/2 + d) := by
    rcases hd with rfl | ⟨hc,rfl⟩
    · exact OMA.Grow.column hMN h
    · by_cases b : 247 ≤ M
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hMN
        convert OMA.Grow.large k M _ b h using 2
        push_cast
        congr 1
        ring
      · exact OMA.Grow.small (by omega) 247 M _ (by omega) hMN h
  obtain ⟨t,ht,bt,le⟩ := OMA.Grow.finish hN key
  exact ⟨t,ht,bt,by linarith⟩
