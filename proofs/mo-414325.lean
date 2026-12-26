import OMAStatements.S_mo_414325

/- Crux. With diagonal copying the two Frobenius slides identify
each input with the output. Copy preservation on the other hand
imposes single-valuedness, and discard preservation imposes totality. -/

open OMA.S_mo_414325 in
theorem OMA.solution : type_of% @OMA.S_mo_414325.main := by
  refine ⟨fun _ _ _ _ _ _ => by ext ⟨⟨a,b⟩,c,d⟩; simp [par,and_comm,and_left_comm,and_assoc],
    fun _ _ _ _ _ _ => ⟨Equiv.bijective ⟨bend,fun S => {p | (p.1.1,p.1.2,p.2) ∈ S},fun _ => rfl,fun _ => rfl⟩,
      by ext ⟨w,y,z⟩; simp [bend,par,and_assoc]⟩,
    fun _ _ R S => ⟨fun ⟨h,k⟩ => ?_,by rintro ⟨e,rfl,rfl⟩; simp [Snakes]⟩,
    fun _ _ _ _ h => ⟨fun x y => congrArg Prod.fst ((h x).symm.trans (h y))⟩,
    fun X m => ⟨?_,fun e => ⟨fun ⟨l,_,s⟩ => ?_,by rintro ⟨rfl,rfl⟩; simp [Frobenius,matchRel]; grind⟩,
      fun hc e ⟨_,_,s⟩ => ⟨fun x y => let ⟨z,hz⟩ := hc.1 (x,y)
        ((s x y z z).2.1 ⟨hz,rfl⟩).1.trans ((s x y z z).1.1 ⟨hz,rfl⟩).2⟩⟩,
    fun X => ⟨⟨fun _ => ⟨_,rfl⟩,fun _ _ _ => ⟨fun ⟨h,e⟩ => ⟨h,e ▸ h⟩,fun ⟨h,k⟩ => ⟨h,h ▸ k⟩⟩⟩,
      fun _ _ _ => by simp [Set.inter_assoc],
      fun Q => ⟨fun h A B => h A B _ (by ext; simp),fun h A B C e => by rw [h,e,← h]⟩,
      fun _ _ _ e => by simp only [← Set.inter_eq_left,e],
      fun _ _ _ e => by simp only [e],
      fun _ _ _ _ => by simp [matchRel]⟩,
    fun X F G => ?_⟩
  · choose f hf using fun x => (h x x).2 rfl
    choose g hg using fun y => (k y y).2 rfl
    exact ⟨⟨f,g,fun x => ((h _ _).1 ⟨_,(hf x).1,(hg _).1⟩).symm,fun y => ((k _ _).1 ⟨_,(hg y).1,(hf _).1⟩).symm⟩,
      Set.ext fun ⟨x,y⟩ => ⟨fun a => (k _ _).1 ⟨x,(hf x).2,a⟩,(· ▸ (hf x).1)⟩,
      Set.ext fun ⟨y,x⟩ => ⟨fun a => (h _ _).1 ⟨y,(hg y).2,a⟩,(· ▸ (hg y).1)⟩⟩
  · rw [SetRel.exists_graph_eq_iff]
    exact ⟨fun ⟨h,k⟩ p => let ⟨x,hx⟩ := h p; ⟨x,hx,fun y hy => ((k p y x).2 ⟨hy,hx⟩).2⟩,
      fun h => ⟨fun p => (h p).exists,fun p u v => ⟨fun ⟨a,e⟩ => ⟨a,e ▸ a⟩,fun a => ⟨a.1,(h p).unique a.1 a.2⟩⟩⟩⟩
  · have H x y z (h : ((x,y),z) ∈ m) : x = z ∧ y = z :=
      ⟨((s x y z z).2.1 ⟨h,rfl⟩).1,((s x y z z).1.1 ⟨h,rfl⟩).2.symm⟩
    have D x : x ∈ e ∧ ((x,x),x) ∈ m := by
      obtain ⟨a,ha,h⟩ := (l x x).2 rfl
      cases (H a x x h).1
      exact ⟨ha,h⟩
    exact ⟨Set.ext fun ⟨⟨x,y⟩,z⟩ => ⟨H x y z,by rintro (⟨rfl,rfl⟩ : x = z ∧ y = z); exact (D _).2⟩,by ext; simp [D]⟩
  · have h (F : Set X → Set X) : Filters F ↔ ∃! C, ∀ A, F A = A ∩ C := by
      refine ⟨fun ⟨hc,hu⟩ => ⟨F .univ,fun A => ?_,fun C hC => by simpa using (hC .univ).symm⟩,?_⟩
      · have e : ⋃₀ {A,Aᶜ} = Set.univ := by ext; simp [em]
        rw [← e,hu]
        ext x
        constructor
        · exact fun h => ⟨hc A h,F A,⟨A,Or.inl rfl,rfl⟩,h⟩
        · rintro ⟨h,_,⟨B,rfl|rfl,rfl⟩,k⟩
          · exact k
          · exact (hc _ k h).elim
      · rintro ⟨C,h,-⟩
        obtain rfl := funext h
        exact ⟨fun A => Set.inter_subset_left,fun U => by ext; simp [← and_assoc]⟩
    refine ⟨h F,fun hf hg A => ?_⟩
    obtain ⟨C,hC,_⟩ := (h F).1 hf
    obtain ⟨D,hD,_⟩ := (h G).1 hg
    constructor <;> ext <;> simp [hC,hD,and_assoc,and_comm,and_left_comm]
