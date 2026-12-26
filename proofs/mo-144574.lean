import OMAStatements.S_mo_144574

open OMA.S_mo_144574

namespace OMA.S_mo_144574

private lemma snake_exists
    {A B C : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    [∀ n, AddCommGroup (C n)]
    (fA : ∀ n, A (n + 1) →+ A n)
    (fB : ∀ n, B (n + 1) →+ B n)
    (fC : ∀ n, C (n + 1) →+ C n)
    (i : ∀ n, A n →+ B n)
    (p : ∀ n, B n →+ C n)
    (hi_comm : ∀ n x, i n (fA n x) = fB n (i (n + 1) x))
    (hp_comm : ∀ n x, p n (fB n x) = fC n (p (n + 1) x))
    (hi_inj : ∀ n, Function.Injective (i n))
    (hp_surj : ∀ n, Function.Surjective (p n))
    (hexact : ∀ n, Function.Exact (i n) (p n)) :
    ∃ δ : towerLim fC →+ towerLimOne fA,
      Function.Injective (mapLim i hi_comm) ∧
      Function.Exact (mapLim i hi_comm) (mapLim p hp_comm) ∧
      Function.Exact (mapLim p hp_comm) δ ∧
      Function.Exact δ (mapLimOne i hi_comm) ∧
      Function.Exact (mapLimOne i hi_comm) (mapLimOne p hp_comm) ∧
      Function.Surjective (mapLimOne p hp_comm) := by
  have hpi : ∀ n (a : A n), p n (i n a) = 0 := fun n a => (hexact n (i n a)).mpr ⟨a, rfl⟩
  have hprod_i_comm : ∀ a : ∀ n, A n, prodMap i (milnorShift fA a) = milnorShift fB (prodMap i a) := by
    intro a; ext n
    simp only [prodMap, milnorShift, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [map_sub, hi_comm]
  have hprod_p_comm : ∀ b : ∀ n, B n, prodMap p (milnorShift fB b) = milnorShift fC (prodMap p b) := by
    intro b; ext n
    simp only [prodMap, milnorShift, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [map_sub, hp_comm]
  have hprod_i_inj : Function.Injective (prodMap i) := fun a₁ a₂ h => by
    ext n; exact hi_inj n (congrFun h n)
  have hprod_p_surj : Function.Surjective (prodMap p) := fun c => by
    choose b hb using fun n => hp_surj n (c n)
    exact ⟨b, funext hb⟩
  have hprod_pi : ∀ a : ∀ n, A n, prodMap p (prodMap i a) = 0 := fun a => by
    ext n; exact hpi n (a n)
  have hprod_exact : ∀ b : ∀ n, B n, prodMap p b = 0 → ∃ a : ∀ n, A n, prodMap i a = b := by
    intro b hb
    choose a ha using fun n => (hexact n (b n)).mp (congrFun hb n)
    exact ⟨a, funext ha⟩
  -- Build the connecting homomorphism delta : lim C ->+ lim^1 A
  have hlift_exists : ∀ c : towerLim fC, ∃ a : ∀ n, A n, ∃ b : ∀ n, B n,
      prodMap p b = c.1 ∧ prodMap i a = milnorShift fB b := by
    intro c
    rcases hprod_p_surj c.1 with ⟨b, hb⟩
    have hpb : prodMap p (milnorShift fB b) = 0 := by
      rw [hprod_p_comm, hb]
      exact c.2
    rcases hprod_exact _ hpb with ⟨a, ha⟩
    exact ⟨a, b, hb, ha⟩
  have hdelta_wd : ∀ (c : ∀ n, C n) (a₁ a₂ : ∀ n, A n) (b₁ b₂ : ∀ n, B n),
      prodMap p b₁ = c → prodMap i a₁ = milnorShift fB b₁ →
      prodMap p b₂ = c → prodMap i a₂ = milnorShift fB b₂ →
      QuotientAddGroup.mk' (milnorShift fA).range a₁ =
      QuotientAddGroup.mk' (milnorShift fA).range a₂ := by
    intro c a₁ a₂ b₁ b₂ hb₁ ha₁ hb₂ ha₂
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem]
    have hpb : prodMap p (b₁ - b₂) = 0 := by rw [map_sub, hb₁, hb₂, sub_self]
    rcases hprod_exact (b₁ - b₂) hpb with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    apply hprod_i_inj
    rw [hprod_i_comm, hu, map_sub, map_sub, ha₁, ha₂]
  let δ : towerLim fC →+ towerLimOne fA :=
    { toFun := fun c => QuotientAddGroup.mk' (milnorShift fA).range (Classical.choose (hlift_exists c))
      map_zero' := by
        have hs := Classical.choose_spec (hlift_exists 0)
        rcases hs with ⟨b, hb, ha⟩
        exact hdelta_wd 0 _ 0 b 0 hb ha (map_zero _) (by simp)
      map_add' := fun c₁ c₂ => by
        rcases Classical.choose_spec (hlift_exists c₁) with ⟨b₁, hb₁, ha₁⟩
        rcases Classical.choose_spec (hlift_exists c₂) with ⟨b₂, hb₂, ha₂⟩
        rcases Classical.choose_spec (hlift_exists (c₁ + c₂)) with ⟨b₁₂, hb₁₂, ha₁₂⟩
        rw [← map_add]
        exact hdelta_wd (c₁.1 + c₂.1) _ _ b₁₂ (b₁ + b₂) hb₁₂ ha₁₂
          (by rw [map_add, hb₁, hb₂])
          (by rw [map_add, map_add, ha₁, ha₂]) }
  refine ⟨δ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Injectivity of mapLim i
    intro a₁ a₂ h
    apply Subtype.ext
    apply hprod_i_inj
    exact congrArg Subtype.val h
  · -- Exactness at lim B: exact (mapLim i) (mapLim p)
    intro b
    constructor
    · intro hb
      have hpb : prodMap p b.1 = 0 := congrArg Subtype.val hb
      rcases hprod_exact b.1 hpb with ⟨a, ha⟩
      refine ⟨⟨a, ?_⟩, Subtype.ext ha⟩
      change milnorShift fA a = 0
      apply hprod_i_inj
      rw [hprod_i_comm, ha, b.2, map_zero]
    · rintro ⟨a, rfl⟩
      apply Subtype.ext
      exact hprod_pi a.1
  · -- Exactness at lim C: exact (mapLim p) δ
    intro c
    constructor
    · intro hc
      rcases Classical.choose_spec (hlift_exists c) with ⟨b, hb, ha⟩
      have hmem : Classical.choose (hlift_exists c) ∈ (milnorShift fA).range :=
        (QuotientAddGroup.eq_zero_iff _).mp hc
      rcases hmem with ⟨u, hu⟩
      have hdb : milnorShift fB (b - prodMap i u) = 0 := by
        rw [map_sub, ← ha, ← hu, hprod_i_comm, sub_self]
      refine ⟨⟨b - prodMap i u, hdb⟩, Subtype.ext ?_⟩
      change prodMap p (b - prodMap i u) = c.1
      rw [map_sub, hb, hprod_pi, sub_zero]
    · rintro ⟨b, rfl⟩
      rcases Classical.choose_spec (hlift_exists (mapLim p hp_comm b)) with ⟨b', hb', ha'⟩
      have heq := hdelta_wd (prodMap p b.1) _ 0 b' b.1 hb' ha' rfl (by rw [map_zero, b.2])
      simpa [δ] using heq
  · -- Exactness at lim^1 A: exact δ (mapLimOne i)
    intro q
    refine QuotientAddGroup.induction_on q fun a => ?_
    constructor
    · intro hq
      have hmem : prodMap i a ∈ (milnorShift fB).range := (QuotientAddGroup.eq_zero_iff _).mp hq
      rcases hmem with ⟨b, hb⟩
      have hpc : milnorShift fC (prodMap p b) = 0 := by
        rw [← hprod_p_comm, hb, hprod_pi]
      refine ⟨⟨prodMap p b, hpc⟩, ?_⟩
      rcases Classical.choose_spec (hlift_exists ⟨prodMap p b, hpc⟩) with ⟨b', hb', ha'⟩
      exact hdelta_wd (prodMap p b) _ a b' b hb' ha' rfl hb.symm
    · rintro ⟨c, hc⟩
      have hq' : QuotientAddGroup.mk' (milnorShift fA).range (Classical.choose (hlift_exists c)) =
                 QuotientAddGroup.mk' (milnorShift fA).range a := hc
      rcases Classical.choose_spec (hlift_exists c) with ⟨b, _, ha⟩
      change mapLimOne i hi_comm (QuotientAddGroup.mk' (milnorShift fA).range a) = 0
      rw [← hq']
      change QuotientAddGroup.mk' (milnorShift fB).range (prodMap i (Classical.choose (hlift_exists c))) = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact ⟨b, ha.symm⟩
  · -- Exactness at lim^1 B: exact (mapLimOne i) (mapLimOne p)
    intro q
    refine QuotientAddGroup.induction_on q fun b => ?_
    constructor
    · intro hq
      have hmem : prodMap p b ∈ (milnorShift fC).range := (QuotientAddGroup.eq_zero_iff _).mp hq
      rcases hmem with ⟨c, hc⟩
      rcases hprod_p_surj c with ⟨b₀, hb₀⟩
      have hpb : prodMap p (b - milnorShift fB b₀) = 0 := by
        rw [map_sub, hprod_p_comm, hb₀, hc, sub_self]
      rcases hprod_exact _ hpb with ⟨a, ha⟩
      refine ⟨QuotientAddGroup.mk' (milnorShift fA).range a, ?_⟩
      change QuotientAddGroup.mk' (milnorShift fB).range (prodMap i a) =
             QuotientAddGroup.mk' (milnorShift fB).range b
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem, ha]
      refine ⟨-b₀, ?_⟩
      rw [map_neg]; abel
    · rintro ⟨qa, hqa⟩
      rw [← hqa]
      refine QuotientAddGroup.induction_on qa fun a => ?_
      change QuotientAddGroup.mk' (milnorShift fC).range (prodMap p (prodMap i a)) = 0
      rw [hprod_pi, map_zero]
  · -- Surjectivity of mapLimOne p
    intro q
    refine QuotientAddGroup.induction_on q fun c => ?_
    rcases hprod_p_surj c with ⟨b, hb⟩
    refine ⟨QuotientAddGroup.mk' (milnorShift fB).range b, ?_⟩
    change QuotientAddGroup.mk' (milnorShift fC).range (prodMap p b) =
           QuotientAddGroup.mk' (milnorShift fC).range c
    rw [hb]

private lemma mittag_leffler_surj {G : ℕ → Type*} [∀ n, AddCommGroup (G n)]
    (f : ∀ n, G (n + 1) →+ G n) (hsurj : ∀ n, Function.Surjective (f n)) :
    Subsingleton (towerLimOne f) := by
  have hshift_surj : Function.Surjective (milnorShift f) := by
    intro y
    let lift : ∀ n, G n → G (n + 1) := fun n g => Classical.choose (hsurj n g)
    have hlift : ∀ n g, f n (lift n g) = g := fun n g => Classical.choose_spec (hsurj n g)
    let x : ∀ n, G n := fun n => Nat.rec (0 : G 0) (fun k xk => lift k (xk - y k)) n
    refine ⟨x, ?_⟩
    ext n
    change x n - f n (lift n (x n - y n)) = y n
    rw [hlift]
    abel
  refine ⟨fun a b => ?_⟩
  refine QuotientAddGroup.induction_on a fun x => ?_
  refine QuotientAddGroup.induction_on b fun y => ?_
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact hshift_surj (x - y)

end OMA.S_mo_144574

theorem OMA.solution : type_of% @OMA.S_mo_144574.main := by
  exact ⟨fun fA fB fC i p hi_comm hp_comm hi_inj hp_surj hexact =>
      OMA.S_mo_144574.snake_exists fA fB fC i p hi_comm hp_comm hi_inj hp_surj hexact,
    fun f hsurj => OMA.S_mo_144574.mittag_leffler_surj f hsurj⟩
