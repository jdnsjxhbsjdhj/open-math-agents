import OMAStatements.S_tcs500_4754_unconditional_zero_knowledge_for_gap_cir

namespace OMA.S_tcs500_4754_unconditional_zero_knowledge_for_gap_cir

private lemma evalWires_prefix {n s : ℕ} (C : Circuit n s) (x : Fin n → Bool) :
    ∀ {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ s) (w : Fin (n + 2 + k)),
      evalWires C x m hm ⟨w.val, by omega⟩ = evalWires C x k (le_trans hkm hm) w
  | k, m, hkm, hm, w => by
      induction m with
      | zero =>
          have hk0 : k = 0 := by omega
          subst hk0
          rfl
      | succ m ih =>
          by_cases h : k = m + 1
          · subst h
            rfl
          · have hkm' : k ≤ m := by omega
            have hlt : w.val < n + 2 + m := by omega
            simp only [evalWires, hlt, ↓reduceDIte]
            exact ih hkm' (Nat.le_of_succ_le hm)

private lemma evalWires_extend {n s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (C : Circuit n s₁) :
    ∃ C' : Circuit n s₂, ∀ x, C'.eval x = C.eval x := by
  let C' : Circuit n s₂ :=
    { left := fun i =>
        if h : i.val < s₁ then C.left ⟨i.val, h⟩ else ⟨0, by omega⟩
      right := fun i =>
        if h : i.val < s₁ then C.right ⟨i.val, h⟩ else ⟨0, by omega⟩
      out := ⟨C.out.val, by omega⟩ }
  refine ⟨C', fun x => ?_⟩
  have hagree : ∀ (k : ℕ) (hk : k ≤ s₁) (w : Fin (n + 2 + k)),
      evalWires C' x k (le_trans hk hs) w = evalWires C x k hk w := by
    intro k
    induction k with
    | zero =>
        intro hk w
        rfl
    | succ k ih =>
        intro hk w
        simp only [evalWires]
        split_ifs with hw
        · exact ih (Nat.le_of_succ_le hk) ⟨w.val, hw⟩
        · have hklt : k < s₁ := hk
          have hL : C'.left ⟨k, le_trans hk hs⟩ = C.left ⟨k, hklt⟩ := by
            simp [C', hklt]
          have hR : C'.right ⟨k, le_trans hk hs⟩ = C.right ⟨k, hklt⟩ := by
            simp [C', hklt]
          rw [hL, hR, ih (Nat.le_of_succ_le hk), ih (Nat.le_of_succ_le hk)]
  unfold Circuit.eval
  calc
    evalWires C' x s₂ le_rfl C'.out
        = evalWires C' x s₁ hs C.out := evalWires_prefix C' x hs le_rfl C.out
    _ = evalWires C x s₁ le_rfl C.out := hagree s₁ le_rfl C.out

private lemma hasCircuitOfSize_mono {n s₁ s₂ : ℕ} (h : s₁ ≤ s₂) {f : BoolFn n}
    (hf : HasCircuitOfSize n s₁ f) : HasCircuitOfSize n s₂ f := by
  rcases hf with ⟨C, hC⟩
  rcases evalWires_extend h C with ⟨C', hC'⟩
  exact ⟨C', fun x => (hC' x).trans (hC x)⟩

private lemma false_hasCircuitOfSize (n s : ℕ) : HasCircuitOfSize n s (fun _ => false) := by
  let C : Circuit n s :=
    { left := fun _ => ⟨0, by omega⟩
      right := fun _ => ⟨0, by omega⟩
      out := ⟨n, by omega⟩ }
  refine ⟨C, fun x => ?_⟩
  unfold Circuit.eval
  have h0 := evalWires_prefix C x (Nat.zero_le s) le_rfl ⟨n, by omega⟩
  simpa [evalWires] using h0

private def circuitCode {n s : ℕ} (C : Circuit n s) :
    (Fin s → Fin (n + 2 + s)) × (Fin s → Fin (n + 2 + s)) × Fin (n + 2 + s) :=
  (fun i => ⟨(C.left i).val, by omega⟩,
   fun i => ⟨(C.right i).val, by omega⟩,
   C.out)

private lemma circuitCode_injective (n s : ℕ) :
    Function.Injective (circuitCode (n := n) (s := s)) := by
  intro C₁ C₂ h
  rcases C₁ with ⟨l₁, r₁, o₁⟩
  rcases C₂ with ⟨l₂, r₂, o₂⟩
  simp only [circuitCode, Prod.mk.injEq] at h
  rcases h with ⟨hl, hr, ho⟩
  subst ho
  congr 1
  · funext i
    have hi := congrFun hl i
    exact Fin.ext (Fin.mk.inj hi)
  · funext i
    have hi := congrFun hr i
    exact Fin.ext (Fin.mk.inj hi)

private lemma shannon_no_instance {n s : ℕ} (hbound : (n + 2 + s) ^ (2 * s + 1) < 2 ^ (2 ^ n)) :
    ∃ f : BoolFn n, ¬ HasCircuitOfSize n s f := by
  by_contra hall
  push Not at hall
  choose C hC using hall
  let φ : BoolFn n → (Fin s → Fin (n + 2 + s)) × (Fin s → Fin (n + 2 + s)) × Fin (n + 2 + s) :=
    fun f => circuitCode (C f)
  have hinj : Function.Injective φ := by
    intro f g hfg
    have hCeq : C f = C g := circuitCode_injective n s hfg
    funext x
    rw [← hC f x, hCeq, hC g x]
  have hcard := Fintype.card_le_of_injective φ hinj
  have hdom : Fintype.card (BoolFn n) = 2 ^ (2 ^ n) := by
    simp [BoolFn]
  have hcod :
      Fintype.card ((Fin s → Fin (n + 2 + s)) × (Fin s → Fin (n + 2 + s)) × Fin (n + 2 + s)) =
        (n + 2 + s) ^ (2 * s + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  rw [hdom, hcod] at hcard
  omega

private lemma linear_lt_pow_three (k : ℕ) (hk : 6 ≤ k) : 4 * k + 2 < 2 ^ (3 * k) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hpow : 2 ^ (3 * (k + 1)) = 8 * 2 ^ (3 * k) := by
        rw [Nat.mul_add, Nat.mul_one, pow_add]
        norm_num
        ring
      omega

private lemma three_times_linear_le_pow (k : ℕ) (hk : 6 ≤ k) : 3 * (3 * k + 1) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
        rw [pow_succ]
        ring
      omega

private lemma gap_quarter_bound (k : ℕ) (hk : 6 ≤ k) :
    (4 * k + 2 + 2 ^ (3 * k)) ^ (2 * 2 ^ (3 * k) + 1) < 2 ^ (2 ^ (4 * k)) := by
  have h1 : 4 * k + 2 + 2 ^ (3 * k) < 2 ^ (3 * k + 1) := by
    have hlin := linear_lt_pow_three k hk
    rw [pow_succ]
    omega
  have hpos : 0 < 2 * 2 ^ (3 * k) + 1 := by omega
  have h2 : (4 * k + 2 + 2 ^ (3 * k)) ^ (2 * 2 ^ (3 * k) + 1) <
      (2 ^ (3 * k + 1)) ^ (2 * 2 ^ (3 * k) + 1) :=
    Nat.pow_lt_pow_left h1 (Nat.ne_of_gt hpos)
  rw [← pow_mul] at h2
  have hexp : (3 * k + 1) * (2 * 2 ^ (3 * k) + 1) ≤ 2 ^ (4 * k) := by
    have h3 : 2 * 2 ^ (3 * k) + 1 ≤ 3 * 2 ^ (3 * k) := by
      have hge : 1 ≤ 2 ^ (3 * k) := Nat.one_le_two_pow
      omega
    have h4 : (3 * k + 1) * (2 * 2 ^ (3 * k) + 1) ≤ (3 * k + 1) * (3 * 2 ^ (3 * k)) :=
      Nat.mul_le_mul_left _ h3
    have h5 : (3 * k + 1) * (3 * 2 ^ (3 * k)) = (3 * (3 * k + 1)) * 2 ^ (3 * k) := by ring
    have h6 : (3 * (3 * k + 1)) * 2 ^ (3 * k) ≤ 2 ^ k * 2 ^ (3 * k) :=
      Nat.mul_le_mul_right _ (three_times_linear_le_pow k hk)
    have h7 : 2 ^ k * 2 ^ (3 * k) = 2 ^ (4 * k) := by
      rw [← pow_add]
      congr 1
      omega
    omega
  have hpowle : 2 ^ ((3 * k + 1) * (2 * 2 ^ (3 * k) + 1)) ≤ 2 ^ (2 ^ (4 * k)) :=
    Nat.pow_le_pow_right (by norm_num) hexp
  exact lt_of_lt_of_le h2 hpowle

private def remapWire {n k : ℕ} (π : Equiv.Perm (Fin n)) (w : Fin (n + 2 + k)) :
    Fin (n + 2 + k) :=
  if h : w.val < n then ⟨(π ⟨w.val, h⟩).val, by omega⟩ else w

private lemma hasCircuitOfSize_perm {n s : ℕ} {f : BoolFn n} (π : Equiv.Perm (Fin n))
    (hf : HasCircuitOfSize n s f) : HasCircuitOfSize n s (fun x => f (x ∘ π)) := by
  rcases hf with ⟨C, hC⟩
  let Cπ : Circuit n s :=
    { left := fun i => remapWire π (C.left i)
      right := fun i => remapWire π (C.right i)
      out := remapWire π C.out }
  refine ⟨Cπ, fun x => ?_⟩
  have hwire : ∀ (k : ℕ) (hk : k ≤ s) (w : Fin (n + 2 + k)),
      evalWires Cπ x k hk (remapWire π w) = evalWires C (x ∘ π) k hk w := by
    intro k
    induction k with
    | zero =>
        intro hk w
        unfold remapWire evalWires
        by_cases hlt : w.val < n
        · have hlt' : (π ⟨w.val, hlt⟩).val < n := (π ⟨w.val, hlt⟩).isLt
          simp only [hlt, hlt', ↓reduceDIte, Function.comp_apply]
        · simp only [hlt, ↓reduceDIte]
    | succ k ih =>
        intro hk w
        by_cases hw : w.val < n + 2 + k
        · have hw' : (remapWire π w).val < n + 2 + k := by
            unfold remapWire
            split_ifs with hlt
            · simp only
              have := (π ⟨w.val, hlt⟩).isLt
              omega
            · exact hw
          simp only [evalWires, hw, hw', ↓reduceDIte]
          have hrem : (⟨(remapWire π w).val, hw'⟩ : Fin (n + 2 + k)) =
              remapWire π ⟨w.val, hw⟩ := by
            ext
            unfold remapWire
            split_ifs <;> rfl
          rw [hrem]
          exact ih (Nat.le_of_succ_le hk) ⟨w.val, hw⟩
        · have hnotlt : ¬ (w.val < n) := by omega
          have hrem : remapWire π w = w := by
            unfold remapWire
            simp [hnotlt]
          rw [hrem]
          simp only [evalWires, hw, ↓reduceDIte]
          have hL : Cπ.left ⟨k, hk⟩ = remapWire π (C.left ⟨k, hk⟩) := rfl
          have hR : Cπ.right ⟨k, hk⟩ = remapWire π (C.right ⟨k, hk⟩) := rfl
          rw [hL, hR, ih (Nat.le_of_succ_le hk), ih (Nat.le_of_succ_le hk)]
  unfold Circuit.eval
  calc
    evalWires Cπ x s le_rfl Cπ.out
        = evalWires C (x ∘ π) s le_rfl C.out := hwire s le_rfl C.out
    _ = f (x ∘ π) := hC (x ∘ π)

private lemma hasCircuitOfSize_iso {n s : ℕ} {f g : BoolFn n} (hiso : BoolFnIso f g) :
    HasCircuitOfSize n s f ↔ HasCircuitOfSize n s g := by
  rcases hiso with ⟨π, hπ⟩
  constructor
  · intro hf
    have h := hasCircuitOfSize_perm π hf
    have hfg : (fun x => f (x ∘ π)) = g := by
      funext x
      exact (hπ x).symm
    rwa [hfg] at h
  · intro hg
    have h := hasCircuitOfSize_perm π⁻¹ hg
    have hgf : (fun x => g (x ∘ ⇑(π⁻¹))) = f := by
      funext x
      rw [hπ (x ∘ ⇑(π⁻¹))]
      congr 1
      funext i
      simp
    rwa [hgf] at h

private lemma iso_completeness {n : ℕ} (f g : BoolFn n) (π : Equiv.Perm (Fin n))
    (hπ : ∀ x, g x = f (x ∘ π)) (σ : Equiv.Perm (Fin n)) (b : Bool) :
    isoVerify f g (realTranscript f π σ b) := by
  intro x
  cases b
  · simp [realTranscript]
  · simp only [realTranscript, ↓reduceIte]
    rw [hπ (x ∘ ⇑(σ * π⁻¹))]
    congr 1
    funext i
    simp [Function.comp_apply, Equiv.Perm.mul_apply]

private lemma iso_pzk {n : ℕ} (f g : BoolFn n) (π : Equiv.Perm (Fin n))
    (hπ : ∀ x, g x = f (x ∘ π)) (t : BoolFn n × Bool × Equiv.Perm (Fin n)) :
    open Classical in
    (Finset.univ.filter (fun p : Equiv.Perm (Fin n) × Bool =>
      realTranscript f π p.1 p.2 = t)).card =
    (Finset.univ.filter (fun p : Equiv.Perm (Fin n) × Bool =>
      simTranscript f g p.1 p.2 = t)).card := by
  classical
  have hsim_eq : ∀ (σ : Equiv.Perm (Fin n)) (b : Bool),
      simTranscript f g (if b then σ * π⁻¹ else σ) b = realTranscript f π σ b := by
    intro σ b
    cases b
    · rfl
    · simp only [simTranscript, realTranscript, ↓reduceIte, Prod.mk.injEq, and_true]
      funext x
      rw [hπ (x ∘ ⇑(σ * π⁻¹))]
      congr 1
      funext i
      simp [Function.comp_apply, Equiv.Perm.mul_apply]
  refine Finset.card_bij
    (fun p _ => (if p.2 then p.1 * π⁻¹ else p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [hsim_eq p.1 p.2]
    exact hp
  · intro p₁ _ p₂ _ heq
    simp only [Prod.mk.injEq] at heq
    rcases p₁ with ⟨σ₁, b₁⟩
    rcases p₂ with ⟨σ₂, b₂⟩
    simp only at heq
    rcases heq with ⟨h1, rfl⟩
    cases b₁
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [h1]
    · simp only [↓reduceIte] at h1
      have hσ : σ₁ = σ₂ := mul_right_cancel h1
      rw [hσ]
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(if q.2 then q.1 * π else q.1, q.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hback : (if q.2 then (if q.2 then q.1 * π else q.1) * π⁻¹ else (if q.2 then q.1 * π else q.1)) = q.1 := by
        cases q.2 <;> simp
      rw [← hsim_eq, hback]
      exact hq
    · ext
      · cases q.2 <;> simp
      · rfl

private lemma iso_soundness {n : ℕ} (f g : BoolFn n) (hnot : ¬ BoolFnIso f g)
    (h : BoolFn n) (resp : Bool → Equiv.Perm (Fin n)) :
    ¬ (isoVerify f g (h, false, resp false) ∧ isoVerify f g (h, true, resp true)) := by
  rintro ⟨hf, ht⟩
  apply hnot
  let r0 : Equiv.Perm (Fin n) := resp false
  let r1 : Equiv.Perm (Fin n) := resp true
  let r1inv : Equiv.Perm (Fin n) := r1⁻¹
  refine ⟨r1inv * r0, fun x => ?_⟩
  have h1 := ht (x ∘ ⇑r1inv)
  have h2 := hf (x ∘ ⇑r1inv)
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  have hgx : g ((x ∘ ⇑r1inv) ∘ ⇑r1) = g x := by
    congr 1
    funext i
    simp [Function.comp_apply, r1inv]
  have hfx : f ((x ∘ ⇑r1inv) ∘ ⇑r0) = f (x ∘ ⇑(r1inv * r0)) := rfl
  rw [hgx] at h1
  rw [hfx] at h2
  exact h1.symm.trans h2

end OMA.S_tcs500_4754_unconditional_zero_knowledge_for_gap_cir

theorem OMA.solution :
    type_of% @OMA.S_tcs500_4754_unconditional_zero_knowledge_for_gap_cir.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    refine ⟨?_, ?_, ?_⟩
    · intro f ⟨hyes, hno⟩
      have hle : 2 ^ k ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact hno (OMA.S_tcs500_4754_unconditional_zero_knowledge_for_gap_cir.hasCircuitOfSize_mono hle hyes)
    · exact ⟨fun _ => false,
        OMA.S_tcs500_4754_unconditional_zero_knowledge_for_gap_cir.false_hasCircuitOfSize (4 * k) (2 ^ k)⟩
    · exact OMA.S_tcs500_4754_unconditional_zero_knowledge_for_gap_cir.shannon_no_instance
        (OMA.S_tcs500_4754_unconditional_zero_knowledge_for_gap_cir.gap_quarter_bound k hk)
  · intro n s f g hiso
    exact OMA.S_tcs500_4754_unconditional_zero_knowledge_for_gap_cir.hasCircuitOfSize_iso hiso
  · intro n f g
    refine ⟨fun π hπ => ⟨fun σ b =>
        OMA.S_tcs500_4754_unconditional_zero_knowledge_for_gap_cir.iso_completeness f g π hπ σ b,
      fun t =>
        OMA.S_tcs500_4754_unconditional_zero_knowledge_for_gap_cir.iso_pzk f g π hπ t⟩,
      fun hnot h resp =>
        OMA.S_tcs500_4754_unconditional_zero_knowledge_for_gap_cir.iso_soundness f g hnot h resp⟩
