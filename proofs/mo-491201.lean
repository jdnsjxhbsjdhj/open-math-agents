import OMAStatements.S_mo_491201

/-!
# Relative consistency by interpretations needs only a feasible proof translation

Source: https://mathoverflow.net/questions/491201
Credit: @Kay0k1
-/

namespace Mo491201

open OMA.S_mo_491201

lemma up_comp (σ τ : ℕ → ℕ) : up σ ∘ up τ = up (σ ∘ τ) := by
  funext n
  cases n <;> rfl

lemma ren_ren (φ : Fm) : ∀ σ τ : ℕ → ℕ, ren σ (ren τ φ) = ren (σ ∘ τ) φ := by
  induction φ with
  | mem i j => exact fun _ _ => rfl
  | eq i j => exact fun _ _ => rfl
  | bot => exact fun _ _ => rfl
  | imp φ ψ ih ih' => exact fun σ τ => congrArg₂ Fm.imp (ih σ τ) (ih' σ τ)
  | all φ ih =>
    intro σ τ
    have := ih (up σ) (up τ)
    rw [up_comp] at this
    exact congrArg Fm.all this

lemma len_ren (φ : Fm) : ∀ σ : ℕ → ℕ, len (ren σ φ) = len φ := by
  induction φ with
  | mem i j => exact fun _ => rfl
  | eq i j => exact fun _ => rfl
  | bot => exact fun _ => rfl
  | imp φ ψ ih ih' =>
    intro σ
    simp only [ren, len, ih, ih']
  | all φ ih =>
    intro σ
    simp only [ren, len, ih]

lemma len_pos (φ : Fm) : 1 ≤ len φ := by
  cases φ <;> simp [len]

variable (I : Interp)

lemma tr_ren (φ : Fm) : ∀ σ : ℕ → ℕ, I.tr (ren σ φ) = ren σ (I.tr φ) := by
  have h2 : ∀ (σ : ℕ → ℕ) (i j : ℕ), σ ∘ two i j = two (σ i) (σ j) := fun σ i j => by
    funext n
    simp only [Function.comp, two]
    split_ifs <;> rfl
  induction φ with
  | mem i j =>
    intro σ
    simp only [ren, Interp.tr, ren_ren, h2]
  | eq i j =>
    intro σ
    simp only [ren, Interp.tr, ren_ren, h2]
  | bot => exact fun _ => rfl
  | imp φ ψ ih ih' => exact fun σ => congrArg₂ Fm.imp (ih σ) (ih' σ)
  | all φ ih =>
    intro σ
    have h0 : up σ ∘ (fun _ : ℕ => 0) = fun _ => 0 := rfl
    simp only [ren, Interp.tr, ren_ren, h0, ih]

lemma len_tr (φ : Fm) : len (I.tr φ) ≤ I.size * len φ := by
  have h : I.size = len I.dom + len I.memF + len I.eqF + 2 := rfl
  induction φ with
  | mem i j =>
    simp only [Interp.tr, len_ren, len]
    omega
  | eq i j =>
    simp only [Interp.tr, len_ren, len]
    omega
  | bot =>
    simp only [Interp.tr, len]
    omega
  | imp φ ψ ih ih' =>
    simp only [Interp.tr, len, Nat.mul_add]
    omega
  | all φ ih =>
    simp only [Interp.tr, len, len_ren, Nat.mul_add]
    omega

lemma weak {T : Set Fm} {n : ℕ} {Γ : List Fm} {φ : Fm} (h : Pf T n Γ φ) :
    ∀ {Δ : List Fm}, Γ ⊆ Δ → Pf T n Δ φ := by
  induction h with
  | ax h => exact fun _ => .ax h
  | hyp h => exact fun hs => .hyp (hs h)
  | impI _ ih => exact fun hs => .impI (ih (List.cons_subset_cons _ hs))
  | impE _ _ ih ih' => exact fun hs => .impE (ih hs) (ih' hs)
  | raa _ ih => exact fun hs => .raa (ih (List.cons_subset_cons _ hs))
  | allI _ ih => exact fun hs => .allI (ih (List.map_subset _ hs))
  | allE k _ ih => exact fun hs => .allE k (ih hs)

/-- The formula saying that the variable `k` is in the domain. -/
def Dm (k : ℕ) : Fm := ren (fun _ => k) I.dom

lemma ren_Dm (σ : ℕ → ℕ) (k : ℕ) : ren σ (Dm I k) = Dm I (σ k) := by
  rw [Dm, ren_ren]
  rfl

lemma len_Dm (k : ℕ) : len (Dm I k) = len I.dom := len_ren _ _

lemma len_le {T : Set Fm} {n : ℕ} {Γ : List Fm} {φ : Fm} (h : Pf T n Γ φ) : len φ ≤ n := by
  cases h with
  | allE k h =>
    rw [len_ren]
    omega
  | _ => omega

/-- The translation of derivations. -/
lemma trans {S T : Set Fm} (hS : ∀ φ ∈ S, Sentence φ) {P : ℕ → ℕ} (hP : Monotone P) {N : ℕ}
    (hT : ∀ φ ∈ S, ∃ m ≤ P (len φ), Pf T m [] (I.tr φ)) {n : ℕ} {Γ : List Fm} {φ : Fm}
    (h : Pf S n Γ φ) : n ≤ N → ∀ (ρ : ℕ → ℕ) (Δ : List Fm), (∀ k, Dm I (ρ k) ∈ Δ) →
      (∀ γ ∈ Γ, I.tr (ren ρ γ) ∈ Δ) →
      ∃ m ≤ n * (4 * I.size + P N), Pf T m Δ (I.tr (ren ρ φ)) := by
  have hc : I.size = len I.dom + len I.memF + len I.eqF + 2 := rfl
  have hlen : ∀ (ρ : ℕ → ℕ) (φ : Fm), len (I.tr (ren ρ φ)) ≤ I.size * len φ := fun ρ φ => by
    have := len_tr I (ren ρ φ)
    rwa [len_ren] at this
  have hK : ∀ l : ℕ, l * (4 * I.size + P N) = 4 * (I.size * l) + l * P N := fun l => by ring
  induction h with
  | @ax Γ φ hφ =>
    intro hN ρ Δ hd hΓ
    obtain ⟨m, hm, h⟩ := hT φ hφ
    rw [hS φ hφ ρ]
    refine ⟨m, hm.trans ((hP hN).trans ?_), weak h (List.nil_subset _)⟩
    calc P N ≤ 4 * I.size + P N := Nat.le_add_left _ _
      _ = 1 * (4 * I.size + P N) := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (len_pos φ)
  | @hyp Γ φ hφ =>
    intro hN ρ Δ hd hΓ
    refine ⟨_, ?_, .hyp (hΓ φ hφ)⟩
    have := hlen ρ φ
    rw [hK]
    omega
  | @impI n Γ φ ψ h ih =>
    intro hN ρ Δ hd hΓ
    obtain ⟨m, hm, h'⟩ := ih (by omega) ρ (I.tr (ren ρ φ) :: Δ) (fun k => .tail _ (hd k))
      fun γ hγ => by
        rcases List.mem_cons.1 hγ with rfl | hγ
        · exact .head _
        · exact .tail _ (hΓ γ hγ)
    refine ⟨_, ?_, .impI h'⟩
    have h1 : len (.imp (I.tr (ren ρ φ)) (I.tr (ren ρ ψ))) ≤ I.size * len (.imp φ ψ) :=
      hlen ρ (.imp φ ψ)
    rw [Nat.add_mul, hK (len _)]
    omega
  | @impE m n Γ φ ψ h h' ih ih' =>
    intro hN ρ Δ hd hΓ
    obtain ⟨m1, hm1, h1⟩ := ih (by omega) ρ Δ hd hΓ
    obtain ⟨m2, hm2, h2⟩ := ih' (by omega) ρ Δ hd hΓ
    refine ⟨_, ?_, .impE h1 h2⟩
    have h3 := hlen ρ ψ
    rw [Nat.add_mul, Nat.add_mul, hK (len _)]
    omega
  | @raa n Γ φ h ih =>
    intro hN ρ Δ hd hΓ
    obtain ⟨m, hm, h'⟩ := ih (by omega) ρ (.imp (I.tr (ren ρ φ)) .bot :: Δ)
      (fun k => .tail _ (hd k)) fun γ hγ => by
        rcases List.mem_cons.1 hγ with rfl | hγ
        · exact .head _
        · exact .tail _ (hΓ γ hγ)
    refine ⟨_, ?_, .raa h'⟩
    have h1 := hlen ρ φ
    rw [Nat.add_mul, hK (len _)]
    omega
  | @allI n Γ φ h ih =>
    intro hN ρ Δ hd hΓ
    obtain ⟨m, hm, h'⟩ := ih (by omega) (up ρ) (Dm I 0 :: Δ.map (ren Nat.succ)) (fun k => by
        cases k with
        | zero => exact .head _
        | succ k =>
          refine .tail _ (List.mem_map.2 ⟨_, hd k, ?_⟩)
          rw [ren_Dm]
          rfl) fun γ hγ => by
        obtain ⟨γ', hγ', rfl⟩ := List.mem_map.1 hγ
        refine .tail _ (List.mem_map.2 ⟨_, hΓ γ' hγ', ?_⟩)
        rw [← tr_ren, ren_ren, ren_ren]
        rfl
    have h'' : Pf T (m + len (.imp (Dm I 0) (I.tr (ren (up ρ) φ))) +
        len (.all (.imp (Dm I 0) (I.tr (ren (up ρ) φ))))) Δ
        (.all (.imp (Dm I 0) (I.tr (ren (up ρ) φ)))) := .allI (.impI h')
    refine ⟨_, ?_, h''⟩
    have h1 : len (.all (.imp (Dm I 0) (I.tr (ren (up ρ) φ)))) ≤ I.size * len (.all φ) :=
      hlen ρ (.all φ)
    have h2 : len (.all (.imp (Dm I 0) (I.tr (ren (up ρ) φ)))) =
      len (.imp (Dm I 0) (I.tr (ren (up ρ) φ))) + 1 := rfl
    rw [Nat.add_mul, hK (len _)]
    omega
  | @allE n Γ φ k h ih =>
    intro hN ρ Δ hd hΓ
    obtain ⟨m, hm, h'⟩ := ih (by omega) ρ Δ hd hΓ
    have h1 : Pf T m Δ (.all (.imp (Dm I 0) (I.tr (ren (up ρ) φ)))) := h'
    have h2 := Pf.allE (ρ k) h1
    have h3 : ren (inst (ρ k)) (.imp (Dm I 0) (I.tr (ren (up ρ) φ))) =
        .imp (Dm I (ρ k)) (I.tr (ren ρ (ren (inst k) φ))) := by
      have e : inst (ρ k) ∘ up ρ = ρ ∘ inst k := by
        funext n
        cases n <;> rfl
      have e1 : ren (inst (ρ k)) (Dm I 0) = Dm I (ρ k) := ren_Dm I _ _
      have e2 : ren (inst (ρ k)) (I.tr (ren (up ρ) φ)) = I.tr (ren ρ (ren (inst k) φ)) := by
        rw [← tr_ren, ren_ren, ren_ren, e]
      exact congrArg₂ Fm.imp e1 e2
    rw [h3] at h2
    refine ⟨_, ?_, .impE h2 (.hyp (hd k))⟩
    have h4 := hlen (up ρ) φ
    have h5 := hlen ρ (ren (inst k) φ)
    rw [len_ren] at h5
    have h6 : len (.imp (Dm I 0) (I.tr (ren (up ρ) φ))) =
      len (Dm I 0) + len (I.tr (ren (up ρ) φ)) + 1 := rfl
    have h7 : I.size ≤ I.size * len φ := Nat.le_mul_of_pos_right _ (len_pos φ)
    rw [Nat.add_mul, hK (len _), h6, len_Dm, len_Dm]
    omega

lemma final {S T : Set Fm} (hS : ∀ φ ∈ S, Sentence φ) {p : ℕ → ℕ} (hp : Monotone p) {d : ℕ}
    (hT : ∀ φ ∈ S, ∃ m ≤ p (len φ), Pf T m [] (I.tr φ))
    (hd : Pf T d [] (I.tr (.imp (.all .bot) .bot))) {n : ℕ} {φ : Fm} (hφ : Sentence φ)
    (h : Pf S n [] φ) :
    ∃ m ≤ n * (6 * I.size + p n) + d + 3 * I.size, Pf T m [] (I.tr φ) := by
  have hc : I.size = len I.dom + len I.memF + len I.eqF + 2 := rfl
  have hφ' : ∀ σ, ren σ (I.tr φ) = I.tr φ := fun σ => by rw [← tr_ren, hφ]
  obtain ⟨m, hm, h1⟩ := trans I hS hp hT h le_rfl (fun _ => 0) [Dm I 0]
    (fun _ => .head _) fun γ hγ => absurd hγ List.not_mem_nil
  rw [hφ] at h1
  let ν : Fm := .imp (I.tr φ) .bot
  have hν : [ν].map (ren Nat.succ) = [ν] := by
    have : ren Nat.succ ν = ν := congrArg₂ Fm.imp (hφ' _) rfl
    simp [this]
  have h2 : Pf T _ [Dm I 0, ν] .bot := .impE (.hyp (.tail _ (.head _)))
    (weak h1 fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact .head _
      · exact absurd hx List.not_mem_nil)
  have h3 := Pf.impI h2
  rw [← hν] at h3
  have h4 := Pf.raa (.impE (weak hd (List.nil_subset [ν])) (.allI h3))
  refine ⟨_, ?_, h4⟩
  have e6 := len_tr I φ
  have e7 : I.size * len φ ≤ I.size * n := Nat.mul_le_mul_left _ (len_le h)
  have e8 : n * (4 * I.size + p n) = 4 * (I.size * n) + n * p n := by ring
  have e9 : n * (6 * I.size + p n) = 6 * (I.size * n) + n * p n := by ring
  have e4 : len (I.tr .bot) = 1 := rfl
  have e5 : len (ren (fun _ => 0) I.dom) = len I.dom := len_ren _ _
  have e10 := len_pos I.memF
  have e11 := len_pos I.eqF
  have e12 := len_pos I.dom
  rw [e8] at hm
  rw [e9]
  simp only [len, len_Dm]
  omega

end Mo491201

open OMA.S_mo_491201 Mo491201 in
theorem OMA.solution : type_of% @OMA.S_mo_491201.main := by
  intro S T I p d hS hp hT hd
  have key := fun n (h : Pf S n [] .bot) => final I hS hp hT hd (φ := .bot) (fun _ => rfl) h
  refine ⟨fun n φ hφ h => final I hS hp hT hd hφ h, key, fun hC n h => ?_⟩
  obtain ⟨m, -, h'⟩ := key n h
  exact hC m h'
