import OMAStatements.S_tcs500_6551_unleveled_fully_homomorphic_encryption_f

open OMA.S_tcs500_6551_unleveled_fully_homomorphic_encryption_f

private theorem dot_vadd : ∀ (s a b : List Int),
    a.length = b.length → s.length = a.length →
    dot s (vadd a b) = dot s a + dot s b
  | [], [], [], _, _ => by simp [dot, vadd]
  | [], _ :: _, _, _, h2 => by simp at h2
  | _ :: _, [], _, _, h2 => by simp at h2
  | _ :: _, _ :: _, [], h1, _ => by simp at h1
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [List.length_cons] at h1 h2
    simp only [vadd, dot]
    rw [dot_vadd xs ys zs (by omega) (by omega), Int.mul_add]
    omega

private theorem dot_vsmul (k : Int) : ∀ (s a : List Int),
    dot s (vsmul k a) = k * dot s a
  | [], _ => by simp [dot, vsmul]
  | _ :: _, [] => by simp [dot, vsmul]
  | x :: xs, y :: ys => by
    simp only [vsmul, dot, dot_vsmul k xs ys, Int.mul_add]
    have hmul : x * (k * y) = k * (x * y) := by
      rw [← Int.mul_assoc, Int.mul_comm x k, Int.mul_assoc]
    rw [hmul]

private theorem decryptBit_correct (Δ : Int) (s : List Int) (ct : Ciphertext) (m e : Int)
    (henc : Encrypts Δ s ct m e) (hm : m = 0 ∨ m = 1) (herr : (2 * e.natAbs : Int) < Δ) :
    decryptBit Δ s ct = m := by
  unfold Encrypts at henc
  unfold decryptBit
  rw [henc]
  rcases hm with rfl | rfl
  · simp only [Int.zero_mul, Int.zero_add]
    rw [if_neg (by omega)]
  · simp only [Int.one_mul]
    rw [if_pos (by omega)]

private theorem hAdd_encrypts (Δ : Int) (s : List Int) (c₁ c₂ : Ciphertext) (m₁ m₂ e₁ e₂ : Int)
    (hl1 : c₁.a.length = c₂.a.length) (hl2 : s.length = c₁.a.length)
    (h1 : Encrypts Δ s c₁ m₁ e₁) (h2 : Encrypts Δ s c₂ m₂ e₂) :
    Encrypts Δ s (hAdd c₁ c₂) (m₁ + m₂) (e₁ + e₂) := by
  unfold Encrypts phase hAdd at *
  dsimp only
  rw [dot_vadd s c₁.a c₂.a hl1 hl2, Int.add_mul]
  omega

private theorem hSmul_encrypts (Δ : Int) (s : List Int) (k : Int) (c : Ciphertext) (m e : Int)
    (h : Encrypts Δ s c m e) : Encrypts Δ s (hSmul k c) (k * m) (k * e) := by
  unfold Encrypts phase hSmul at *
  dsimp only
  rw [dot_vsmul k s c.a, ← Int.mul_sub, h, Int.mul_add, Int.mul_assoc]

private theorem eval_circuit {ι : Type} (Enc : Bool → Nat → Ciphertext → Prop) (B_boot : Nat)
    (encIn : ι → Ciphertext) (env : ι → Bool)
    (evalGate : (Bool → Bool → Bool) → Ciphertext → Ciphertext → Ciphertext)
    (hIn : ∀ i, Enc (env i) B_boot (encIn i))
    (hGate : ∀ g x y cx cy, Enc x B_boot cx → Enc y B_boot cy →
      Enc (g x y) B_boot (evalGate g cx cy)) :
    ∀ C : Circuit ι, ∃ ct, Enc (evalPlain env C) B_boot ct
  | .input i => ⟨encIn i, hIn i⟩
  | .gate g l r => by
    rcases eval_circuit Enc B_boot encIn env evalGate hIn hGate l with ⟨cl, hcl⟩
    rcases eval_circuit Enc B_boot encIn env evalGate hIn hGate r with ⟨cr, hcr⟩
    exact ⟨evalGate g cl cr, hGate g _ _ cl cr hcl hcr⟩

theorem OMA.solution : type_of% @OMA.S_tcs500_6551_unleveled_fully_homomorphic_encryption_f.main := by
  refine ⟨decryptBit_correct, hAdd_encrypts, ?_, hSmul_encrypts, ?_, ?_⟩
  · intro e₁ e₂ B₁ B₂ h1 h2
    have htri := Int.natAbs_add_le e₁ e₂
    omega
  · intro k e B h
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left k.natAbs h
  · intro ι Enc B_boot encIn env evalGate hIn hGate C
    exact eval_circuit Enc B_boot encIn env evalGate hIn hGate C

