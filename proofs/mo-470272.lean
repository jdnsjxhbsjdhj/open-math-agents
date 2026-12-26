import OMAStatements.S_mo_470272

open OMA.S_mo_470272

namespace OMA.P470272

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {k : ℕ}

def act (g : V ≃ₗ[K] V) (W : Grass K V k) : Grass K V k :=
  ⟨W.1.map (g : V →ₗ[K] V), by rw [LinearEquiv.finrank_map_eq]; exact W.2⟩

instance grassAction : MulAction (V ≃ₗ[K] V) (Grass K V k) where
  smul := act
  one_smul W := by
    apply Subtype.ext
    show W.1.map ((1 : V ≃ₗ[K] V) : V →ₗ[K] V) = W.1
    ext x
    simp [Submodule.mem_map]
  mul_smul g h W := by
    apply Subtype.ext
    show W.1.map ((g * h : V ≃ₗ[K] V) : V →ₗ[K] V) =
      (W.1.map (h : V →ₗ[K] V)).map (g : V →ₗ[K] V)
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨h y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, rfl⟩

theorem part1 (K V : Type) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :
    ∃ _ : MulAction (V ≃ₗ[K] V) (Grass K V k),
      ∀ (g : V ≃ₗ[K] V) (W : Grass K V k), (g • W).1 = W.1.map (g : V →ₗ[K] V) :=
  ⟨grassAction, fun _ _ => rfl⟩

theorem map_line (f : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) (a : K) :
    (line a).map f = Submodule.span K {f ![a, 1]} := by
  rw [line, Submodule.map_span, Set.image_singleton]

theorem line_eq (a b : K) : line a = line b ↔ a = b := by
  constructor
  · intro h
    have hm : ![a, 1] ∈ line b := by rw [← h]; exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp at h0 h1
    rw [h1] at h0
    simpa using h0.symm
  · rintro rfl; rfl

theorem part2 (K : Type) [Field K] :
    (∀ a : K, (line a).map (T0 K) = line (a + 2)) ∧
    (∀ a : K, 1 - 2 * a ≠ 0 → (line a).map (T1 K) = line (a / (1 - 2 * a))) ∧
    (∀ a b : K, line a = line b ↔ a = b) ∧
    (CharZero K → Function.Injective fun n : ℕ => line (2 * (n : K))) := by
  refine ⟨?_, ?_, line_eq, ?_⟩
  · intro a
    rw [map_line, line]
    congr 2
    funext i
    fin_cases i <;> simp [T0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · intro a ha
    rw [map_line, line]
    have ha' : 1 - a * 2 ≠ 0 := by rwa [mul_comm] at ha
    have : T1 K ![a, 1] = (1 - 2 * a) • ![a / (1 - 2 * a), 1] := by
      funext i
      fin_cases i <;> simp [T1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> first | (field_simp; ring) | field_simp | ring
    rw [this, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ ha)]
  · intro hK m n hmn
    have := (line_eq _ _).mp hmn
    have : (m : K) = n := by
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      exact mul_left_cancel₀ h2 this
    exact_mod_cast this

end OMA.P470272

open OMA.P470272 in
theorem OMA.solution : type_of% @OMA.S_mo_470272.main :=
  ⟨part1, part2⟩
