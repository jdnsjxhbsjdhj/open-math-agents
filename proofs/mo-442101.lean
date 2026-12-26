import OMAStatements.S_mo_442101

theorem OMA.solution : type_of% @OMA.S_mo_442101.main := by
  intro C D L d₁ d₂
  let φ : ∀ B : D.Obj, C.Hom (d₁.R.obj B) (d₂.R.obj B) :=
    fun B => C.comp (d₂.coev (d₁.R.obj B)) (d₂.R.map (d₁.ev B))
  let ψ : ∀ B : D.Obj, C.Hom (d₂.R.obj B) (d₁.R.obj B) :=
    fun B => C.comp (d₁.coev (d₂.R.obj B)) (d₁.R.map (d₂.ev B))
  have h_ev : ∀ B, D.comp (L.map (φ B)) (d₂.ev B) = d₁.ev B := by
    intro B
    calc
      D.comp (L.map (φ B)) (d₂.ev B)
          = D.comp (D.comp (L.map (d₂.coev (d₁.R.obj B))) (L.map (d₂.R.map (d₁.ev B)))) (d₂.ev B) := by
              rw [L.map_comp]
      _ = D.comp (L.map (d₂.coev (d₁.R.obj B))) (D.comp (L.map (d₂.R.map (d₁.ev B))) (d₂.ev B)) := by
              rw [D.comp_assoc]
      _ = D.comp (L.map (d₂.coev (d₁.R.obj B))) (D.comp (d₂.ev (L.obj (d₁.R.obj B))) (d₁.ev B)) := by
              rw [d₂.ev_nat]
      _ = D.comp (D.comp (L.map (d₂.coev (d₁.R.obj B))) (d₂.ev (L.obj (d₁.R.obj B)))) (d₁.ev B) := by
              rw [← D.comp_assoc]
      _ = D.comp (D.id (L.obj (d₁.R.obj B))) (d₁.ev B) := by
              rw [d₂.zig_left]
      _ = d₁.ev B := by
              rw [D.id_comp]
  have h_ev_ψ : ∀ B, D.comp (L.map (ψ B)) (d₁.ev B) = d₂.ev B := by
    intro B
    calc
      D.comp (L.map (ψ B)) (d₁.ev B)
          = D.comp (D.comp (L.map (d₁.coev (d₂.R.obj B))) (L.map (d₁.R.map (d₂.ev B)))) (d₁.ev B) := by
              rw [L.map_comp]
      _ = D.comp (L.map (d₁.coev (d₂.R.obj B))) (D.comp (L.map (d₁.R.map (d₂.ev B))) (d₁.ev B)) := by
              rw [D.comp_assoc]
      _ = D.comp (L.map (d₁.coev (d₂.R.obj B))) (D.comp (d₁.ev (L.obj (d₂.R.obj B))) (d₂.ev B)) := by
              rw [d₁.ev_nat]
      _ = D.comp (D.comp (L.map (d₁.coev (d₂.R.obj B))) (d₁.ev (L.obj (d₂.R.obj B)))) (d₂.ev B) := by
              rw [← D.comp_assoc]
      _ = D.comp (D.id (L.obj (d₂.R.obj B))) (d₂.ev B) := by
              rw [d₁.zig_left]
      _ = d₂.ev B := by
              rw [D.id_comp]
  have h_uniq : ∀ (B : D.Obj) (θ : C.Hom (d₁.R.obj B) (d₂.R.obj B)),
      D.comp (L.map θ) (d₂.ev B) = d₁.ev B → θ = φ B := by
    intro B θ hθ
    calc
      θ = C.comp θ (C.id (d₂.R.obj B)) := (C.comp_id θ).symm
      _ = C.comp θ (C.comp (d₂.coev (d₂.R.obj B)) (d₂.R.map (d₂.ev B))) := by
              rw [d₂.zig_right]
      _ = C.comp (C.comp θ (d₂.coev (d₂.R.obj B))) (d₂.R.map (d₂.ev B)) := by
              rw [← C.comp_assoc]
      _ = C.comp (C.comp (d₂.coev (d₁.R.obj B)) (d₂.R.map (L.map θ))) (d₂.R.map (d₂.ev B)) := by
              rw [d₂.coev_nat]
      _ = C.comp (d₂.coev (d₁.R.obj B)) (C.comp (d₂.R.map (L.map θ)) (d₂.R.map (d₂.ev B))) := by
              rw [C.comp_assoc]
      _ = C.comp (d₂.coev (d₁.R.obj B)) (d₂.R.map (D.comp (L.map θ) (d₂.ev B))) := by
              rw [← d₂.R.map_comp]
      _ = C.comp (d₂.coev (d₁.R.obj B)) (d₂.R.map (d₁.ev B)) := by
              rw [hθ]
  have h_uniq_self₁ : ∀ (B : D.Obj) (θ : C.Hom (d₁.R.obj B) (d₁.R.obj B)),
      D.comp (L.map θ) (d₁.ev B) = d₁.ev B → θ = C.id (d₁.R.obj B) := by
    intro B θ hθ
    calc
      θ = C.comp θ (C.id (d₁.R.obj B)) := (C.comp_id θ).symm
      _ = C.comp θ (C.comp (d₁.coev (d₁.R.obj B)) (d₁.R.map (d₁.ev B))) := by
              rw [d₁.zig_right]
      _ = C.comp (C.comp θ (d₁.coev (d₁.R.obj B))) (d₁.R.map (d₁.ev B)) := by
              rw [← C.comp_assoc]
      _ = C.comp (C.comp (d₁.coev (d₁.R.obj B)) (d₁.R.map (L.map θ))) (d₁.R.map (d₁.ev B)) := by
              rw [d₁.coev_nat]
      _ = C.comp (d₁.coev (d₁.R.obj B)) (C.comp (d₁.R.map (L.map θ)) (d₁.R.map (d₁.ev B))) := by
              rw [C.comp_assoc]
      _ = C.comp (d₁.coev (d₁.R.obj B)) (d₁.R.map (D.comp (L.map θ) (d₁.ev B))) := by
              rw [← d₁.R.map_comp]
      _ = C.comp (d₁.coev (d₁.R.obj B)) (d₁.R.map (d₁.ev B)) := by
              rw [hθ]
      _ = C.id (d₁.R.obj B) := d₁.zig_right B
  have h_uniq_self₂ : ∀ (B : D.Obj) (θ : C.Hom (d₂.R.obj B) (d₂.R.obj B)),
      D.comp (L.map θ) (d₂.ev B) = d₂.ev B → θ = C.id (d₂.R.obj B) := by
    intro B θ hθ
    calc
      θ = C.comp θ (C.id (d₂.R.obj B)) := (C.comp_id θ).symm
      _ = C.comp θ (C.comp (d₂.coev (d₂.R.obj B)) (d₂.R.map (d₂.ev B))) := by
              rw [d₂.zig_right]
      _ = C.comp (C.comp θ (d₂.coev (d₂.R.obj B))) (d₂.R.map (d₂.ev B)) := by
              rw [← C.comp_assoc]
      _ = C.comp (C.comp (d₂.coev (d₂.R.obj B)) (d₂.R.map (L.map θ))) (d₂.R.map (d₂.ev B)) := by
              rw [d₂.coev_nat]
      _ = C.comp (d₂.coev (d₂.R.obj B)) (C.comp (d₂.R.map (L.map θ)) (d₂.R.map (d₂.ev B))) := by
              rw [C.comp_assoc]
      _ = C.comp (d₂.coev (d₂.R.obj B)) (d₂.R.map (D.comp (L.map θ) (d₂.ev B))) := by
              rw [← d₂.R.map_comp]
      _ = C.comp (d₂.coev (d₂.R.obj B)) (d₂.R.map (d₂.ev B)) := by
              rw [hθ]
      _ = C.id (d₂.R.obj B) := d₂.zig_right B
  refine ⟨φ, ψ, ?_, ?_, h_ev, ?_, h_uniq⟩
  · intro B
    refine h_uniq_self₁ B (C.comp (φ B) (ψ B)) ?_
    rw [L.map_comp, D.comp_assoc, h_ev_ψ, h_ev]
  · intro B
    refine h_uniq_self₂ B (C.comp (ψ B) (φ B)) ?_
    rw [L.map_comp, D.comp_assoc, h_ev, h_ev_ψ]
  · intro A
    calc
      C.comp (d₁.coev A) (φ (L.obj A))
          = C.comp (d₁.coev A) (C.comp (d₂.coev (d₁.R.obj (L.obj A))) (d₂.R.map (d₁.ev (L.obj A)))) := rfl
      _ = C.comp (C.comp (d₁.coev A) (d₂.coev (d₁.R.obj (L.obj A)))) (d₂.R.map (d₁.ev (L.obj A))) := by
              rw [← C.comp_assoc]
      _ = C.comp (C.comp (d₂.coev A) (d₂.R.map (L.map (d₁.coev A)))) (d₂.R.map (d₁.ev (L.obj A))) := by
              rw [d₂.coev_nat]
      _ = C.comp (d₂.coev A) (C.comp (d₂.R.map (L.map (d₁.coev A))) (d₂.R.map (d₁.ev (L.obj A)))) := by
              rw [C.comp_assoc]
      _ = C.comp (d₂.coev A) (d₂.R.map (D.comp (L.map (d₁.coev A)) (d₁.ev (L.obj A)))) := by
              rw [← d₂.R.map_comp]
      _ = C.comp (d₂.coev A) (d₂.R.map (D.id (L.obj A))) := by
              rw [d₁.zig_left]
      _ = C.comp (d₂.coev A) (C.id (d₂.R.obj (L.obj A))) := by
              rw [d₂.R.map_id]
      _ = d₂.coev A := C.comp_id (d₂.coev A)
