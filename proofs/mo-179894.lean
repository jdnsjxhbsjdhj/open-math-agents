import OMAStatements.S_mo_179894

open OMA.S_mo_179894

theorem OMA.solution : type_of% @OMA.S_mo_179894.main := by
  intro d hd
  unfold cone
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨ha,hb,hab⟩ := (h a b).mpr ⟨0,0,by simp⟩
    have e : d ∣ 1 + (2*d-1) := by
      rw [show 1 + (2*d-1) = 2*d by omega]
      exact dvd_mul_left _ _
    obtain ⟨i,j,_,hi,_⟩ := (h 1 (2*d-1)).mp ⟨by omega,by omega,e⟩
    rw [add_comm] at e
    obtain ⟨k,l,_,_,hl⟩ := (h (2*d-1) 1).mp ⟨by omega,by omega,e⟩
    rwa [show a+b = 2 by omega] at hab
  · intro h
    refine ⟨1,1,fun x y => ?_⟩
    constructor
    · rintro ⟨hx,hy,hxy⟩
      exact ⟨x-1,y-1,by rw [show x-1+(y-1) = x+y-2 by omega]; exact Nat.dvd_sub hxy h,by omega,by omega⟩
    · rintro ⟨i,j,hij,rfl,rfl⟩
      exact ⟨by omega,by omega,by rw [show 1+i+(1+j) = 2+(i+j) by omega]; exact dvd_add h hij⟩
