import OMAStatements.S_mo_375192

/-!
Source: https://mathoverflow.net/questions/375192
Credit: @Kay0k1

Lie integration as a universal arrow from an algebra A to differentiation D.
We give a sufficient preservation criterion for enlargement: every new
target is an equalizer of two maps between old targets, still an equalizer
after differentiation. Only the mapping properties out of the proposed
integration G and out of A are needed. The old Hom bijections are input;
no assertion that particular smooth categories meet the criterion is made.
-/

open OMA.S_mo_375192
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_375192.main := by
  intro C L _ _ D A G u old h cover X
  obtain ⟨Y,Z,i,p,q,hy,hz,e,⟨mi,liftG⟩,⟨md,_⟩⟩ := cover X
  constructor
  · intro f g eq
    apply mi
    apply (h Y hy).1
    change u ≫ D.map (f ≫ i) = u ≫ D.map (g ≫ i)
    change u ≫ D.map f = u ≫ D.map g at eq
    rw [D.map_comp, D.map_comp, ← Category.assoc, eq, Category.assoc]
  · intro a
    obtain ⟨b,hb⟩ := (h Y hy).2 (a ≫ D.map i)
    change u ≫ D.map b = a ≫ D.map i at hb
    have hb' : b ≫ p = b ≫ q := by
      apply (h Z hz).1
      change u ≫ D.map (b ≫ p) = u ≫ D.map (b ≫ q)
      rw [D.map_comp, D.map_comp, ← Category.assoc, hb,
        ← Category.assoc u, hb, Category.assoc, Category.assoc,
        ← D.map_comp, ← D.map_comp, e]
    obtain ⟨g,hg⟩ := liftG b hb'
    refine ⟨g, md _ _ ?_⟩
    change (u ≫ D.map g) ≫ D.map i = a ≫ D.map i
    rw [Category.assoc, ← D.map_comp, hg, hb]
