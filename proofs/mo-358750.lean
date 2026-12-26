import OMAStatements.S_mo_358750

/-!
Source: https://mathoverflow.net/questions/358750
Credit: @Kay0k1

Covariant Bianchi obstruction for three commuting coordinate derivations in an associative algebra. The pointwise consequence excludes curvature vanishing at a point with nonzero cyclic derivative. This is a local matrix model and gives no global sufficiency criterion.
-/

-- Shorter proof by KoaOkano.
open OMA.S_mo_358750

theorem OMA.solution : type_of% @OMA.S_mo_358750.main := by
  intro R _ X Y Z hx hy hz p q r a b c S _ φ ha hb hc
  let u := curv Y Z b c
  let v := curv Z X c a
  let w := curv X Y a b
  have h : X u + Y v + Z w =
      (u*a-a*u) + (v*b-b*v) + (w*c-c*w) := by
    simp only [u,v,w,curv,map_add,map_sub,hx,hy,hz,p c,q a,r b]
    noncomm_ring
  erw [h]
  simp [u,v,w,ha,hb,hc]
