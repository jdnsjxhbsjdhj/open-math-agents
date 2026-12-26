import OMAStatements.S_mo_299672
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_299672.main := by
  intro C D E _ _ _ dr et α t S hS k x hx
  induction hx with
  | unit => simp
  | @mul k y z hz hy ih =>
    simp only [map_mul, hS z hz, ih, pow_succ]
    ring
  | @sub k y z hy hz ihy ihz =>
    simp only [map_sub, ihy, ihz]
    ring
