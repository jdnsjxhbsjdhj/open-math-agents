import OMAStatements.S_mo_485515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_485515.main := by
  intro G P Q K _ _ _ _ _ _ _ f g t u d e S hS ht hu hd he h hf hg
  have h1 : t = u := Continuous.ext_on hS ht hu fun x hx => (h x hx).1
  have h2 : d = e := Continuous.ext_on hS hd he fun x hx => (h x hx).2
  have hk : f.ker = g.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hf, hg, h1, h2]
  exact ⟨hk, ⟨(QuotientGroup.quotientKerEquivRange f).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hk).trans
      (QuotientGroup.quotientKerEquivRange g))⟩⟩
