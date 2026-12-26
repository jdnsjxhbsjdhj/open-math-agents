import OMAStatements.S_mo_459614

/-!
Source: https://mathoverflow.net/questions/459614
Credit: @Kay0k1

Given an additive free coordinate on normal invariants and a lift of one, every fiber is parametrized uniquely by the kernel. A surjective structure map gives a simultaneous family of representatives. This does not construct geometric surgery representatives.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_459614.main := by
  intro N S _ p u hu η h
  choose f hf using h
  refine ⟨fun n t => f (n • u + t.val),fun _ _ => hf _,?_⟩
  intro x
  have hpu (n : ℤ) : p (n • u) = n := by simp [hu]
  let t : p.ker := ⟨x - p x • u, by rw [AddMonoidHom.mem_ker, map_sub,hpu,sub_self]⟩
  refine ⟨(p x,t),?_,?_⟩
  · simp [hf,t]
  · rintro ⟨n,y⟩ he
    change η (f (n • u + y.val)) = x at he
    rw [hf] at he
    have e := congrArg p he
    rw [map_add,hpu,show p y.val = 0 from y.property,add_zero] at e
    refine Prod.ext e (Subtype.ext ?_)
    change y.val = x - p x • u
    rw [← e,← he]
    abel
