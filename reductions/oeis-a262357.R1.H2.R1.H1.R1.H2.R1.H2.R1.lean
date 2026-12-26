import OMAReductions.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a262357.R1.H2.R1.H1.R1.H2.R1 at n = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a262357

private theorem exists_301 (hpos : 0<301) (h4 : ¬4∣301) (hc : (∀ u v : ℕ, 0<u → 301≠u^2+v^2 ∧ 301≠2*u^2+v^2 ∧ 301≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 301 w x y z :=
  have h := hc 3 16 (by decide)
  absurd rfl (h.2.2 : 301≠5*3^2+16^2)
private theorem exists_302 (hpos : 0<302) (h4 : ¬4∣302) (hc : (∀ u v : ℕ, 0<u → 302≠u^2+v^2 ∧ 302≠2*u^2+v^2 ∧ 302≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 302 w x y z :=
  ⟨1, 11, 12, 6, by unfold P; exact ⟨by norm_num, by norm_num, ⟨709, by norm_num⟩⟩⟩
private theorem exists_303 (hpos : 0<303) (h4 : ¬4∣303) (hc : (∀ u v : ℕ, 0<u → 303≠u^2+v^2 ∧ 303≠2*u^2+v^2 ∧ 303≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 303 w x y z :=
  ⟨2, 15, 7, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨395, by norm_num⟩⟩⟩
private theorem exists_304 (hpos : 0<304) (h4 : ¬4∣304) (hc : (∀ u v : ℕ, 0<u → 304≠u^2+v^2 ∧ 304≠2*u^2+v^2 ∧ 304≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 304 w x y z :=
  absurd (by decide) h4
private theorem exists_305 (hpos : 0<305) (h4 : ¬4∣305) (hc : (∀ u v : ℕ, 0<u → 305≠u^2+v^2 ∧ 305≠2*u^2+v^2 ∧ 305≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 305 w x y z :=
  have h := hc 4 17 (by decide)
  absurd rfl (h.1 : 305≠1*4^2+17^2)
private theorem exists_306 (hpos : 0<306) (h4 : ¬4∣306) (hc : (∀ u v : ℕ, 0<u → 306≠u^2+v^2 ∧ 306≠2*u^2+v^2 ∧ 306≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 306 w x y z :=
  have h := hc 5 16 (by decide)
  absurd rfl (h.2.1 : 306≠2*5^2+16^2)
private theorem exists_307 (hpos : 0<307) (h4 : ¬4∣307) (hc : (∀ u v : ℕ, 0<u → 307≠u^2+v^2 ∧ 307≠2*u^2+v^2 ∧ 307≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 307 w x y z :=
  have h := hc 3 17 (by decide)
  absurd rfl (h.2.1 : 307≠2*3^2+17^2)
private theorem exists_308 (hpos : 0<308) (h4 : ¬4∣308) (hc : (∀ u v : ℕ, 0<u → 308≠u^2+v^2 ∧ 308≠2*u^2+v^2 ∧ 308≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 308 w x y z :=
  absurd (by decide) h4
private theorem exists_309 (hpos : 0<309) (h4 : ¬4∣309) (hc : (∀ u v : ℕ, 0<u → 309≠u^2+v^2 ∧ 309≠2*u^2+v^2 ∧ 309≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 309 w x y z :=
  have h := hc 2 17 (by decide)
  absurd rfl (h.2.2 : 309≠5*2^2+17^2)
private theorem exists_310 (hpos : 0<310) (h4 : ¬4∣310) (hc : (∀ u v : ℕ, 0<u → 310≠u^2+v^2 ∧ 310≠2*u^2+v^2 ∧ 310≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 310 w x y z :=
  ⟨1, 4, 2, 17, by unfold P; exact ⟨by norm_num, by norm_num, ⟨314, by norm_num⟩⟩⟩
private theorem exists_311 (hpos : 0<311) (h4 : ¬4∣311) (hc : (∀ u v : ℕ, 0<u → 311≠u^2+v^2 ∧ 311≠2*u^2+v^2 ∧ 311≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 311 w x y z :=
  ⟨2, 3, 17, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨471, by norm_num⟩⟩⟩
private theorem exists_312 (hpos : 0<312) (h4 : ¬4∣312) (hc : (∀ u v : ℕ, 0<u → 312≠u^2+v^2 ∧ 312≠2*u^2+v^2 ∧ 312≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 312 w x y z :=
  absurd (by decide) h4
private theorem exists_313 (hpos : 0<313) (h4 : ¬4∣313) (hc : (∀ u v : ℕ, 0<u → 313≠u^2+v^2 ∧ 313≠2*u^2+v^2 ∧ 313≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 313 w x y z :=
  have h := hc 12 13 (by decide)
  absurd rfl (h.1 : 313≠1*12^2+13^2)
private theorem exists_314 (hpos : 0<314) (h4 : ¬4∣314) (hc : (∀ u v : ℕ, 0<u → 314≠u^2+v^2 ∧ 314≠2*u^2+v^2 ∧ 314≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 314 w x y z :=
  have h := hc 5 17 (by decide)
  absurd rfl (h.1 : 314≠1*5^2+17^2)
private theorem exists_315 (hpos : 0<315) (h4 : ¬4∣315) (hc : (∀ u v : ℕ, 0<u → 315≠u^2+v^2 ∧ 315≠2*u^2+v^2 ∧ 315≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 315 w x y z :=
  ⟨3, 12, 9, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨774, by norm_num⟩⟩⟩
private theorem exists_316 (hpos : 0<316) (h4 : ¬4∣316) (hc : (∀ u v : ℕ, 0<u → 316≠u^2+v^2 ∧ 316≠2*u^2+v^2 ∧ 316≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 316 w x y z :=
  absurd (by decide) h4
private theorem exists_317 (hpos : 0<317) (h4 : ¬4∣317) (hc : (∀ u v : ℕ, 0<u → 317≠u^2+v^2 ∧ 317≠2*u^2+v^2 ∧ 317≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 317 w x y z :=
  have h := hc 11 14 (by decide)
  absurd rfl (h.1 : 317≠1*11^2+14^2)
private theorem exists_318 (hpos : 0<318) (h4 : ¬4∣318) (hc : (∀ u v : ℕ, 0<u → 318≠u^2+v^2 ∧ 318≠2*u^2+v^2 ∧ 318≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 318 w x y z :=
  ⟨1, 16, 5, 6, by unfold P; exact ⟨by norm_num, by norm_num, ⟨324, by norm_num⟩⟩⟩
private theorem exists_319 (hpos : 0<319) (h4 : ¬4∣319) (hc : (∀ u v : ℕ, 0<u → 319≠u^2+v^2 ∧ 319≠2*u^2+v^2 ∧ 319≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 319 w x y z :=
  ⟨2, 13, 11, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨589, by norm_num⟩⟩⟩
private theorem exists_320 (hpos : 0<320) (h4 : ¬4∣320) (hc : (∀ u v : ℕ, 0<u → 320≠u^2+v^2 ∧ 320≠2*u^2+v^2 ∧ 320≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 320 w x y z :=
  absurd (by decide) h4
private theorem exists_321 (hpos : 0<321) (h4 : ¬4∣321) (hc : (∀ u v : ℕ, 0<u → 321≠u^2+v^2 ∧ 321≠2*u^2+v^2 ∧ 321≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 321 w x y z :=
  have h := hc 4 17 (by decide)
  absurd rfl (h.2.1 : 321≠2*4^2+17^2)
private theorem exists_322 (hpos : 0<322) (h4 : ¬4∣322) (hc : (∀ u v : ℕ, 0<u → 322≠u^2+v^2 ∧ 322≠2*u^2+v^2 ∧ 322≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 322 w x y z :=
  ⟨1, 4, 4, 17, by unfold P; exact ⟨by norm_num, by norm_num, ⟨614, by norm_num⟩⟩⟩
private theorem exists_323 (hpos : 0<323) (h4 : ¬4∣323) (hc : (∀ u v : ℕ, 0<u → 323≠u^2+v^2 ∧ 323≠2*u^2+v^2 ∧ 323≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 323 w x y z :=
  have h := hc 7 15 (by decide)
  absurd rfl (h.2.1 : 323≠2*7^2+15^2)
private theorem exists_324 (hpos : 0<324) (h4 : ¬4∣324) (hc : (∀ u v : ℕ, 0<u → 324≠u^2+v^2 ∧ 324≠2*u^2+v^2 ∧ 324≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 324 w x y z :=
  absurd (by decide) h4
private theorem exists_325 (hpos : 0<325) (h4 : ¬4∣325) (hc : (∀ u v : ℕ, 0<u → 325≠u^2+v^2 ∧ 325≠2*u^2+v^2 ∧ 325≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 325 w x y z :=
  have h := hc 1 18 (by decide)
  absurd rfl (h.1 : 325≠1*1^2+18^2)
private theorem exists_326 (hpos : 0<326) (h4 : ¬4∣326) (hc : (∀ u v : ℕ, 0<u → 326≠u^2+v^2 ∧ 326≠2*u^2+v^2 ∧ 326≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 326 w x y z :=
  have h := hc 1 18 (by decide)
  absurd rfl (h.2.1 : 326≠2*1^2+18^2)
private theorem exists_327 (hpos : 0<327) (h4 : ¬4∣327) (hc : (∀ u v : ℕ, 0<u → 327≠u^2+v^2 ∧ 327≠2*u^2+v^2 ∧ 327≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 327 w x y z :=
  ⟨2, 5, 17, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨495, by norm_num⟩⟩⟩
private theorem exists_328 (hpos : 0<328) (h4 : ¬4∣328) (hc : (∀ u v : ℕ, 0<u → 328≠u^2+v^2 ∧ 328≠2*u^2+v^2 ∧ 328≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 328 w x y z :=
  absurd (by decide) h4
private theorem exists_329 (hpos : 0<329) (h4 : ¬4∣329) (hc : (∀ u v : ℕ, 0<u → 329≠u^2+v^2 ∧ 329≠2*u^2+v^2 ∧ 329≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 329 w x y z :=
  have h := hc 1 18 (by decide)
  absurd rfl (h.2.2 : 329≠5*1^2+18^2)
private theorem exists_330 (hpos : 0<330) (h4 : ¬4∣330) (hc : (∀ u v : ℕ, 0<u → 330≠u^2+v^2 ∧ 330≠2*u^2+v^2 ∧ 330≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 330 w x y z :=
  ⟨4, 15, 8, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨460, by norm_num⟩⟩⟩
private theorem exists_331 (hpos : 0<331) (h4 : ¬4∣331) (hc : (∀ u v : ℕ, 0<u → 331≠u^2+v^2 ∧ 331≠2*u^2+v^2 ∧ 331≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 331 w x y z :=
  have h := hc 9 13 (by decide)
  absurd rfl (h.2.1 : 331≠2*9^2+13^2)
private theorem exists_332 (hpos : 0<332) (h4 : ¬4∣332) (hc : (∀ u v : ℕ, 0<u → 332≠u^2+v^2 ∧ 332≠2*u^2+v^2 ∧ 332≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 332 w x y z :=
  absurd (by decide) h4
private theorem exists_333 (hpos : 0<333) (h4 : ¬4∣333) (hc : (∀ u v : ℕ, 0<u → 333≠u^2+v^2 ∧ 333≠2*u^2+v^2 ∧ 333≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 333 w x y z :=
  have h := hc 3 18 (by decide)
  absurd rfl (h.1 : 333≠1*3^2+18^2)
private theorem exists_334 (hpos : 0<334) (h4 : ¬4∣334) (hc : (∀ u v : ℕ, 0<u → 334≠u^2+v^2 ∧ 334≠2*u^2+v^2 ∧ 334≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 334 w x y z :=
  have h := hc 3 17 (by decide)
  absurd rfl (h.2.2 : 334≠5*3^2+17^2)
private theorem exists_335 (hpos : 0<335) (h4 : ¬4∣335) (hc : (∀ u v : ℕ, 0<u → 335≠u^2+v^2 ∧ 335≠2*u^2+v^2 ∧ 335≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 335 w x y z :=
  ⟨7, 5, 6, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨935, by norm_num⟩⟩⟩
private theorem exists_336 (hpos : 0<336) (h4 : ¬4∣336) (hc : (∀ u v : ℕ, 0<u → 336≠u^2+v^2 ∧ 336≠2*u^2+v^2 ∧ 336≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 336 w x y z :=
  absurd (by decide) h4
private theorem exists_337 (hpos : 0<337) (h4 : ¬4∣337) (hc : (∀ u v : ℕ, 0<u → 337≠u^2+v^2 ∧ 337≠2*u^2+v^2 ∧ 337≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 337 w x y z :=
  have h := hc 9 16 (by decide)
  absurd rfl (h.1 : 337≠1*9^2+16^2)
private theorem exists_338 (hpos : 0<338) (h4 : ¬4∣338) (hc : (∀ u v : ℕ, 0<u → 338≠u^2+v^2 ∧ 338≠2*u^2+v^2 ∧ 338≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 338 w x y z :=
  have h := hc 7 17 (by decide)
  absurd rfl (h.1 : 338≠1*7^2+17^2)
private theorem exists_339 (hpos : 0<339) (h4 : ¬4∣339) (hc : (∀ u v : ℕ, 0<u → 339≠u^2+v^2 ∧ 339≠2*u^2+v^2 ∧ 339≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 339 w x y z :=
  have h := hc 5 17 (by decide)
  absurd rfl (h.2.1 : 339≠2*5^2+17^2)
private theorem exists_340 (hpos : 0<340) (h4 : ¬4∣340) (hc : (∀ u v : ℕ, 0<u → 340≠u^2+v^2 ∧ 340≠2*u^2+v^2 ∧ 340≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 340 w x y z :=
  absurd (by decide) h4
private theorem exists_341 (hpos : 0<341) (h4 : ¬4∣341) (hc : (∀ u v : ℕ, 0<u → 341≠u^2+v^2 ∧ 341≠2*u^2+v^2 ∧ 341≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 341 w x y z :=
  ⟨1, 18, 4, 0, by unfold P; exact ⟨by norm_num, by norm_num, ⟨162, by norm_num⟩⟩⟩
private theorem exists_342 (hpos : 0<342) (h4 : ¬4∣342) (hc : (∀ u v : ℕ, 0<u → 342≠u^2+v^2 ∧ 342≠2*u^2+v^2 ∧ 342≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 342 w x y z :=
  have h := hc 3 18 (by decide)
  absurd rfl (h.2.1 : 342≠2*3^2+18^2)
private theorem exists_343 (hpos : 0<343) (h4 : ¬4∣343) (hc : (∀ u v : ℕ, 0<u → 343≠u^2+v^2 ∧ 343≠2*u^2+v^2 ∧ 343≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 343 w x y z :=
  ⟨1, 13, 2, 13, by unfold P; exact ⟨by norm_num, by norm_num, ⟨247, by norm_num⟩⟩⟩
private theorem exists_344 (hpos : 0<344) (h4 : ¬4∣344) (hc : (∀ u v : ℕ, 0<u → 344≠u^2+v^2 ∧ 344≠2*u^2+v^2 ∧ 344≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 344 w x y z :=
  absurd (by decide) h4
private theorem exists_345 (hpos : 0<345) (h4 : ¬4∣345) (hc : (∀ u v : ℕ, 0<u → 345≠u^2+v^2 ∧ 345≠2*u^2+v^2 ∧ 345≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 345 w x y z :=
  have h := hc 7 10 (by decide)
  absurd rfl (h.2.2 : 345≠5*7^2+10^2)
private theorem exists_346 (hpos : 0<346) (h4 : ¬4∣346) (hc : (∀ u v : ℕ, 0<u → 346≠u^2+v^2 ∧ 346≠2*u^2+v^2 ∧ 346≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 346 w x y z :=
  have h := hc 11 15 (by decide)
  absurd rfl (h.1 : 346≠1*11^2+15^2)
private theorem exists_347 (hpos : 0<347) (h4 : ¬4∣347) (hc : (∀ u v : ℕ, 0<u → 347≠u^2+v^2 ∧ 347≠2*u^2+v^2 ∧ 347≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 347 w x y z :=
  have h := hc 13 3 (by decide)
  absurd rfl (h.2.1 : 347≠2*13^2+3^2)
private theorem exists_348 (hpos : 0<348) (h4 : ¬4∣348) (hc : (∀ u v : ℕ, 0<u → 348≠u^2+v^2 ∧ 348≠2*u^2+v^2 ∧ 348≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 348 w x y z :=
  absurd (by decide) h4
private theorem exists_349 (hpos : 0<349) (h4 : ¬4∣349) (hc : (∀ u v : ℕ, 0<u → 349≠u^2+v^2 ∧ 349≠2*u^2+v^2 ∧ 349≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 349 w x y z :=
  have h := hc 5 18 (by decide)
  absurd rfl (h.1 : 349≠1*5^2+18^2)
private theorem exists_350 (hpos : 0<350) (h4 : ¬4∣350) (hc : (∀ u v : ℕ, 0<u → 350≠u^2+v^2 ∧ 350≠2*u^2+v^2 ∧ 350≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 350 w x y z :=
  have h := hc 5 15 (by decide)
  absurd rfl (h.2.2 : 350≠5*5^2+15^2)
private theorem exists_351 (hpos : 0<351) (h4 : ¬4∣351) (hc : (∀ u v : ℕ, 0<u → 351≠u^2+v^2 ∧ 351≠2*u^2+v^2 ∧ 351≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 351 w x y z :=
  ⟨2, 17, 3, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨231, by norm_num⟩⟩⟩
private theorem exists_352 (hpos : 0<352) (h4 : ¬4∣352) (hc : (∀ u v : ℕ, 0<u → 352≠u^2+v^2 ∧ 352≠2*u^2+v^2 ∧ 352≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 352 w x y z :=
  absurd (by decide) h4
private theorem exists_353 (hpos : 0<353) (h4 : ¬4∣353) (hc : (∀ u v : ℕ, 0<u → 353≠u^2+v^2 ∧ 353≠2*u^2+v^2 ∧ 353≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 353 w x y z :=
  have h := hc 8 17 (by decide)
  absurd rfl (h.1 : 353≠1*8^2+17^2)
private theorem exists_354 (hpos : 0<354) (h4 : ¬4∣354) (hc : (∀ u v : ℕ, 0<u → 354≠u^2+v^2 ∧ 354≠2*u^2+v^2 ∧ 354≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 354 w x y z :=
  have h := hc 7 16 (by decide)
  absurd rfl (h.2.1 : 354≠2*7^2+16^2)
private theorem exists_355 (hpos : 0<355) (h4 : ¬4∣355) (hc : (∀ u v : ℕ, 0<u → 355≠u^2+v^2 ∧ 355≠2*u^2+v^2 ∧ 355≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 355 w x y z :=
  ⟨1, 16, 7, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨506, by norm_num⟩⟩⟩
private theorem exists_356 (hpos : 0<356) (h4 : ¬4∣356) (hc : (∀ u v : ℕ, 0<u → 356≠u^2+v^2 ∧ 356≠2*u^2+v^2 ∧ 356≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 356 w x y z :=
  absurd (by decide) h4
private theorem exists_357 (hpos : 0<357) (h4 : ¬4∣357) (hc : (∀ u v : ℕ, 0<u → 357≠u^2+v^2 ∧ 357≠2*u^2+v^2 ∧ 357≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 357 w x y z :=
  ⟨2, 9, 16, 4, by unfold P; exact ⟨by norm_num, by norm_num, ⟨658, by norm_num⟩⟩⟩
private theorem exists_358 (hpos : 0<358) (h4 : ¬4∣358) (hc : (∀ u v : ℕ, 0<u → 358≠u^2+v^2 ∧ 358≠2*u^2+v^2 ∧ 358≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 358 w x y z :=
  have h := hc 9 14 (by decide)
  absurd rfl (h.2.1 : 358≠2*9^2+14^2)
private theorem exists_359 (hpos : 0<359) (h4 : ¬4∣359) (hc : (∀ u v : ℕ, 0<u → 359≠u^2+v^2 ∧ 359≠2*u^2+v^2 ∧ 359≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 359 w x y z :=
  ⟨6, 7, 15, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨987, by norm_num⟩⟩⟩
private theorem exists_360 (hpos : 0<360) (h4 : ¬4∣360) (hc : (∀ u v : ℕ, 0<u → 360≠u^2+v^2 ∧ 360≠2*u^2+v^2 ∧ 360≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 360 w x y z :=
  absurd (by decide) h4
private theorem exists_361 (hpos : 0<361) (h4 : ¬4∣361) (hc : (∀ u v : ℕ, 0<u → 361≠u^2+v^2 ∧ 361≠2*u^2+v^2 ∧ 361≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 361 w x y z :=
  have h := hc 6 17 (by decide)
  absurd rfl (h.2.1 : 361≠2*6^2+17^2)
private theorem exists_362 (hpos : 0<362) (h4 : ¬4∣362) (hc : (∀ u v : ℕ, 0<u → 362≠u^2+v^2 ∧ 362≠2*u^2+v^2 ∧ 362≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 362 w x y z :=
  have h := hc 1 19 (by decide)
  absurd rfl (h.1 : 362≠1*1^2+19^2)
private theorem exists_363 (hpos : 0<363) (h4 : ¬4∣363) (hc : (∀ u v : ℕ, 0<u → 363≠u^2+v^2 ∧ 363≠2*u^2+v^2 ∧ 363≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 363 w x y z :=
  have h := hc 1 19 (by decide)
  absurd rfl (h.2.1 : 363≠2*1^2+19^2)
private theorem exists_364 (hpos : 0<364) (h4 : ¬4∣364) (hc : (∀ u v : ℕ, 0<u → 364≠u^2+v^2 ∧ 364≠2*u^2+v^2 ∧ 364≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 364 w x y z :=
  absurd (by decide) h4
private theorem exists_365 (hpos : 0<365) (h4 : ¬4∣365) (hc : (∀ u v : ℕ, 0<u → 365≠u^2+v^2 ∧ 365≠2*u^2+v^2 ∧ 365≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 365 w x y z :=
  have h := hc 2 19 (by decide)
  absurd rfl (h.1 : 365≠1*2^2+19^2)
private theorem exists_366 (hpos : 0<366) (h4 : ¬4∣366) (hc : (∀ u v : ℕ, 0<u → 366≠u^2+v^2 ∧ 366≠2*u^2+v^2 ∧ 366≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 366 w x y z :=
  have h := hc 1 19 (by decide)
  absurd rfl (h.2.2 : 366≠5*1^2+19^2)
private theorem exists_367 (hpos : 0<367) (h4 : ¬4∣367) (hc : (∀ u v : ℕ, 0<u → 367≠u^2+v^2 ∧ 367≠2*u^2+v^2 ∧ 367≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 367 w x y z :=
  ⟨1, 19, 2, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨89, by norm_num⟩⟩⟩
private theorem exists_368 (hpos : 0<368) (h4 : ¬4∣368) (hc : (∀ u v : ℕ, 0<u → 368≠u^2+v^2 ∧ 368≠2*u^2+v^2 ∧ 368≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 368 w x y z :=
  absurd (by decide) h4
private theorem exists_369 (hpos : 0<369) (h4 : ¬4∣369) (hc : (∀ u v : ℕ, 0<u → 369≠u^2+v^2 ∧ 369≠2*u^2+v^2 ∧ 369≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 369 w x y z :=
  have h := hc 2 19 (by decide)
  absurd rfl (h.2.1 : 369≠2*2^2+19^2)
private theorem exists_370 (hpos : 0<370) (h4 : ¬4∣370) (hc : (∀ u v : ℕ, 0<u → 370≠u^2+v^2 ∧ 370≠2*u^2+v^2 ∧ 370≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 370 w x y z :=
  have h := hc 3 19 (by decide)
  absurd rfl (h.1 : 370≠1*3^2+19^2)
private theorem exists_371 (hpos : 0<371) (h4 : ¬4∣371) (hc : (∀ u v : ℕ, 0<u → 371≠u^2+v^2 ∧ 371≠2*u^2+v^2 ∧ 371≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 371 w x y z :=
  ⟨1, 0, 19, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨510, by norm_num⟩⟩⟩
private theorem exists_372 (hpos : 0<372) (h4 : ¬4∣372) (hc : (∀ u v : ℕ, 0<u → 372≠u^2+v^2 ∧ 372≠2*u^2+v^2 ∧ 372≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 372 w x y z :=
  absurd (by decide) h4
private theorem exists_373 (hpos : 0<373) (h4 : ¬4∣373) (hc : (∀ u v : ℕ, 0<u → 373≠u^2+v^2 ∧ 373≠2*u^2+v^2 ∧ 373≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 373 w x y z :=
  have h := hc 7 18 (by decide)
  absurd rfl (h.1 : 373≠1*7^2+18^2)
private theorem exists_374 (hpos : 0<374) (h4 : ¬4∣374) (hc : (∀ u v : ℕ, 0<u → 374≠u^2+v^2 ∧ 374≠2*u^2+v^2 ∧ 374≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 374 w x y z :=
  have h := hc 5 18 (by decide)
  absurd rfl (h.2.1 : 374≠2*5^2+18^2)
private theorem exists_375 (hpos : 0<375) (h4 : ¬4∣375) (hc : (∀ u v : ℕ, 0<u → 375≠u^2+v^2 ∧ 375≠2*u^2+v^2 ∧ 375≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 375 w x y z :=
  ⟨3, 11, 14, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨947, by norm_num⟩⟩⟩
private theorem exists_376 (hpos : 0<376) (h4 : ¬4∣376) (hc : (∀ u v : ℕ, 0<u → 376≠u^2+v^2 ∧ 376≠2*u^2+v^2 ∧ 376≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 376 w x y z :=
  absurd (by decide) h4
private theorem exists_377 (hpos : 0<377) (h4 : ¬4∣377) (hc : (∀ u v : ℕ, 0<u → 377≠u^2+v^2 ∧ 377≠2*u^2+v^2 ∧ 377≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 377 w x y z :=
  have h := hc 4 19 (by decide)
  absurd rfl (h.1 : 377≠1*4^2+19^2)
private theorem exists_378 (hpos : 0<378) (h4 : ¬4∣378) (hc : (∀ u v : ℕ, 0<u → 378≠u^2+v^2 ∧ 378≠2*u^2+v^2 ∧ 378≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 378 w x y z :=
  ⟨1, 0, 19, 4, by unfold P; exact ⟨by norm_num, by norm_num, ⟨680, by norm_num⟩⟩⟩
private theorem exists_379 (hpos : 0<379) (h4 : ¬4∣379) (hc : (∀ u v : ℕ, 0<u → 379≠u^2+v^2 ∧ 379≠2*u^2+v^2 ∧ 379≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 379 w x y z :=
  have h := hc 3 19 (by decide)
  absurd rfl (h.2.1 : 379≠2*3^2+19^2)
private theorem exists_380 (hpos : 0<380) (h4 : ¬4∣380) (hc : (∀ u v : ℕ, 0<u → 380≠u^2+v^2 ∧ 380≠2*u^2+v^2 ∧ 380≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 380 w x y z :=
  absurd (by decide) h4
private theorem exists_381 (hpos : 0<381) (h4 : ¬4∣381) (hc : (∀ u v : ℕ, 0<u → 381≠u^2+v^2 ∧ 381≠2*u^2+v^2 ∧ 381≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 381 w x y z :=
  have h := hc 2 19 (by decide)
  absurd rfl (h.2.2 : 381≠5*2^2+19^2)
private theorem exists_382 (hpos : 0<382) (h4 : ¬4∣382) (hc : (∀ u v : ℕ, 0<u → 382≠u^2+v^2 ∧ 382≠2*u^2+v^2 ∧ 382≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 382 w x y z :=
  ⟨1, 16, 5, 10, by unfold P; exact ⟨by norm_num, by norm_num, ⟨484, by norm_num⟩⟩⟩
private theorem exists_383 (hpos : 0<383) (h4 : ¬4∣383) (hc : (∀ u v : ℕ, 0<u → 383≠u^2+v^2 ∧ 383≠2*u^2+v^2 ∧ 383≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 383 w x y z :=
  ⟨2, 17, 3, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨281, by norm_num⟩⟩⟩
private theorem exists_384 (hpos : 0<384) (h4 : ¬4∣384) (hc : (∀ u v : ℕ, 0<u → 384≠u^2+v^2 ∧ 384≠2*u^2+v^2 ∧ 384≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 384 w x y z :=
  absurd (by decide) h4
private theorem exists_385 (hpos : 0<385) (h4 : ¬4∣385) (hc : (∀ u v : ℕ, 0<u → 385≠u^2+v^2 ∧ 385≠2*u^2+v^2 ∧ 385≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 385 w x y z :=
  ⟨2, 2, 19, 4, by unfold P; exact ⟨by norm_num, by norm_num, ⟨686, by norm_num⟩⟩⟩
private theorem exists_386 (hpos : 0<386) (h4 : ¬4∣386) (hc : (∀ u v : ℕ, 0<u → 386≠u^2+v^2 ∧ 386≠2*u^2+v^2 ∧ 386≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 386 w x y z :=
  have h := hc 5 19 (by decide)
  absurd rfl (h.1 : 386≠1*5^2+19^2)
private theorem exists_387 (hpos : 0<387) (h4 : ¬4∣387) (hc : (∀ u v : ℕ, 0<u → 387≠u^2+v^2 ∧ 387≠2*u^2+v^2 ∧ 387≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 387 w x y z :=
  have h := hc 7 17 (by decide)
  absurd rfl (h.2.1 : 387≠2*7^2+17^2)
private theorem exists_388 (hpos : 0<388) (h4 : ¬4∣388) (hc : (∀ u v : ℕ, 0<u → 388≠u^2+v^2 ∧ 388≠2*u^2+v^2 ∧ 388≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 388 w x y z :=
  absurd (by decide) h4
private theorem exists_389 (hpos : 0<389) (h4 : ¬4∣389) (hc : (∀ u v : ℕ, 0<u → 389≠u^2+v^2 ∧ 389≠2*u^2+v^2 ∧ 389≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 389 w x y z :=
  have h := hc 7 12 (by decide)
  absurd rfl (h.2.2 : 389≠5*7^2+12^2)
private theorem exists_390 (hpos : 0<390) (h4 : ¬4∣390) (hc : (∀ u v : ℕ, 0<u → 390≠u^2+v^2 ∧ 390≠2*u^2+v^2 ∧ 390≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 390 w x y z :=
  ⟨3, 4, 14, 13, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1642, by norm_num⟩⟩⟩
private theorem exists_391 (hpos : 0<391) (h4 : ¬4∣391) (hc : (∀ u v : ℕ, 0<u → 391≠u^2+v^2 ∧ 391≠2*u^2+v^2 ∧ 391≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 391 w x y z :=
  ⟨2, 7, 17, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1099, by norm_num⟩⟩⟩
private theorem exists_392 (hpos : 0<392) (h4 : ¬4∣392) (hc : (∀ u v : ℕ, 0<u → 392≠u^2+v^2 ∧ 392≠2*u^2+v^2 ∧ 392≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 392 w x y z :=
  absurd (by decide) h4
private theorem exists_393 (hpos : 0<393) (h4 : ¬4∣393) (hc : (∀ u v : ℕ, 0<u → 393≠u^2+v^2 ∧ 393≠2*u^2+v^2 ∧ 393≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 393 w x y z :=
  have h := hc 4 19 (by decide)
  absurd rfl (h.2.1 : 393≠2*4^2+19^2)
private theorem exists_394 (hpos : 0<394) (h4 : ¬4∣394) (hc : (∀ u v : ℕ, 0<u → 394≠u^2+v^2 ∧ 394≠2*u^2+v^2 ∧ 394≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 394 w x y z :=
  have h := hc 13 15 (by decide)
  absurd rfl (h.1 : 394≠1*13^2+15^2)
private theorem exists_395 (hpos : 0<395) (h4 : ¬4∣395) (hc : (∀ u v : ℕ, 0<u → 395≠u^2+v^2 ∧ 395≠2*u^2+v^2 ∧ 395≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 395 w x y z :=
  ⟨11, 12, 11, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨462, by norm_num⟩⟩⟩
private theorem exists_396 (hpos : 0<396) (h4 : ¬4∣396) (hc : (∀ u v : ℕ, 0<u → 396≠u^2+v^2 ∧ 396≠2*u^2+v^2 ∧ 396≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 396 w x y z :=
  absurd (by decide) h4
private theorem exists_397 (hpos : 0<397) (h4 : ¬4∣397) (hc : (∀ u v : ℕ, 0<u → 397≠u^2+v^2 ∧ 397≠2*u^2+v^2 ∧ 397≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 397 w x y z :=
  have h := hc 6 19 (by decide)
  absurd rfl (h.1 : 397≠1*6^2+19^2)
private theorem exists_398 (hpos : 0<398) (h4 : ¬4∣398) (hc : (∀ u v : ℕ, 0<u → 398≠u^2+v^2 ∧ 398≠2*u^2+v^2 ∧ 398≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 398 w x y z :=
  ⟨1, 0, 19, 6, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1020, by norm_num⟩⟩⟩
private theorem exists_399 (hpos : 0<399) (h4 : ¬4∣399) (hc : (∀ u v : ℕ, 0<u → 399≠u^2+v^2 ∧ 399≠2*u^2+v^2 ∧ 399≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 399 w x y z :=
  ⟨10, 15, 7, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨475, by norm_num⟩⟩⟩
private theorem exists_400 (hpos : 0<400) (h4 : ¬4∣400) (hc : (∀ u v : ℕ, 0<u → 400≠u^2+v^2 ∧ 400≠2*u^2+v^2 ∧ 400≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 400 w x y z :=
  absurd (by decide) h4
private theorem exists_401 (hpos : 0<401) (h4 : ¬4∣401) (hc : (∀ u v : ℕ, 0<u → 401≠u^2+v^2 ∧ 401≠2*u^2+v^2 ∧ 401≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 401 w x y z :=
  have h := hc 1 20 (by decide)
  absurd rfl (h.1 : 401≠1*1^2+20^2)
private theorem exists_402 (hpos : 0<402) (h4 : ¬4∣402) (hc : (∀ u v : ℕ, 0<u → 402≠u^2+v^2 ∧ 402≠2*u^2+v^2 ∧ 402≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 402 w x y z :=
  have h := hc 1 20 (by decide)
  absurd rfl (h.2.1 : 402≠2*1^2+20^2)
private theorem exists_403 (hpos : 0<403) (h4 : ¬4∣403) (hc : (∀ u v : ℕ, 0<u → 403≠u^2+v^2 ∧ 403≠2*u^2+v^2 ∧ 403≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 403 w x y z :=
  ⟨1, 16, 5, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨526, by norm_num⟩⟩⟩
private theorem exists_404 (hpos : 0<404) (h4 : ¬4∣404) (hc : (∀ u v : ℕ, 0<u → 404≠u^2+v^2 ∧ 404≠2*u^2+v^2 ∧ 404≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 404 w x y z :=
  absurd (by decide) h4
private theorem exists_405 (hpos : 0<405) (h4 : ¬4∣405) (hc : (∀ u v : ℕ, 0<u → 405≠u^2+v^2 ∧ 405≠2*u^2+v^2 ∧ 405≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 405 w x y z :=
  have h := hc 1 20 (by decide)
  absurd rfl (h.2.2 : 405≠5*1^2+20^2)
private theorem exists_406 (hpos : 0<406) (h4 : ¬4∣406) (hc : (∀ u v : ℕ, 0<u → 406≠u^2+v^2 ∧ 406≠2*u^2+v^2 ∧ 406≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 406 w x y z :=
  have h := hc 3 19 (by decide)
  absurd rfl (h.2.2 : 406≠5*3^2+19^2)
private theorem exists_407 (hpos : 0<407) (h4 : ¬4∣407) (hc : (∀ u v : ℕ, 0<u → 407≠u^2+v^2 ∧ 407≠2*u^2+v^2 ∧ 407≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 407 w x y z :=
  ⟨3, 19, 6, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨267, by norm_num⟩⟩⟩
private theorem exists_408 (hpos : 0<408) (h4 : ¬4∣408) (hc : (∀ u v : ℕ, 0<u → 408≠u^2+v^2 ∧ 408≠2*u^2+v^2 ∧ 408≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 408 w x y z :=
  absurd (by decide) h4
private theorem exists_409 (hpos : 0<409) (h4 : ¬4∣409) (hc : (∀ u v : ℕ, 0<u → 409≠u^2+v^2 ∧ 409≠2*u^2+v^2 ∧ 409≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 409 w x y z :=
  have h := hc 3 20 (by decide)
  absurd rfl (h.1 : 409≠1*3^2+20^2)
private theorem exists_410 (hpos : 0<410) (h4 : ¬4∣410) (hc : (∀ u v : ℕ, 0<u → 410≠u^2+v^2 ∧ 410≠2*u^2+v^2 ∧ 410≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 410 w x y z :=
  have h := hc 7 19 (by decide)
  absurd rfl (h.1 : 410≠1*7^2+19^2)
private theorem exists_411 (hpos : 0<411) (h4 : ¬4∣411) (hc : (∀ u v : ℕ, 0<u → 411≠u^2+v^2 ∧ 411≠2*u^2+v^2 ∧ 411≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 411 w x y z :=
  have h := hc 5 19 (by decide)
  absurd rfl (h.2.1 : 411≠2*5^2+19^2)
private theorem exists_412 (hpos : 0<412) (h4 : ¬4∣412) (hc : (∀ u v : ℕ, 0<u → 412≠u^2+v^2 ∧ 412≠2*u^2+v^2 ∧ 412≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 412 w x y z :=
  absurd (by decide) h4
private theorem exists_413 (hpos : 0<413) (h4 : ¬4∣413) (hc : (∀ u v : ℕ, 0<u → 413≠u^2+v^2 ∧ 413≠2*u^2+v^2 ∧ 413≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 413 w x y z :=
  ⟨2, 18, 7, 6, by unfold P; exact ⟨by norm_num, by norm_num, ⟨474, by norm_num⟩⟩⟩
private theorem exists_414 (hpos : 0<414) (h4 : ¬4∣414) (hc : (∀ u v : ℕ, 0<u → 414≠u^2+v^2 ∧ 414≠2*u^2+v^2 ∧ 414≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 414 w x y z :=
  have h := hc 5 17 (by decide)
  absurd rfl (h.2.2 : 414≠5*5^2+17^2)
private theorem exists_415 (hpos : 0<415) (h4 : ¬4∣415) (hc : (∀ u v : ℕ, 0<u → 415≠u^2+v^2 ∧ 415≠2*u^2+v^2 ∧ 415≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 415 w x y z :=
  ⟨1, 13, 14, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨967, by norm_num⟩⟩⟩
private theorem exists_416 (hpos : 0<416) (h4 : ¬4∣416) (hc : (∀ u v : ℕ, 0<u → 416≠u^2+v^2 ∧ 416≠2*u^2+v^2 ∧ 416≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 416 w x y z :=
  absurd (by decide) h4
private theorem exists_417 (hpos : 0<417) (h4 : ¬4∣417) (hc : (∀ u v : ℕ, 0<u → 417≠u^2+v^2 ∧ 417≠2*u^2+v^2 ∧ 417≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 417 w x y z :=
  have h := hc 8 17 (by decide)
  absurd rfl (h.2.1 : 417≠2*8^2+17^2)
private theorem exists_418 (hpos : 0<418) (h4 : ¬4∣418) (hc : (∀ u v : ℕ, 0<u → 418≠u^2+v^2 ∧ 418≠2*u^2+v^2 ∧ 418≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 418 w x y z :=
  have h := hc 3 20 (by decide)
  absurd rfl (h.2.1 : 418≠2*3^2+20^2)
private theorem exists_419 (hpos : 0<419) (h4 : ¬4∣419) (hc : (∀ u v : ℕ, 0<u → 419≠u^2+v^2 ∧ 419≠2*u^2+v^2 ∧ 419≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 419 w x y z :=
  have h := hc 13 9 (by decide)
  absurd rfl (h.2.1 : 419≠2*13^2+9^2)
private theorem exists_420 (hpos : 0<420) (h4 : ¬4∣420) (hc : (∀ u v : ℕ, 0<u → 420≠u^2+v^2 ∧ 420≠2*u^2+v^2 ∧ 420≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 420 w x y z :=
  absurd (by decide) h4
private theorem exists_421 (hpos : 0<421) (h4 : ¬4∣421) (hc : (∀ u v : ℕ, 0<u → 421≠u^2+v^2 ∧ 421≠2*u^2+v^2 ∧ 421≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 421 w x y z :=
  have h := hc 9 4 (by decide)
  absurd rfl (h.2.2 : 421≠5*9^2+4^2)
private theorem exists_422 (hpos : 0<422) (h4 : ¬4∣422) (hc : (∀ u v : ℕ, 0<u → 422≠u^2+v^2 ∧ 422≠2*u^2+v^2 ∧ 422≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 422 w x y z :=
  have h := hc 7 18 (by decide)
  absurd rfl (h.2.1 : 422≠2*7^2+18^2)
private theorem exists_423 (hpos : 0<423) (h4 : ¬4∣423) (hc : (∀ u v : ℕ, 0<u → 423≠u^2+v^2 ∧ 423≠2*u^2+v^2 ∧ 423≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 423 w x y z :=
  ⟨2, 7, 19, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨591, by norm_num⟩⟩⟩
private theorem exists_424 (hpos : 0<424) (h4 : ¬4∣424) (hc : (∀ u v : ℕ, 0<u → 424≠u^2+v^2 ∧ 424≠2*u^2+v^2 ∧ 424≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 424 w x y z :=
  absurd (by decide) h4
private theorem exists_425 (hpos : 0<425) (h4 : ¬4∣425) (hc : (∀ u v : ℕ, 0<u → 425≠u^2+v^2 ∧ 425≠2*u^2+v^2 ∧ 425≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 425 w x y z :=
  have h := hc 5 20 (by decide)
  absurd rfl (h.1 : 425≠1*5^2+20^2)
private theorem exists_426 (hpos : 0<426) (h4 : ¬4∣426) (hc : (∀ u v : ℕ, 0<u → 426≠u^2+v^2 ∧ 426≠2*u^2+v^2 ∧ 426≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 426 w x y z :=
  ⟨1, 0, 19, 8, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1360, by norm_num⟩⟩⟩
private theorem exists_427 (hpos : 0<427) (h4 : ¬4∣427) (hc : (∀ u v : ℕ, 0<u → 427≠u^2+v^2 ∧ 427≠2*u^2+v^2 ∧ 427≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 427 w x y z :=
  ⟨1, 16, 11, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨794, by norm_num⟩⟩⟩
private theorem exists_428 (hpos : 0<428) (h4 : ¬4∣428) (hc : (∀ u v : ℕ, 0<u → 428≠u^2+v^2 ∧ 428≠2*u^2+v^2 ∧ 428≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 428 w x y z :=
  absurd (by decide) h4
private theorem exists_429 (hpos : 0<429) (h4 : ¬4∣429) (hc : (∀ u v : ℕ, 0<u → 429≠u^2+v^2 ∧ 429≠2*u^2+v^2 ∧ 429≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 429 w x y z :=
  ⟨1, 18, 2, 10, by unfold P; exact ⟨by norm_num, by norm_num, ⟨202, by norm_num⟩⟩⟩
private theorem exists_430 (hpos : 0<430) (h4 : ¬4∣430) (hc : (∀ u v : ℕ, 0<u → 430≠u^2+v^2 ∧ 430≠2*u^2+v^2 ∧ 430≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 430 w x y z :=
  have h := hc 9 5 (by decide)
  absurd rfl (h.2.2 : 430≠5*9^2+5^2)
private theorem exists_431 (hpos : 0<431) (h4 : ¬4∣431) (hc : (∀ u v : ℕ, 0<u → 431≠u^2+v^2 ∧ 431≠2*u^2+v^2 ∧ 431≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 431 w x y z :=
  ⟨6, 1, 15, 13, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1779, by norm_num⟩⟩⟩
private theorem exists_432 (hpos : 0<432) (h4 : ¬4∣432) (hc : (∀ u v : ℕ, 0<u → 432≠u^2+v^2 ∧ 432≠2*u^2+v^2 ∧ 432≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 432 w x y z :=
  absurd (by decide) h4
private theorem exists_433 (hpos : 0<433) (h4 : ¬4∣433) (hc : (∀ u v : ℕ, 0<u → 433≠u^2+v^2 ∧ 433≠2*u^2+v^2 ∧ 433≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 433 w x y z :=
  have h := hc 6 19 (by decide)
  absurd rfl (h.2.1 : 433≠2*6^2+19^2)
private theorem exists_434 (hpos : 0<434) (h4 : ¬4∣434) (hc : (∀ u v : ℕ, 0<u → 434≠u^2+v^2 ∧ 434≠2*u^2+v^2 ∧ 434≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 434 w x y z :=
  ⟨2, 6, 13, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1758, by norm_num⟩⟩⟩
private theorem exists_435 (hpos : 0<435) (h4 : ¬4∣435) (hc : (∀ u v : ℕ, 0<u → 435≠u^2+v^2 ∧ 435≠2*u^2+v^2 ∧ 435≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 435 w x y z :=
  ⟨3, 16, 1, 13, by unfold P; exact ⟨by norm_num, by norm_num, ⟨218, by norm_num⟩⟩⟩
private theorem exists_436 (hpos : 0<436) (h4 : ¬4∣436) (hc : (∀ u v : ℕ, 0<u → 436≠u^2+v^2 ∧ 436≠2*u^2+v^2 ∧ 436≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 436 w x y z :=
  absurd (by decide) h4
private theorem exists_437 (hpos : 0<437) (h4 : ¬4∣437) (hc : (∀ u v : ℕ, 0<u → 437≠u^2+v^2 ∧ 437≠2*u^2+v^2 ∧ 437≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 437 w x y z :=
  ⟨3, 14, 6, 14, by unfold P; exact ⟨by norm_num, by norm_num, ⟨798, by norm_num⟩⟩⟩
private theorem exists_438 (hpos : 0<438) (h4 : ¬4∣438) (hc : (∀ u v : ℕ, 0<u → 438≠u^2+v^2 ∧ 438≠2*u^2+v^2 ∧ 438≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 438 w x y z :=
  have h := hc 11 14 (by decide)
  absurd rfl (h.2.1 : 438≠2*11^2+14^2)
private theorem exists_439 (hpos : 0<439) (h4 : ¬4∣439) (hc : (∀ u v : ℕ, 0<u → 439≠u^2+v^2 ∧ 439≠2*u^2+v^2 ∧ 439≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 439 w x y z :=
  ⟨5, 17, 2, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨335, by norm_num⟩⟩⟩
private theorem exists_440 (hpos : 0<440) (h4 : ¬4∣440) (hc : (∀ u v : ℕ, 0<u → 440≠u^2+v^2 ∧ 440≠2*u^2+v^2 ∧ 440≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 440 w x y z :=
  absurd (by decide) h4
private theorem exists_441 (hpos : 0<441) (h4 : ¬4∣441) (hc : (∀ u v : ℕ, 0<u → 441≠u^2+v^2 ∧ 441≠2*u^2+v^2 ∧ 441≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 441 w x y z :=
  have h := hc 4 19 (by decide)
  absurd rfl (h.2.2 : 441≠5*4^2+19^2)
private theorem exists_442 (hpos : 0<442) (h4 : ¬4∣442) (hc : (∀ u v : ℕ, 0<u → 442≠u^2+v^2 ∧ 442≠2*u^2+v^2 ∧ 442≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 442 w x y z :=
  have h := hc 1 21 (by decide)
  absurd rfl (h.1 : 442≠1*1^2+21^2)
private theorem exists_443 (hpos : 0<443) (h4 : ¬4∣443) (hc : (∀ u v : ℕ, 0<u → 443≠u^2+v^2 ∧ 443≠2*u^2+v^2 ∧ 443≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 443 w x y z :=
  have h := hc 1 21 (by decide)
  absurd rfl (h.2.1 : 443≠2*1^2+21^2)
private theorem exists_444 (hpos : 0<444) (h4 : ¬4∣444) (hc : (∀ u v : ℕ, 0<u → 444≠u^2+v^2 ∧ 444≠2*u^2+v^2 ∧ 444≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 444 w x y z :=
  absurd (by decide) h4
private theorem exists_445 (hpos : 0<445) (h4 : ¬4∣445) (hc : (∀ u v : ℕ, 0<u → 445≠u^2+v^2 ∧ 445≠2*u^2+v^2 ∧ 445≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 445 w x y z :=
  have h := hc 2 21 (by decide)
  absurd rfl (h.1 : 445≠1*2^2+21^2)
private theorem exists_446 (hpos : 0<446) (h4 : ¬4∣446) (hc : (∀ u v : ℕ, 0<u → 446≠u^2+v^2 ∧ 446≠2*u^2+v^2 ∧ 446≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 446 w x y z :=
  have h := hc 1 21 (by decide)
  absurd rfl (h.2.2 : 446≠5*1^2+21^2)
private theorem exists_447 (hpos : 0<447) (h4 : ¬4∣447) (hc : (∀ u v : ℕ, 0<u → 447≠u^2+v^2 ∧ 447≠2*u^2+v^2 ∧ 447≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 447 w x y z :=
  ⟨7, 15, 2, 13, by unfold P; exact ⟨by norm_num, by norm_num, ⟨485, by norm_num⟩⟩⟩
private theorem exists_448 (hpos : 0<448) (h4 : ¬4∣448) (hc : (∀ u v : ℕ, 0<u → 448≠u^2+v^2 ∧ 448≠2*u^2+v^2 ∧ 448≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 448 w x y z :=
  absurd (by decide) h4
private theorem exists_449 (hpos : 0<449) (h4 : ¬4∣449) (hc : (∀ u v : ℕ, 0<u → 449≠u^2+v^2 ∧ 449≠2*u^2+v^2 ∧ 449≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 449 w x y z :=
  have h := hc 2 21 (by decide)
  absurd rfl (h.2.1 : 449≠2*2^2+21^2)
private theorem exists_450 (hpos : 0<450) (h4 : ¬4∣450) (hc : (∀ u v : ℕ, 0<u → 450≠u^2+v^2 ∧ 450≠2*u^2+v^2 ∧ 450≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 450 w x y z :=
  have h := hc 3 21 (by decide)
  absurd rfl (h.1 : 450≠1*3^2+21^2)

private theorem block_301_325 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_301 h0 h1 h2
  · exact exists_302 h0 h1 h2
  · exact exists_303 h0 h1 h2
  · exact exists_304 h0 h1 h2
  · exact exists_305 h0 h1 h2
  · exact exists_306 h0 h1 h2
  · exact exists_307 h0 h1 h2
  · exact exists_308 h0 h1 h2
  · exact exists_309 h0 h1 h2
  · exact exists_310 h0 h1 h2
  · exact exists_311 h0 h1 h2
  · exact exists_312 h0 h1 h2
  · exact exists_313 h0 h1 h2
  · exact exists_314 h0 h1 h2
  · exact exists_315 h0 h1 h2
  · exact exists_316 h0 h1 h2
  · exact exists_317 h0 h1 h2
  · exact exists_318 h0 h1 h2
  · exact exists_319 h0 h1 h2
  · exact exists_320 h0 h1 h2
  · exact exists_321 h0 h1 h2
  · exact exists_322 h0 h1 h2
  · exact exists_323 h0 h1 h2
  · exact exists_324 h0 h1 h2
  · exact exists_325 h0 h1 h2
private theorem block_326_350 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 350) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_326 h0 h1 h2
  · exact exists_327 h0 h1 h2
  · exact exists_328 h0 h1 h2
  · exact exists_329 h0 h1 h2
  · exact exists_330 h0 h1 h2
  · exact exists_331 h0 h1 h2
  · exact exists_332 h0 h1 h2
  · exact exists_333 h0 h1 h2
  · exact exists_334 h0 h1 h2
  · exact exists_335 h0 h1 h2
  · exact exists_336 h0 h1 h2
  · exact exists_337 h0 h1 h2
  · exact exists_338 h0 h1 h2
  · exact exists_339 h0 h1 h2
  · exact exists_340 h0 h1 h2
  · exact exists_341 h0 h1 h2
  · exact exists_342 h0 h1 h2
  · exact exists_343 h0 h1 h2
  · exact exists_344 h0 h1 h2
  · exact exists_345 h0 h1 h2
  · exact exists_346 h0 h1 h2
  · exact exists_347 h0 h1 h2
  · exact exists_348 h0 h1 h2
  · exact exists_349 h0 h1 h2
  · exact exists_350 h0 h1 h2
private theorem block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_351 h0 h1 h2
  · exact exists_352 h0 h1 h2
  · exact exists_353 h0 h1 h2
  · exact exists_354 h0 h1 h2
  · exact exists_355 h0 h1 h2
  · exact exists_356 h0 h1 h2
  · exact exists_357 h0 h1 h2
  · exact exists_358 h0 h1 h2
  · exact exists_359 h0 h1 h2
  · exact exists_360 h0 h1 h2
  · exact exists_361 h0 h1 h2
  · exact exists_362 h0 h1 h2
  · exact exists_363 h0 h1 h2
  · exact exists_364 h0 h1 h2
  · exact exists_365 h0 h1 h2
  · exact exists_366 h0 h1 h2
  · exact exists_367 h0 h1 h2
  · exact exists_368 h0 h1 h2
  · exact exists_369 h0 h1 h2
  · exact exists_370 h0 h1 h2
  · exact exists_371 h0 h1 h2
  · exact exists_372 h0 h1 h2
  · exact exists_373 h0 h1 h2
  · exact exists_374 h0 h1 h2
  · exact exists_375 h0 h1 h2
private theorem block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_376 h0 h1 h2
  · exact exists_377 h0 h1 h2
  · exact exists_378 h0 h1 h2
  · exact exists_379 h0 h1 h2
  · exact exists_380 h0 h1 h2
  · exact exists_381 h0 h1 h2
  · exact exists_382 h0 h1 h2
  · exact exists_383 h0 h1 h2
  · exact exists_384 h0 h1 h2
  · exact exists_385 h0 h1 h2
  · exact exists_386 h0 h1 h2
  · exact exists_387 h0 h1 h2
  · exact exists_388 h0 h1 h2
  · exact exists_389 h0 h1 h2
  · exact exists_390 h0 h1 h2
  · exact exists_391 h0 h1 h2
  · exact exists_392 h0 h1 h2
  · exact exists_393 h0 h1 h2
  · exact exists_394 h0 h1 h2
  · exact exists_395 h0 h1 h2
  · exact exists_396 h0 h1 h2
  · exact exists_397 h0 h1 h2
  · exact exists_398 h0 h1 h2
  · exact exists_399 h0 h1 h2
  · exact exists_400 h0 h1 h2
private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_401 h0 h1 h2
  · exact exists_402 h0 h1 h2
  · exact exists_403 h0 h1 h2
  · exact exists_404 h0 h1 h2
  · exact exists_405 h0 h1 h2
  · exact exists_406 h0 h1 h2
  · exact exists_407 h0 h1 h2
  · exact exists_408 h0 h1 h2
  · exact exists_409 h0 h1 h2
  · exact exists_410 h0 h1 h2
  · exact exists_411 h0 h1 h2
  · exact exists_412 h0 h1 h2
  · exact exists_413 h0 h1 h2
  · exact exists_414 h0 h1 h2
  · exact exists_415 h0 h1 h2
  · exact exists_416 h0 h1 h2
  · exact exists_417 h0 h1 h2
  · exact exists_418 h0 h1 h2
  · exact exists_419 h0 h1 h2
  · exact exists_420 h0 h1 h2
  · exact exists_421 h0 h1 h2
  · exact exists_422 h0 h1 h2
  · exact exists_423 h0 h1 h2
  · exact exists_424 h0 h1 h2
  · exact exists_425 h0 h1 h2
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_426 h0 h1 h2
  · exact exists_427 h0 h1 h2
  · exact exists_428 h0 h1 h2
  · exact exists_429 h0 h1 h2
  · exact exists_430 h0 h1 h2
  · exact exists_431 h0 h1 h2
  · exact exists_432 h0 h1 h2
  · exact exists_433 h0 h1 h2
  · exact exists_434 h0 h1 h2
  · exact exists_435 h0 h1 h2
  · exact exists_436 h0 h1 h2
  · exact exists_437 h0 h1 h2
  · exact exists_438 h0 h1 h2
  · exact exists_439 h0 h1 h2
  · exact exists_440 h0 h1 h2
  · exact exists_441 h0 h1 h2
  · exact exists_442 h0 h1 h2
  · exact exists_443 h0 h1 h2
  · exact exists_444 h0 h1 h2
  · exact exists_445 h0 h1 h2
  · exact exists_446 h0 h1 h2
  · exact exists_447 h0 h1 h2
  · exact exists_448 h0 h1 h2
  · exact exists_449 h0 h1 h2
  · exact exists_450 h0 h1 h2

private theorem of_range (n : ℕ) (hlo : 301 ≤ n) (hN : n ≤ 450) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  rcases Nat.lt_or_ge n 326 with h326 | h326
  · exact block_301_325 n hlo (Nat.lt_succ_iff.mp h326) h0 h1 h2
  rcases Nat.lt_or_ge n 351 with h351 | h351
  · exact block_326_350 n h326 (Nat.lt_succ_iff.mp h351) h0 h1 h2
  rcases Nat.lt_or_ge n 376 with h376 | h376
  · exact block_351_375 n h351 (Nat.lt_succ_iff.mp h376) h0 h1 h2
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact block_376_400 n h376 (Nat.lt_succ_iff.mp h401) h0 h1 h2
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n h401 (Nat.lt_succ_iff.mp h426) h0 h1 h2
  exact block_426_450 n h426 hN h0 h1 h2

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 450 → 0<n → ¬4∣n → (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2) → ∃ w x y z : ℕ, P n w x y z

def H2 : Prop := ∀ n : ℕ, 450 < n → 0<n → ¬4∣n → (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2) → ∃ w x y z : ℕ, P n w x y z

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 301 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 450
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1
