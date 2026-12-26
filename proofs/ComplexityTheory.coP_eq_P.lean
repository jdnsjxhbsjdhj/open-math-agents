import FormalConjectures.Millennium.PvsNP

/-!
Based on @science-prince's PR #270287, following @KSchonberg's PR #123640.
Original proof by @ashnewmanjones (#283).
Both inclusions use the same machine and time bound. Swapping the output
alphabet negates a singleton bit, and swapping twice restores the bit.
-/
theorem OMA.solution : type_of% @ComplexityTheory.coP_eq_P := by
  ext L
  constructor <;>
    exact fun ⟨⟨⟨m, i, o⟩, t, h⟩⟩ =>
      ⟨⟨⟨m, i, o.trans .boolNot⟩, t, fun a => by
        simpa [BitstringEncoding.toEncoding] using h a⟩⟩
