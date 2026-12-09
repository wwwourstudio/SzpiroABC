import SzpiroABC.AbcToModSzpiro
import SzpiroABC.FreyToABC

/-!
# Main theorem: abc and Szpiro

Proved with no `sorry`, no `axiom`, and no `native_decide`:

* `ABC → ModifiedSzpiro` (Oesterlé)
* `ModifiedSzpiro → Szpiro`
* `ABC → Szpiro`
* `ModifiedSzpiro → ABC16` (full abc on triples with `16 ∣ abc`)
* `Szpiro → WeakABC16 4` (weak abc, exponent 4, on the same triples)

Not proved (and not assumed anywhere): `ABC`, `Szpiro` and `ModifiedSzpiro` themselves,
which are open, and the triples with `16 ∤ abc`, which need Szpiro for non-semistable curves.
-/

namespace SzpiroABC

/-- **abc ⇒ Szpiro.** -/
theorem abc_implies_szpiro : ABC → Szpiro :=
  modifiedSzpiro_implies_szpiro ∘ abc_implies_modifiedSzpiro

/-- **abc ⇔ modified Szpiro**, on triples with `16 ∣ abc`. -/
theorem abc_iff_modifiedSzpiro_16 :
    (ABC → ModifiedSzpiro) ∧ (ModifiedSzpiro → ABC16) :=
  ⟨abc_implies_modifiedSzpiro, modifiedSzpiro_implies_abc16⟩

/-- Every proved link, in one statement. -/
theorem main :
    (ABC → ModifiedSzpiro) ∧ (ModifiedSzpiro → Szpiro) ∧ (ABC → Szpiro) ∧
      (ModifiedSzpiro → ABC16) ∧ (Szpiro → WeakABC16 4) :=
  ⟨abc_implies_modifiedSzpiro, modifiedSzpiro_implies_szpiro, abc_implies_szpiro,
    modifiedSzpiro_implies_abc16, szpiro_implies_weakABC16⟩

end SzpiroABC

#print axioms SzpiroABC.main
