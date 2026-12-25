import CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres

/- Codex B · R2092 · Avocetas. El caso de control de Omar. Distinguir el paso por el segundo padre del socio menor, que se encuentra a los cinco pasos. -/
namespace CodexBAvocetasElSocioYElPadreDePaso
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres (Enlace une recta padre)
set_option maxRecDepth 8192

def X (t : ℕ) := 224707342007035+2^51*t
def Y (t : ℕ) := 219156244136839+32*3^29*t

theorem control (t : ℕ) :
    0<Y t ∧ Y t<X t ∧ X t < iterar 51 (X t) ∧
    iterar 51 (X t)=iterar 5 (Y t) ∧
    iterar 51 (X t)=554739242971376+3^33*t := by
  have e : Enlace 224707342007035 (2^51) 51 219156244136839 (32*3^29) 5 := by
    unfold Enlace
    decide +kernel
  have v : iterar 51 (X t)=554739242971376+3^33*t := by
    unfold X
    rw [recta (dvd_refl (2^51))]
    have h : iterar 51 224707342007035=554739242971376 ∧
        3^peso 51 224707342007035*(2^51/2^51)=3^33 := by decide +kernel
    rw [h.1,h.2]
  refine ⟨?_,?_,?_,une e t,v⟩
  · unfold Y
    omega
  · unfold X Y
    omega
  · rw [v]
    unfold X
    omega

theorem intermedios (t : ℕ) :
    X (9*t)%589824=31483 ∧ (iterar 17 (X t))%589824=31483 ∧
    (iterar 34 (X t))%589824=393319 := by
  unfold X
  rw [← Nat.mul_assoc,padre (A:=2^51*9) (by decide +kernel),
      recta (d:=17) (A:=2^51) (by decide +kernel),
      recta (d:=34) (A:=2^51) (by decide +kernel),
      padre (A:=3^peso 17 224707342007035*(2^51/2^17)) (by decide +kernel),
      padre (A:=3^peso 34 224707342007035*(2^51/2^34)) (by decide +kernel)]
  decide +kernel

theorem ejemplo : 1120770%9=0 ∧ Y 1120770%589824=469063 ∧
    (iterar 52 (X 1120770))%589824=31483 ∧
    iterar 52 (X 1120770)=iterar 6 (Y 1120770) := by decide +kernel

end CodexBAvocetasElSocioYElPadreDePaso
#print axioms CodexBAvocetasElSocioYElPadreDePaso.control
#print axioms CodexBAvocetasElSocioYElPadreDePaso.intermedios
#print axioms CodexBAvocetasElSocioYElPadreDePaso.ejemplo
