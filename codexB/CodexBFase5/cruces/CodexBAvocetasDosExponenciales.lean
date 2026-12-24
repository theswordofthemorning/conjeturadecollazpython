import CodexBAvocetasColumnasVisibles

/- Codex B · R693 · Avocetas. El número de nacimientos crece exponencialmente y la fracción del tablero visible en esa misma ventana tiende a cero con cota explícita. -/
namespace CodexBAvocetasDosExponenciales
open Finset
open CodexBAvocetasCuantasNacen (nacen criterio exponencial)
open CodexBAvocetasColumnasVisibles
open CodexBAvocetasReducirExcepciones (entra)
open CodexBAvocetasConteoDeUnidades (dos_lados cifras)

theorem incluidas (d : ℕ) : (nacen d).card≤(derechas d).card := by
  apply card_le_card_of_injOn (fun j=>2^d-1-j)
  · intro j h
    have f := ((criterio ..).mp h).1
    have u := entra f
    simp only [mem_coe,derechas,mem_filter,mem_range]
    rw [show 2^d-1-(2^d-1-j)=j by omega]
    exact ⟨by omega,f⟩
  intro i h j t e
  have a := entra ((criterio ..).mp h).1
  have b := entra ((criterio ..).mp t).1
  simp only at e
  omega

theorem techo (d : ℕ) : 25^(d+1)*((vistas d).card*1413)≤34^(d+1)*7590 := by
  have l := (dos_lados true (d+1) 1).2
  have r := (dos_lados false (d+1) 1).2
  rw [cifras.2.2] at l
  rw [cifras.2.1] at r
  rw [separadas,add_mul,mul_add]
  have f := Nat.mul_le_mul_left (25^(d+1)) (Nat.mul_le_mul_right 1413 (primera d))
  have g := Nat.mul_le_mul_left (25^(d+1)) (Nat.mul_le_mul_right 1413 (segunda d))
  exact (Nat.add_le_add (f.trans l) (g.trans r)).trans (le_of_eq (by ring))

theorem cota (d : ℕ) : 25^d*(vistas d).card≤8*34^d := by
  have h := techo d
  rw [pow_succ,pow_succ,show 25^d*25*((vistas d).card*1413) =
    35325*(25^d*(vistas d).card) by ring] at h
  omega

theorem densidad (d : ℕ) : 25^d*(vistas d).card≤8*17^d*2^d := by
  rw [mul_assoc,←mul_pow]
  exact cota d

theorem ambas (h : ℕ) :
    1784*33^h≤5000*25^h*(nacen (h+36)).card ∧
    (nacen (h+36)).card≤(vistas (h+36)).card ∧
    25^(h+36)*(vistas (h+36)).card≤8*34^(h+36) := by
  refine ⟨?_,by rw [separadas];exact (incluidas _).trans (Nat.le_add_left ..),cota _⟩
  convert exponencial h using 1 <;> ring

end CodexBAvocetasDosExponenciales
#print axioms CodexBAvocetasDosExponenciales.incluidas
#print axioms CodexBAvocetasDosExponenciales.techo
#print axioms CodexBAvocetasDosExponenciales.cota
#print axioms CodexBAvocetasDosExponenciales.densidad
#print axioms CodexBAvocetasDosExponenciales.ambas
