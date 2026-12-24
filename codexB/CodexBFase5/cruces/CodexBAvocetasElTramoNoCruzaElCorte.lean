import CodexBAvocetasElLimiteDeLaPrimeraCopia

/- Codex B · R1034 · Avocetas. Un tramo de peso bajo no puede atravesar el índice de todos los unos. Si contiene al menos dos posiciones, su proyección tampoco puede comenzar en cero. -/
namespace CodexBAvocetasElTramoNoCruzaElCorte
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad tres)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasUnSoloVecinoImpar (divide_todo)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas anade todas)
variable {H W L M C D : ℕ}
open CodexBAvocetasLaDistanciaDeDosVecinos (Juntos Cerca unitario distancia)
open CodexBAvocetasUnaTandaComunDePares (iguala)
open CodexBAvocetasElPrecioDeNoCoincidir (suma menor conserva varios)
open CodexBAvocetasElLimiteDeLaPrimeraCopia (limiteComun vecinos tramo)
open CodexBAvocetasLasSieteFirmas (ceros)
open CodexBAvocetasUnaColumnaDePesoAlto (unos)

theorem supera (v : limiteComun W≤d) : W<d := by
  have p := Nat.le_mul_of_pos_left (2*W+1) (by omega : 0<2*W+1)
  unfold limiteComun at v
  omega

theorem no_cruza (h : ∀ j≤L, peso d (x+j)≤W) (v : W<d) (p : x<2^d) :
    x+L<2^d := by
  by_contra! l
  have a := h (2^d-1-x) (by omega)
  have b : 2^d∣x+(2^d-1-x)+1 := by rw [show x+(2^d-1-x)+1=2^d by omega]
  rw [unos b] at a
  omega

theorem medio (h : ∀ j≤L, peso d (x+j)≤W) (v : limiteComun W≤d) (p : 1≤L) :
    x≠2^d := by
  intro e
  have a := (tramo v h p).1
  have b := (alzar d 0 1).2
  rw [mul_one,zero_add,(ceros d).cuenta] at b
  have t := supera v
  have z := (alzar d 1 1).2
  rw [mul_one,add_comm] at z
  rw [e,b,z] at a
  cases d with
  | zero => omega
  | succ d => rw [peso,show 1%2=1 by decide] at a;omega

theorem proyecta (v : limiteComun W≤d) (p : 1≤L) (q : 0<x) (u : x+L<2^(d+1))
    (h : ∀ j≤L, peso d (x+j)≤W) :
    ∃ t k, 0<t ∧ t+L<2^d ∧ k≤1 ∧ x=t+2^d*k := by
  rw [pow_succ] at u
  by_cases e : x<2^d
  · exact ⟨x,0,q,no_cruza h (supera v) e,by decide,by simp⟩
  have := medio h v p
  exact ⟨x-2^d,1,by omega,by omega,le_rfl,by rw [mul_one];omega⟩

end CodexBAvocetasElTramoNoCruzaElCorte
#print axioms CodexBAvocetasElTramoNoCruzaElCorte.supera
#print axioms CodexBAvocetasElTramoNoCruzaElCorte.no_cruza
#print axioms CodexBAvocetasElTramoNoCruzaElCorte.medio
#print axioms CodexBAvocetasElTramoNoCruzaElCorte.proyecta
