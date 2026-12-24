import CodexBAvocetasElTramoNoCruzaElCorte

/- Codex B · R1035 · Avocetas. Después del límite todas las rachas proceden de un mismo tramo del piso anterior y de añadir una paridad común. No aparece ninguna por primera fusión. -/
namespace CodexBAvocetasYaNoNacenRachas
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
open CodexBAvocetasElTramoNoCruzaElCorte (proyecta)

theorem recorta (h : Racha (d+1) w y L) (v : limiteComun W≤d) (p : 1≤L) (b : w≤W) :
    ∃ u z a, Racha d u z L ∧ Paso u z a y ∧ w=u+a ∧ a≤1 := by
  obtain ⟨x,q,f⟩ := h
  have m (j : ℕ) (t : j≤L) : peso d (x+j)≤W := by
    have l := menor (d:=d) (k:=d+1) (by omega) (x+j)
    rw [(f j t).cuenta] at l
    omega
  obtain ⟨t,k,l,e,r,g⟩ := proyecta v p q (f L le_rfl).bajo m
  have a := f 0 (by omega)
  rw [add_zero] at a
  have c := a.cuenta
  have s := a.valor
  rw [g,partes,(alzar ..).1,(alzar ..).2] at c
  rw [g,sumar,(alzar ..).1,iterar,iterar] at s
  refine ⟨peso d t,iterar d t,(iterar d t+3^peso d t*k)%2,
    ⟨t,l,?_⟩,⟨k,r,rfl,s⟩,c.symm,by omega⟩
  intro i z
  obtain ⟨u,n⟩ := tramo v m z
  rw [g,show t+2^d*k+i=t+i+2^d*k by omega,(alzar ..).2,(alzar d (t+i) k).2] at u
  rw [g,show t+2^d*k+i=t+i+2^d*k by omega,(alzar ..).1,(alzar d (t+i) k).1,u] at n
  exact ⟨by omega,u.symm,by omega⟩

theorem exacto (v : limiteComun W≤d) (p : 1≤L) (b : w≤W) :
    Racha (d+1) w y L ↔ ∃ u z a, Racha d u z L ∧ Paso u z a y ∧ w=u+a ∧ a≤1 := by
  refine ⟨fun h=>recorta h v p b,?_⟩
  rintro ⟨u,z,a,h,q,rfl,_⟩
  exact anade h q

end CodexBAvocetasYaNoNacenRachas
#print axioms CodexBAvocetasYaNoNacenRachas.recorta
#print axioms CodexBAvocetasYaNoNacenRachas.exacto
