import CodexBAvocetasLasVisitasDePesoUnoYDos

/- Codex B · R1075 · Avocetas. Las ramas dos y tres deben visitar respectivamente a la cero y la uno. La visita de siete pasos queda excluida por la diferencia entre las ramas a tres pasos del final. -/
namespace CodexBAvocetasSoloElRepartoCruzado
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBEncuentroDieciseis (continua)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas izq der)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasContraccion (positivo)
open CodexBAvocetasRecortarElIndice (suelo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma menor)
open CodexBAvocetasCopias (puntas amplia)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b d e i j k l m n p q r s t u v w x y z M : ℕ}
open CodexBAvocetasLasDosVisitasAlCorte (rama fin Salto Reparto Caso llega ordena)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasUmbral (crece)
open CodexBAvocetasElPesoDeUnaVisita (tramo inicial destino recorre total orden maximo)
open CodexBAvocetasUnPesoParaTodaLaZonaTemprana (Temprana Acotados umbral adelanta finito)
open CodexBAvocetasUnSoloVecinoImpar (divide_todo)
open CodexBAvocetasUnSoloPasoEntreLlegadas (coef)
open CodexBAvocetasElTerminoQueSobrevive (Sumas)
variable {W H K : ℕ}
open CodexBAvocetasElSaltoQuePagaUnImpar (paso cuatro interior salto)
open CodexBAvocetasElAdelantoDelSegundoPar (Visita extiende columnas)
open CodexBAvocetasCertificado (Cuatro)
open CodexBAvocetasRecortarLosCuatroRelojes (corta vuelve exacto)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad)
open CodexBAvocetasCincoNivelesDeMargen (ceros eleva)
open CodexBAvocetasLaFirmaDelSufijo (partes)
set_option maxHeartbeats 2600000
open CodexBAvocetasElCatalogoDelPlazoTemprano (igual)
open CodexBAvocetasLasVisitasDePesoUnoYDos (Opcion par)

def Pareja (w y a b : ℕ) :=
  ∃ p q n, (p=a ∧ q=b ∨ p=b ∧ q=a) ∧ Opcion w y p q n

theorem unica (l : k<3) (g : Pareja w y 0 (k+1)) (f : Pareja w y (izq k) (der k)) :
    w=2 ∧ y=2 ∧ k=1 := by
  obtain ⟨p,q,n,h,v⟩ := g
  obtain ⟨r,s,m,e,c⟩ := f
  unfold Opcion at v c
  interval_cases k <;> norm_num [izq,der] at e ⊢ <;> omega

theorem siete (w : peso d i=2) (z : iterar d i=2)
    (g : Salto d i 2 0 7) (f : Salto d i 3 1 3) : False := by
  have l := g.2.1
  have p := g.2.2
  have q := f.2.2
  rw [llega,w,z] at p q
  have b : iterar (d-3) (rama d i 0)=4 := by
    rw [show d-3=d-7+4 by omega,sumar,←p]
    decide +kernel
  rw [cuatro (Nat.sub_le ..)] at b q
  rw [mul_zero,add_zero] at b
  rw [b,paso,show d-(d-3)=3 by omega,fin] at q
  norm_num at q
  omega

theorem necesario (h : 0 < i) (e : i<2^d) (l : peso d i≤2) (u : t≤d)
    (v : k<3) (g : Juntas k t (numero 0 1 d i)) :
    peso d i=2 ∧ iterar d i=2 ∧ k=1 ∧ Visita d i t 2 0 5 ∧ Visita d i t 3 1 3 := by
  rw [igual] at g
  have a : izq k<4 ∧ der k<4 ∧ izq k≠der k := by unfold izq der;split_ifs <;> omega
  obtain ⟨p,q,n,r,x,b⟩ := par h e l u (by decide) (by omega) (by omega) g.1
  obtain ⟨s,j,m,z,y,c⟩ := par h e l u a.1 a.2.1 a.2.2 g.2
  obtain ⟨w,o,t'⟩ := unica v ⟨p,q,n,r,b⟩ ⟨s,j,m,z,c⟩
  subst k
  norm_num [izq,der] at r z
  unfold Opcion at b c
  have : p=2 ∧ q=0 ∧ (n=5 ∨ n=7) ∧ s=3 ∧ j=1 ∧ m=3 := by omega
  obtain ⟨rfl,rfl,n',rfl,rfl,rfl⟩ := this
  rcases n' with rfl|rfl
  · exact ⟨w,o,rfl,x,y⟩
  exact (siete w o (extiende x u) (extiende y u)).elim

end CodexBAvocetasSoloElRepartoCruzado
#print axioms CodexBAvocetasSoloElRepartoCruzado.unica
#print axioms CodexBAvocetasSoloElRepartoCruzado.siete
#print axioms CodexBAvocetasSoloElRepartoCruzado.necesario
