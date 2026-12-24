import CodexBAvocetasTodaDireccionSeRealiza

/- Codex B · R1071 · Avocetas. Para dos columnas con la misma dirección antes de sus últimos siete W pasos, un peso total acotado por W basta para que coincidan todas las respuestas de los tres repartos hasta el corte. -/
namespace CodexBAvocetasElMismoPerfilEnTodasLasAlturas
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
open CodexBAvocetasElCatalogoDelPlazoTemprano (fila Registro ramas igual consulta)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas todas)
open CodexBAvocetasCuatroPasosPorPesoAdicional (aumenta)
open CodexBAvocetasLaDistanciaDeDosVecinos (unitario)
open CodexBAvocetasCincoNivelesDeMargen (ceros eleva)
open CodexBAvocetasTodaDireccionSeRealiza (Admisible Realiza realiza)

def Acierta (d i k s : ℕ) := s≤d ∧ Juntas k (d-s) (numero 0 1 d i)
def Mismo (d i e j : ℕ) := ∀ k<3, ∀ s, Acierta d i k s ↔ Acierta e j k s

theorem acotada (h : 0 < i) (b : i<2^(j+7*W)) (v : k<3)
    (a : peso (j+7*W) i≤W) :
    Acierta (j+7*W) i k s ↔ Registro W (peso j i) (iterar j i) k s := by
  constructor
  · rintro ⟨l,g⟩
    have f := (lectura ..).mpr ⟨k,v,g⟩
    have y := columnas (Nat.sub_le ..) h b f
    obtain ⟨p,r⟩ := interior (by omega : j≤j+7*W) h b
    rw [paso,Nat.add_sub_cancel_left] at r
    rw [igual] at g
    refine ⟨(menor (by omega : j≤j+7*W) i).trans a,p,r,v,by omega,?_⟩
    rw [←ramas,show 7*W-s=j+7*W-s-j by omega]
    exact (exacto h b (Nat.sub_le ..) y (by omega) v).mp g
  rintro ⟨_,_,_,_,z,g⟩
  rw [Acierta,igual]
  rw [←ramas,show 7*W-s=j+7*W-s-j by omega] at g
  exact ⟨by omega,vuelve (by omega) g.1,vuelve (by omega) g.2⟩

theorem perfil (h : 0 < i) (b : i<2^(j+7*W)) (v : 0<x) (t : x<2^(r+7*W))
    (l : peso (j+7*W) i≤W) (e : peso j i=peso r x) (f : iterar j i=iterar r x) :
    peso (j+7*W) i=peso (r+7*W) x ∧ Mismo (j+7*W) i (r+7*W) x := by
  have y : peso (j+7*W) i=peso (r+7*W) x := by rw [suma,suma r,e,f]
  refine ⟨y,fun k p s=>?_⟩
  rw [acotada h b p l,acotada v t p (y ▸ l),e,f]

theorem copia (h : 0 < i) (b : i<2^(j+7*W)) (l : peso (j+7*W) i≤W) (a : 4*W≤r+2) :
    ∃ x, 0<x ∧ x<2^(r+7*W) ∧ peso j i=peso r x ∧ iterar j i=iterar r x ∧
      peso (j+7*W) i=peso (r+7*W) x ∧ Mismo (j+7*W) i (r+7*W) x := by
  have z := (menor (by omega : j≤j+7*W) i).trans l
  obtain ⟨p,u⟩ := interior (by omega : j≤j+7*W) h b
  rw [paso,Nat.add_sub_cancel_left] at u
  have t : Admisible (7*W) (peso j i) (iterar j i) :=
    ⟨p,u,or_iff_not_imp_left.mpr (fun e=>unitario (by omega : 0<peso j i))⟩
  obtain ⟨x,v,g,q,e⟩ := (realiza (by omega : 4*peso j i≤r+2)).mpr t
  exact ⟨x,v,g,q.symm,e.symm,perfil h b v g l q.symm e.symm⟩

end CodexBAvocetasElMismoPerfilEnTodasLasAlturas
#print axioms CodexBAvocetasElMismoPerfilEnTodasLasAlturas.acotada
#print axioms CodexBAvocetasElMismoPerfilEnTodasLasAlturas.perfil
#print axioms CodexBAvocetasElMismoPerfilEnTodasLasAlturas.copia
