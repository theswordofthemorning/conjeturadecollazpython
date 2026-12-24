import CodexBAvocetasRecortarLosCuatroRelojes

/- Codex B · R1069 · Avocetas. Un límite de peso permite tabular todos los repartos y todos los plazos tempranos con cuatro índices acotados. Sólo se consulta la firma del prefijo ya recorrido. -/
namespace CodexBAvocetasElCatalogoDelPlazoTemprano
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

def fila (W u x : ℕ) : Cuatro := fun p=>x+2^(7*W)*3^u*p

def Registro (W u x k s : ℕ) :=
  u≤W ∧ 0<x ∧ x<2^(7*W)*3^u ∧ k<3 ∧ s≤7*W ∧ Juntas k (7*W-s) (fila W u x)

theorem ramas (j i W : ℕ) :
    corta (j+7*W) i j=fila W (peso j i) (iterar j i) := by
  funext p
  unfold corta fila
  rw [cuatro (by omega : j≤j+7*W),paso,Nat.add_sub_cancel_left]

theorem igual (d i : ℕ) : numero 0 1 d i=rama d i := by
  funext p
  simp [numero,CodexBTodasLasClasesEnCadaLinea.linea,rama,Nat.add_comm]

theorem consulta (a : Acotados W) (h : 0 < i) (b : i<2^(j+7*W)) (v : k<3)
    (l : t≤j+7*W) :
    Juntas k t (numero 0 1 (j+7*W) i) ↔ Registro W (peso j i) (iterar j i) k (j+7*W-t) := by
  constructor
  · intro g
    have f := (lectura ..).mpr ⟨k,v,g⟩
    have e := a _ _ h b (adelanta f l)
    have y := columnas l h b f
    obtain ⟨p,r⟩ := interior (by omega : j≤j+7*W) h b
    rw [paso,Nat.add_sub_cancel_left] at r
    rw [igual] at g
    refine ⟨(menor (by omega : j≤j+7*W) i).trans e,p,r,v,by omega,?_⟩
    rw [←ramas,show 7*W-(j+7*W-t)=t-j by omega]
    exact (exacto h b l y (by omega) v).mp g
  rintro ⟨_,_,_,_,z,g⟩
  rw [igual]
  rw [←ramas,show 7*W-(j+7*W-t)=t-j by omega] at g
  exact ⟨vuelve (by omega) g.1,vuelve (by omega) g.2⟩

theorem universal (s : ∃ C, Sumas C) :
    ∃ W, ∀ j i t, 0 < i → i<2^(j+7*W) → t≤j+7*W →
      (acierta t (numero 0 1 (j+7*W) i)=true ↔
        ∃ k<3, Registro W (peso j i) (iterar j i) k (j+7*W-t)) := by
  obtain ⟨C,f⟩ := s
  refine ⟨umbral C,fun j i t h b l=>?_⟩
  rw [lectura]
  exact exists_congr fun k=>and_congr_right fun v=>consulta (finito f) h b v l

end CodexBAvocetasElCatalogoDelPlazoTemprano
#print axioms CodexBAvocetasElCatalogoDelPlazoTemprano.ramas
#print axioms CodexBAvocetasElCatalogoDelPlazoTemprano.igual
#print axioms CodexBAvocetasElCatalogoDelPlazoTemprano.consulta
#print axioms CodexBAvocetasElCatalogoDelPlazoTemprano.universal
