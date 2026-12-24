import CodexBAvocetasLaParteBajaDeUnSoloTablero

/- Codex B · R1172 · Avocetas. En la misma altura, el requisito de compañía para las dos ramas altas da el reparto fijo de las dos primeras entre sí y las dos últimas entre sí. Se cuantifica el plazo. -/
namespace CodexBAvocetasUnSoloRepartoEnLaMismaAltura
open Salidas (T iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero exacto)
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnaReglaParaCuatroEntradas (Regla Estable Columna Nivel doble divide baja pisos resto)
variable {R : Regla}
open CodexBAvocetasElCosteDeUnaPreimagen (posible paso)
open CodexBAvocetasQuincePasosPosibles (Fila lista cabe toma)
variable {F₀ : Fila}
open CodexBAvocetasCopiarLasMascaras (banda par alcance primero lee)
open CodexBAvocetasDieciseisRondasParaLosRestos (aplica vuelta repite final)
open CodexBAvocetasLaPosicionDeCadaNumero (ancho lugar origen compara sube residuos avanza vuelve)
open CodexBAvocetasTresMarcasArrastranLaCuarta (Prueba Crece Tres Fiel marca ambas pareja)
variable {P : Prueba}
open CodexBAvocetasLaGarantiaDeUnaRonda (ronda)
open CodexBAvocetasSeDuplicaLaFranja (Tramo amplio)
open CodexBAvocetasLaInduccionPorAlturas (Pares tiempo duplica)
open CodexBAvocetasOchentaPasosParaLaBase (Final creciente pares inicial a_uno contacto)
open CodexBAvocetasCadaRamaAltaTieneCompania (Altas Una cambia estable hereda debilita transfiere)
open CodexBAvocetasCertificado (Cuatro Juntas izq der)
open CodexBAvocetasCopias (amplia)
open CodexBAvocetasLaParteBajaDeUnSoloTablero (forma del_tablero todo llegada)

def Fijo (d q : ℕ) :=
  ∀i, 0 < i → i<2^d → Cita q i (i+2^d) ∧ Cita q (i+2*2^d) (i+3*2^d)

def coste (d q : ℕ) := 81+(16*(d-7)+1)*q

theorem cita (p : Final t x) (l : Final t y) : Cita (t+1) x y := by
  obtain ⟨i,u,a⟩ := a_uno p
  obtain ⟨j,v,b⟩ := a_uno l
  exact ⟨i,u,j,v,a.trans b.symm⟩

theorem altas (p : Final t x) (l : Final t y) (h : Altas q x y a b) :
    Cita (t+q+1) a b := by
  rcases h with r|⟨u,v⟩
  · exact amplia r (by omega)
  exact cita (u.elim (contacto p) (contacto l)) (v.elim (contacto p) (contacto l))

theorem normal (h : Nivel (Altas q) (2^d)) : Fijo d (coste d q) := by
  intro i p l
  have u := todo h
  rw [pow_succ] at u
  have a := u i p (by omega)
  have b := u (i+2^d) (by omega) (by omega)
  rw [show coste d q=tiempo d q 80+q+1 by unfold coste tiempo;ring]
  exact ⟨amplia (cita a b) (by omega),altas a b (h i p l)⟩

theorem tablero_fijo (h : Fijo d q) : tablero 0 1 0 d q=true := by
  apply (exacto ..).mpr
  intro i p l
  refine ⟨0,le_rfl,0,by decide,?_⟩
  simpa [Juntas,forma,izq,der] using h i p (by omega)

theorem unica (h : Fijo d q) : Nivel (Una q) (2^d) :=
  fun i p l=>(h i p l).2

end CodexBAvocetasUnSoloRepartoEnLaMismaAltura
#print axioms CodexBAvocetasUnSoloRepartoEnLaMismaAltura.cita
#print axioms CodexBAvocetasUnSoloRepartoEnLaMismaAltura.altas
#print axioms CodexBAvocetasUnSoloRepartoEnLaMismaAltura.normal
#print axioms CodexBAvocetasUnSoloRepartoEnLaMismaAltura.tablero_fijo
#print axioms CodexBAvocetasUnSoloRepartoEnLaMismaAltura.unica
