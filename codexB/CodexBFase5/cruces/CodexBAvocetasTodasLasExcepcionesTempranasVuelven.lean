import CodexBAvocetasElMismoPerfilEnTodasLasAlturas

/- Codex B · R1072 · Avocetas. Desde once veces el tope de peso, las columnas tempranas tienen exactamente los mismos perfiles posibles en cada altura, y cada una se repite multiplicando su índice por dos. Con peso fijado no se necesita la estimación externa. -/
namespace CodexBAvocetasTodasLasExcepcionesTempranasVuelven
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
open CodexBAvocetasElMismoPerfilEnTodasLasAlturas (Acierta Mismo acotada perfil copia)

theorem repite (h : 0 < i) (b : i<2^d) (t : 7*W≤d) (l : peso d i≤W) (u : ℕ) :
    0<2^u*i ∧ 2^u*i<2^(u+d) ∧ peso (u+d) (2^u*i)=peso d i ∧
      Mismo d i (u+d) (2^u*i) := by
  obtain ⟨j,g⟩ := Nat.exists_eq_add_of_le t
  rw [add_comm] at g
  subst d
  have p : 0<2^u*i := by positivity
  have a : 2^u*i<2^(u+j+7*W) := by
    rw [add_assoc,pow_add]
    exact Nat.mul_lt_mul_of_pos_left b (by positivity)
  have e : peso j i=peso (u+j) (2^u*i) := by rw [suma,(ceros ..).1,(ceros ..).2,zero_add]
  have f : iterar j i=iterar (u+j) (2^u*i) := by rw [sumar,(ceros ..).1]
  have r := perfil h b p a l e f
  rw [←add_assoc]
  exact ⟨p,a,r.1.symm,r.2⟩

theorem todos (h : 0 < i) (b : i<2^d) (t : 7*W≤d) (l : peso d i≤W)
    (v : 11*W≤e+2) (z : 7*W≤e) :
    ∃ x, 0<x ∧ x<2^e ∧ peso d i=peso e x ∧ Mismo d i e x := by
  obtain ⟨j,g⟩ := Nat.exists_eq_add_of_le t
  obtain ⟨r,f⟩ := Nat.exists_eq_add_of_le z
  rw [add_comm] at g f
  subst d e
  obtain ⟨x,p,a,_,_,k⟩ := copia h b l (by omega : 4*W≤r+2)
  exact ⟨x,p,a,k⟩

def Vuelve (H : ℕ) :=
  ∀ d≥H, ∀ i, 0 < i → i<2^d → Temprana d i →
    (∀ e≥H, ∃ x, 0<x ∧ x<2^e ∧ peso d i=peso e x ∧ Mismo d i e x) ∧
    ∀ u, Mismo d i (u+d) (2^u*i)

theorem desde (a : Acotados W) : Vuelve (11*W) := by
  intro d l i p b g
  have h := a _ _ p b g
  exact ⟨fun e v=>todos p b (by omega) h (by omega) (by omega),
    fun u=>(repite p b (by omega) h u).2.2.2⟩

theorem finita (f : ∃ C, Sumas C) : ∃ H, Vuelve H := by
  obtain ⟨c,s⟩ := f
  exact ⟨_,desde (finito s)⟩

end CodexBAvocetasTodasLasExcepcionesTempranasVuelven
#print axioms CodexBAvocetasTodasLasExcepcionesTempranasVuelven.repite
#print axioms CodexBAvocetasTodasLasExcepcionesTempranasVuelven.todos
#print axioms CodexBAvocetasTodasLasExcepcionesTempranasVuelven.desde
#print axioms CodexBAvocetasTodasLasExcepcionesTempranasVuelven.finita
