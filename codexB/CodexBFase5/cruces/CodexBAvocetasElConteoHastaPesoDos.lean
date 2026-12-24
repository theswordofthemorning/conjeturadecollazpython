import CodexBAvocetasLaPrimeraFechaDeCadaRaiz

/- Codex B · R1082 · Avocetas. La lista a plazo fijo y hasta peso dos se parametriza por un intervalo de enteros sin repetición. Se incluyen las alturas demasiado bajas para una sola copia. -/
namespace CodexBAvocetasElConteoHastaPesoDos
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
open CodexBAvocetasSoloElRepartoCruzado (necesario)
open CodexBAvocetasCincoPasosDesdeVeinte (Veinte final basta desde)
open CodexBAvocetasLaDireccionDeUnSoloImpar (ecuacion forma)
open CodexBAvocetasTreceYCadaCuadrupleMasUno (raiz corto altura indice ley cuenta cabe da lista distinta)
open CodexBAvocetasLosDosPasosGanados (punto gana)
open CodexBAvocetasLosRelojesQueFaltan (inicial siguientes)
open CodexBAvocetasLaPrimeraFechaDeCadaRaiz (plazo plazo_altura minimo reparto)
open Finset

def columnas (d t : ℕ) :=
  (range (2^d)).filter fun i=>0 < i ∧ peso d i≤2 ∧ acierta t (numero 0 1 d i)=true
def primera (d t : ℕ) := if t=d then 0 else 1
def cantidad (d t : ℕ) := if t=d then d/2-2 else if d≤t+2 then d/2-3 else 0
def posicion (d t j : ℕ) :=
  let k := primera d t+j
  indice (d-(2*k+6)) k

theorem admite (h : t≤d) (g : j<cantidad d t) :
    let k := primera d t+j
    let r := d-(2*k+6)
    altura r k=d ∧ plazo r k≤t := by
  unfold primera cantidad at *
  dsimp only
  unfold altura corto plazo
  split_ifs at * <;> omega

theorem aparece (h : t≤d) (g : j<cantidad d t) :
    posicion d t j∈columnas d t := by
  let k := primera d t+j
  let r := d-(2*k+6)
  have a : altura r k=d ∧ plazo r k≤t := admite h g
  change indice r k∈columnas d t
  rw [columnas,mem_filter,mem_range,←a.1,minimo]
  exact ⟨(cabe r k).2,(cabe r k).1,(final (da r k)).1.le,a.2⟩

theorem agota (h : t≤d) (e : i∈columnas d t) :
    ∃ j<cantidad d t, posicion d t j=i := by
  rw [columnas,mem_filter,mem_range] at e
  obtain ⟨b,p,l,f⟩ := e
  obtain ⟨r,k,z,rfl⟩ := (lista p b).mp ⟨l,adelanta f h⟩
  rw [z,minimo] at f
  unfold altura corto at z
  unfold plazo at f
  have a : primera d t≤k ∧ k-primera d t<cantidad d t := by
    unfold primera cantidad
    split_ifs at * <;> omega
  refine ⟨_,a.2,?_⟩
  dsimp only [posicion]
  rw [Nat.add_sub_of_le a.1,show d-(2*k+6)=r by omega]

theorem exacta (h : t≤d) : columnas d t=(range (cantidad d t)).image (posicion d t) := by
  ext i
  rw [mem_image]
  simp only [mem_range]
  refine ⟨agota h,?_⟩
  rintro ⟨j,g,rfl⟩
  exact aparece h g

theorem cuenta_total (h : t≤d) : (columnas d t).card=cantidad d t := by
  rw [exacta h,card_image_of_injOn,card_range]
  intro j a l b e
  have u := (admite h (mem_range.mp a)).1
  have v := (admite h (mem_range.mp b)).1
  have := (distinta (u.trans v.symm) e).2
  omega

end CodexBAvocetasElConteoHastaPesoDos
#print axioms CodexBAvocetasElConteoHastaPesoDos.admite
#print axioms CodexBAvocetasElConteoHastaPesoDos.aparece
#print axioms CodexBAvocetasElConteoHastaPesoDos.agota
#print axioms CodexBAvocetasElConteoHastaPesoDos.exacta
#print axioms CodexBAvocetasElConteoHastaPesoDos.cuenta_total
