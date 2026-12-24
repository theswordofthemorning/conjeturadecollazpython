import CodexBAvocetasUnaBajadaComunYElRestoDelOrigen

/- Codex B · R1554 · Avocetas. Una progresión completa de orígenes que descienden en plazo común tiene tantas fechas distintas del origen con esquina como se pida. -/
namespace CodexBAvocetasUnaProgresionConTantasEsquinasComoSePida
open Salidas (T iterar sumar)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasLaFechaDelSocioSePuedeCortar (Espera)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (Estima riesgos fuera)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasLaMismaComparacionTrasElTraslado (equivale)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas opuestos)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElErrorDeLosPrimerosBits (diferencia)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida antes pleno)
attribute [local irreducible] Reinicios.peso
open CodexBAvocetasElResiduoDeLaImagenSigueDebajo (corto cero)
open CodexBAvocetasLaFranjaQueExigeUnaSubidaMaxima (franja misma)
open CodexBAvocetasUnaFranjaInaccesibleDesdeMenores (no_llega)
open CodexBAvocetasNadieSeAdelantaDuranteLaSubida (libre)
open CodexBAvocetasCincoNivelesDeMargen (ceros)
open Filter Topology
variable {α β γ ε : ℝ}
open CodexBAvocetasDosRazonesCasiIguales (junta razon)
open CodexBAvocetasAjustarElPasoPorUnMultiplo (ajusta)
variable {P Q₀ : Finset ℕ}
open CodexBAvocetasLaDivisibilidadQueConservaCadaDescenso (periodo cumple conserva)
open CodexBAvocetasUnConjuntoDeAlturasCompatibles (valor Lista mueve cantidad sube agrega)
open CodexBAvocetasTantasAlturasComoSeQuiera (Juntas muchas)
open CodexBAvocetasUnaPotenciaComunParaTodasLasAlturas (Alineadas alinea)
open CodexBAvocetasLaDobleDesigualdadDelAjuste (Ajuste entero previo)
open CodexBAvocetasLaEleccionDeLaBasePorDosRestos (altas)
open CodexBAvocetasLaSubidaYLaBajadaElegidas (Camino realiza altura subida)
open CodexBAvocetasLaEntradaDesdeOtraSubida (socio)
open CodexBAvocetasLaBajadaAnteriorTodaviaEsMuyAlta (anterior)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (inferior)
open CodexBAvocetasUnaEsquinaEnCadaBajadaElegida (todas)
open CodexBAvocetasUnaBajadaComunYElRestoDelOrigen (baja amplia resto)

def Muchas (n m : ℕ) :=
  ∃I : Finset ℕ,I.card=m ∧ ∀d∈I,∃k,Esquina n d k

theorem conjunto (a : Alineadas P K R) (t : Camino K R E n b)
    (u : ∀e∈P,e≤E) (w : 2^(K+E)<b) : Muchas n P.card := by
  refine ⟨mueve P R,cantidad ..,?_⟩
  intro d v
  obtain ⟨e,h,rfl⟩ := mem_image.mp v
  obtain ⟨j,_,f⟩ := todas a t u w e h
  exact ⟨j,by rwa [add_comm]⟩

theorem progresion (m : ℕ) :
    ∃A>0,∃B>1,∃D,∀q,3∣A*q+B ∧ iterar D (A*q+B)<A*q+B ∧ Muchas (A*q+B) m := by
  obtain ⟨P,rfl,K,R,a⟩ := alinea m
  let E := P.sup id+R+1
  have r : R<E := by dsimp [E];omega
  have u (e : ℕ) (t : e∈P) : e≤E := by
    have h : e≤P.sup id := le_sup (f:=id) t
    dsimp [E]
    omega
  obtain ⟨b,l,g⟩ := altas (K+1) R E (2^(K+1+E)+2)
  have c : b≤2^R*b := Nat.le_mul_of_pos_left _ (by positivity)
  have l₂ : 2<b := (Nat.le_add_left 2 _).trans_lt l
  have l₃ : 2<2^R*b := l₂.trans_le c
  refine ⟨2^R*(3^(K+1)*2^E),by positivity,2^R*b-1,by omega,R+E,fun q=>?_⟩
  let z := b+3^(K+1)*2^E*q
  have w : 2^(K+1+E)+2<z := l.trans_le (Nat.le_add_right ..)
  have z₂ : 2<z := l₂.trans_le (Nat.le_add_right ..)
  have h := realiza (by omega : 0<z) (g q).1 (g q).2
  have e : 2^R*(3^(K+1)*2^E)*q+(2^R*b-1)=2^R*z-1 := by
    rw [mul_assoc,show 2^R*z=2^R*b+2^R*(3^(K+1)*2^E*q) by unfold z;rw [mul_add]]
    omega
  rw [e]
  exact ⟨resto h,baja h (by omega) r,conjunto (amplia a) h u ((Nat.le_add_right ..).trans_lt w)⟩

end CodexBAvocetasUnaProgresionConTantasEsquinasComoSePida
#print axioms CodexBAvocetasUnaProgresionConTantasEsquinasComoSePida.conjunto
#print axioms CodexBAvocetasUnaProgresionConTantasEsquinasComoSePida.progresion
