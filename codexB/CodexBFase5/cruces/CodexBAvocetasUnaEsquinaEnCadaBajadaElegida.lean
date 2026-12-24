import CodexBAvocetasLaBajadaAnteriorTodaviaEsMuyAlta

/- Codex B · R1552 · Avocetas. Para cada altura alineada, el reloj del origen en el encuentro mínimo es exactamente la subida más el número de divisiones elegidas. -/
namespace CodexBAvocetasUnaEsquinaEnCadaBajadaElegida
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

theorem esquina (t : Camino K R E n b) (a : Ajuste R k e)
    (l : 2^e≡1 [MOD 3^k]) (h : e≤E) (r : k≤K) (v : 2^(k+e)<b) :
    ∃j≤k,Esquina n (R+e) j := by
  obtain ⟨d,f,j,w,c⟩ := inferior (socio t a l h v)
  have u : R<d :=
    lt_of_not_ge fun m=>subida t ⟨d,m,j,w.trans r,c.1⟩
  have z : d=R+e := by
    obtain ⟨s,g⟩ := Nat.exists_eq_add_of_le u.le
    apply f.antisymm
    by_contra! q
    rw [g] at c
    exact anterior t a h (by omega : s<e) w c.1
  exact ⟨j,w,z ▸ c⟩

theorem todas (a : Alineadas P K R) (t : Camino K R E n b)
    (u : ∀e∈P,e≤E) (w : 2^(K+E)<b) :
    ∀e∈P,∃j≤K,Esquina n (R+e) j := by
  intro e q
  obtain ⟨z,k,r,l,f,g⟩ := a e q
  have h := u e q
  have v := (Nat.pow_le_pow_right (by decide : 0<2) (Nat.add_le_add r h)).trans_lt w
  obtain ⟨j,d,y⟩ := esquina t (entero z f g) l h r v
  exact ⟨j,d.trans r,y⟩

end CodexBAvocetasUnaEsquinaEnCadaBajadaElegida
#print axioms CodexBAvocetasUnaEsquinaEnCadaBajadaElegida.esquina
#print axioms CodexBAvocetasUnaEsquinaEnCadaBajadaElegida.todas
