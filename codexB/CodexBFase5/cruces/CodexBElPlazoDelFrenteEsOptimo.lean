import CodexBElPrecioYLaPrimeraFecha

/- Codex B · R554. Se alcanza el frente en a lo sumo d+1 pasos. Ese plazo es necesario para algún viajero en cada d. La trayectoria que lo muestra termina en el ciclo conocido. -/
namespace CodexBElPlazoDelFrenteEsOptimo
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open CodexBElMenorYLasDosCabeceras (llegada avanza paso_uno duplica)
open CodexBAgregarUnCeroTrasElPrimerUno (Falla Marca Primera Paso)
open CodexBUnaSolaExcepcionEnElCorte (Cubierto)
open CodexBTodoViajeroTocaLaUltimaTerceraParte (cabecera punto frente pertenece en_frente extremo contiene crece sube cubre)
open CodexBElFrenteConservaCadaClase (representa cubierto)
open CodexBElDestinoAltoRecuerdaAlBajo (nivel escala bajo escribe limite nivel_punto base pareja comprime)
open CodexBLosPisosDelFrenteTernario (celda piso tabla posiciones ubica forma altura pertenece_tabla tamano)
open CodexBElFrenteAgotaLosPisos (sitio ubica_punto piso_de hasta aparece agota)
open CodexBDosMandosParaElFrente (boton gira sube_piso botones creacion ambas)
open CodexBReglasDeLaVueltaYElAscenso (formulas mismo arriba divide unico)
open CodexBVentanaTernaria (largo periodo recorta)
open CodexBUnaSolaVueltaPorPiso (en_piso vueltas recorre cierra)
open CodexBEncuentroDieciseis (viajero)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas)
open CodexBTodasLasPrimerasUvesDeUnaSubfamilia (Uve)
open CodexBElPrecioDeUnCicloDesconocido (Periodico)
open CodexBCadaAscensoEsCandidatoAUve (resto candidata mod_nueve siguiente)
open CodexBCadaCandidataTieneOrigenUnico (centro normal pertenece_centro mismo_centro destino entrada)
open CodexBDosOCuatroPosicionesPorEntrada (ancho hijo desfase posicion arranca sigue nueve lee candidato)
open CodexBElOrigenDeCadaPosicion (ancla origen entra recupera unico_origen biyeccion)
open CodexBElPrecioDeLaDireccionEnElFrente (precio fecha cotas completa)
open CodexBUnTritoPorPisoYUnBitFinal (posicionT salto tipo tipo_bit unidad_bit legal paridad hijos)
open CodexBElPrecioYLaPrimeraFecha (Inicial)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Cubre (d k : ℕ) := ∀ x, 0<x → x<3*2^d → ∃ j≤k, iterar j x∈frente d

theorem cinco (k : ℕ) : 5∉frente k := by
  intro t
  have u := (forma (piso_de t)).1
  rw [show nivel 5=1 by decide +kernel] at u
  exact (by decide : ¬2*3^1≤5) u

theorem tres (h : j≤d) (n : ℕ) : iterar j (2^d*3)∉frente n := by
  intro u
  apply (forma (piso_de u)).2.2
  apply (CodexBFaseTrece.tres _ _).mpr
  rw [mul_comm (2^d)]
  exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ h)

theorem tarda (d : ℕ) (h : j≤d+1) : iterar j (2^d*3)∉frente (d+1) := by
  rcases lt_or_eq_of_le h with v|rfl
  · exact tres (by omega) _
  rw [sumar,CodexBCopiasEnProgresion.quita,show iterar 1 3=5 by decide +kernel]
  exact cinco _

theorem testigo (d : ℕ) :
    ∃ x, 0<x ∧ x<3*2^d ∧ (∀ j≤d, iterar j x∉frente d) ∧ iterar (d+1) x∈frente d := by
  cases d with
  | zero =>
    refine ⟨1,by decide,by decide,fun j h=>?_,?_⟩
    · have e : j=0 := by omega
      rw [e,iterar]
      intro t
      have a := (forma (piso_de t)).1
      have u : 0<3^nivel 1 := by positivity
      omega
    rw [show iterar (0+1) 1=2 by decide +kernel]
    exact contiene _
  | succ d =>
    refine ⟨2^d*3,by positivity,?_,fun j h=>tarda d h,?_⟩
    · have t : 0<2^d := by positivity
      rw [pow_succ];omega
    rw [show d+1+1=d+2 by omega,sumar,CodexBCopiasEnProgresion.quita,
      show iterar 2 3=8 by decide +kernel]
    exact sube (show 1≤d+1 by omega) (en_frente.mpr ⟨1,by decide,by decide +kernel⟩)

theorem minimo (d : ℕ) : IsLeast {k : ℕ | Cubre d k} (d+1) := by
  refine ⟨fun _ l u=>cubre l u,?_⟩
  intro k h
  obtain ⟨x,p,t,e,_⟩ := testigo d
  obtain ⟨j,v,f⟩ := h x p t
  by_contra! a
  exact e j (by omega) f

end CodexBElPlazoDelFrenteEsOptimo
#print axioms CodexBElPlazoDelFrenteEsOptimo.cinco
#print axioms CodexBElPlazoDelFrenteEsOptimo.tres
#print axioms CodexBElPlazoDelFrenteEsOptimo.tarda
#print axioms CodexBElPlazoDelFrenteEsOptimo.testigo
#print axioms CodexBElPlazoDelFrenteEsOptimo.minimo
