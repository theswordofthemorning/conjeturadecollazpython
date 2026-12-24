import CodexBElCosteDeUnTritoEsUnoDosOCuatro

/- Codex B · R553. Una ruta de precio siete tiene un atajo de seis pasos. La fecha de primera aparición se puede distinguir de la suma de costes de la dirección. -/
namespace CodexBElPrecioYLaPrimeraFecha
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 5900000


def Inicial (y d : ℕ) := y∈frente d ∧ ∀ j<d, y∉frente j

theorem existe (p : y∈piso w) : ∃ d, Inicial y d := by
  have h : ∃ d, y∈frente d := ⟨_,fecha p⟩
  exact ⟨Nat.find h,Nat.find_spec h,fun _ l=>Nat.find_min h l⟩

theorem unica (e : Inicial y d) (f : Inicial y k) : d=k := by
  rcases lt_trichotomy d k with g|g|g
  · exact (f.2 _ g e.1).elim
  · exact g
  exact (e.2 _ g f.1).elim

theorem cotas (e : Inicial y d) (p : y∈piso w) : w≤d ∧ d≤precio w y := by
  obtain ⟨k,l,t⟩ := pertenece_tabla.mp (hasta d e.1)
  have v := (altura p).symm.trans (altura t)
  exact ⟨by omega,le_of_not_gt (fun f=>e.2 _ f (fecha p))⟩

theorem exacta (e : Inicial y d) : y∈frente k ↔ d≤k :=
  ⟨fun h=>le_of_not_gt (fun l=>e.2 k l h),fun l=>sube l e.1⟩

theorem atajo : 65∈piso 3 ∧ precio 3 65=7 ∧ Inicial 65 6 := by
  refine ⟨sitio.mpr (by decide),by decide +kernel,
    en_frente.mpr ⟨25,by decide,by decide +kernel⟩,?_⟩
  intro j l t
  obtain ⟨i,v,f⟩ := en_frente.mp (sube (show j≤5 by omega) t)
  have b : i<32 := v
  have z : punto 5 i≠65 := by interval_cases i <;> decide +kernel
  exact z f

end CodexBElPrecioYLaPrimeraFecha
#print axioms CodexBElPrecioYLaPrimeraFecha.existe
#print axioms CodexBElPrecioYLaPrimeraFecha.unica
#print axioms CodexBElPrecioYLaPrimeraFecha.cotas
#print axioms CodexBElPrecioYLaPrimeraFecha.exacta
#print axioms CodexBElPrecioYLaPrimeraFecha.atajo
