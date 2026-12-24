import CodexBElOrigenDeCadaPosicion

/- Codex B · R549. La dirección única obtenida retrocediendo hasta la entrada anterior da un precio de llegada. Hasta el piso k+1 basta la fecha 4k+2. -/
namespace CodexBElPrecioDeLaDireccionEnElFrente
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def precio : ℕ → ℕ → ℕ
  | 0,_ => 0
  | w+1,y => precio w (origen w y)+1+desfase y

theorem formula (p : x∈piso w) (t : i<ancho x) :
    precio (w+1) (hijo x i)=precio w x+1+i := by
  rw [precio,unico_origen p t,lee p t]

theorem alcanza (g : x∈frente d) (i : ℕ) : gira^[i] x∈frente (d+i) := by
  induction i with
  | zero => exact g
  | succ i ih => rw [Function.iterate_succ_apply'];exact (ambas ih).1

theorem camino (g : x∈frente d) (i : ℕ) : hijo x i∈frente (d+1+i) :=
  alcanza (ambas g).2 i

theorem fecha (p : y∈piso w) : y∈frente (precio w y) := by
  induction w generalizing y with
  | zero =>
    simp only [piso,mem_singleton] at p
    subst y
    exact contiene _
  | succ w ih =>
    obtain ⟨v,_,t⟩ := recupera p
    have e := camino (ih v) (desfase y)
    rw [t] at e
    exact e

theorem cotas (p : y∈piso (k+1)) : k+1≤precio (k+1) y ∧ precio (k+1) y≤4*k+2 := by
  induction k generalizing y with
  | zero =>
    have t := (recupera p).2.1
    have v : origen 0 y=2 := mem_singleton.mp (recupera p).1
    rw [v] at t
    have : ancho 2=2 := by decide
    rw [precio,precio]
    omega
  | succ k ih =>
    obtain ⟨v,t,_⟩ := recupera p
    obtain ⟨l,g⟩ := ih v
    unfold ancho at t
    rw [precio]
    split at t <;> omega

theorem completa (k : ℕ) : tabla (k+1)⊆frente (4*k+2) := by
  intro y p
  obtain ⟨w,l,t⟩ := pertenece_tabla.mp p
  apply sube _ (fecha t)
  cases w with
  | zero => rw [precio];omega
  | succ w => have := (cotas t).2;omega

end CodexBElPrecioDeLaDireccionEnElFrente
#print axioms CodexBElPrecioDeLaDireccionEnElFrente.formula
#print axioms CodexBElPrecioDeLaDireccionEnElFrente.alcanza
#print axioms CodexBElPrecioDeLaDireccionEnElFrente.camino
#print axioms CodexBElPrecioDeLaDireccionEnElFrente.fecha
#print axioms CodexBElPrecioDeLaDireccionEnElFrente.cotas
#print axioms CodexBElPrecioDeLaDireccionEnElFrente.completa
