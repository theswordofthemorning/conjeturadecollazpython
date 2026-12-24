import CodexBLaPrimeraEntradaDesdeFueraDeUnaClase

/- Codex B · R570. En la tabla completa sólo las candidatas a V del piso siguiente pueden cambiar una respuesta común. -/
namespace CodexBLaFronteraDeTodasLasAlturasSonLasUves
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBElMenorYLasDosCabeceras (llegada avanza paso_uno duplica)
open CodexBTodoViajeroTocaLaUltimaTerceraParte (cabecera punto frente pertenece en_frente contiene sube)
open CodexBElDestinoAltoRecuerdaAlBajo (nivel escala bajo escribe limite base)
open CodexBLosPisosDelFrenteTernario (piso tabla forma altura pertenece_tabla tamano)
open CodexBElFrenteAgotaLosPisos (sitio piso_de ubica_punto aparece)
open CodexBDosMandosParaElFrente (boton gira sube_piso paso_frente)
open CodexBReglasDeLaVueltaYElAscenso (mismo arriba)
open CodexBCadaCandidataTieneOrigenUnico (centro normal pertenece_centro mismo_centro)
open CodexBElPrecioDeLaDireccionEnElFrente (precio fecha completa)
open CodexBLasTresCopiasYElCambioDeBit (copia triple seleccion)
open CodexBTrazo (Trazo junta)
open CodexBPonerCualquierPrefijoSobreElPlano (coloca normaliza cero dos uno positivo lee pasa)
open CodexBLasRespuestasDesdeUnConjuntoDelPlano (Punto Valido Acepta Cubre ambas valido rama lector frente_entero monotona miembros dos_ramas)
open CodexBUnaFranjaParaTodosLosPrefijos (Ventana)
open CodexBTodasLasClasesEnCadaLinea (color linea)
open CodexBTodoConjuntoFinitoCoincideBajoCadaPrefijo (incluye muchos semilla falla todos)
open CodexBUnaListaFinitaYUnaSolaImplicacion (Dentro Cierra inferior hijo padre criterio grieta)
open CodexBLaPrimeraEntradaDesdeFueraDeUnaClase (Fuera aparece_clase)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas)
open CodexBCadaAscensoEsCandidatoAUve (candidata)
open CodexBElPrecioDeUnCicloDesconocido (Periodico)
open CodexBEncuentroDieciseis (viajero)
open CodexBTodasLasPrimerasUvesDeUnaSubfamilia (Uve)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Borde (w y : ℕ) := y∈piso (w+1) ∧ DosRamas y

theorem valida (w : ℕ) : Valido (tabla w) := by
  intro x h
  obtain ⟨_,_,p⟩ := pertenece_tabla.mp h
  exact valido p

theorem hay (w : ℕ) : (tabla w).Nonempty :=
  ⟨2,pertenece_tabla.mpr ⟨0,by omega,by simp [piso]⟩⟩

theorem exacta : (y∈ambas (tabla w) ∧ y∉tabla w) ↔ Borde w y := by
  rw [ambas,mem_union,mem_image,mem_image]
  constructor
  · rintro ⟨(⟨x,q,rfl⟩|⟨x,q,rfl⟩),n⟩
    · obtain ⟨k,l,b⟩ := pertenece_tabla.mp q
      exact (n (pertenece_tabla.mpr ⟨k,l,mismo b⟩)).elim
    obtain ⟨k,l,b⟩ := pertenece_tabla.mp q
    have t : k=w := by
      by_contra f
      exact n (pertenece_tabla.mpr ⟨k+1,by omega,arriba b⟩)
    subst k
    exact ⟨arriba b,candidata b⟩
  · rintro ⟨t,u⟩
    obtain ⟨x,q,rfl⟩ := (CodexBCadaCandidataTieneOrigenUnico.exacto t).mpr u
    refine ⟨Or.inr ⟨x,pertenece_tabla.mpr ⟨w,le_rfl,q⟩,rfl⟩,?_⟩
    intro j
    obtain ⟨k,l,v⟩ := pertenece_tabla.mp j
    have r := (altura t).symm.trans (altura v)
    omega

theorem sale (f : ¬Collatz) (l : 0<a) (v : 0<r) (w N : ℕ) :
    ∃ p, Dentro r N p ∧ Cubre a (tabla w) p ∧ ∃ y, Borde w y ∧ ¬Acepta a y p := by
  obtain ⟨p,t,c,y,q,u,g⟩ := grieta f (valida w) (hay w) l v N
  exact ⟨p,t,c,y,exacta.mp ⟨q,u⟩,g⟩

theorem entra (f : ¬Collatz) (l : 0<a) (v : 0<r) (w N : ℕ) :
    ∃ p, Dentro r N p ∧ Fuera a (tabla w) p ∧ ∃ y, Borde w y ∧ Acepta a y p := by
  obtain ⟨p,t,c,y,q,u,g⟩ := aparece_clase f (valida w) (hay w) l v N
  exact ⟨p,t,c,y,exacta.mp ⟨q,u⟩,g⟩

theorem cantidad (w : ℕ) :
    ((ambas (tabla (w+1))) \ tabla (w+1)).card=2*3^w := by
  have e : (ambas (tabla (w+1))) \ tabla (w+1)=(piso (w+1)).image sube_piso := by
    ext y
    rw [mem_sdiff,exacta,mem_image]
    constructor
    · exact fun g=>(CodexBCadaCandidataTieneOrigenUnico.exacto g.1).mpr g.2
    · rintro ⟨x,p,rfl⟩
      exact ⟨arriba p,candidata p⟩
  rw [e,card_image_of_injOn,CodexBLosPisosDelFrenteTernario.posiciones]
  exact fun _ p _ q t=>CodexBCadaAscensoEsCandidatoAUve.inyectiva p q t

end CodexBLaFronteraDeTodasLasAlturasSonLasUves
#print axioms CodexBLaFronteraDeTodasLasAlturasSonLasUves.valida
#print axioms CodexBLaFronteraDeTodasLasAlturasSonLasUves.hay
#print axioms CodexBLaFronteraDeTodasLasAlturasSonLasUves.exacta
#print axioms CodexBLaFronteraDeTodasLasAlturasSonLasUves.sale
#print axioms CodexBLaFronteraDeTodasLasAlturasSonLasUves.entra
#print axioms CodexBLaFronteraDeTodasLasAlturasSonLasUves.cantidad
