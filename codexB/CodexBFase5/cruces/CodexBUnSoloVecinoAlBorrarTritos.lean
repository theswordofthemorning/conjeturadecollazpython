import CodexBUnaUveSinVecinosDeSuClaseEnNingunaEscala

/- Codex B · R581. Basta un radio fijo tras borrar dos tritos. Incluso vale escoger la escala en una lista finita. -/
namespace CodexBUnSoloVecinoAlBorrarTritos
open Finset
open Salidas (T iterar sumar)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBLosPisosDelFrenteTernario (piso tabla forma altura pertenece_tabla tamano)
open CodexBCadaCandidataTieneOrigenUnico (centro normal pertenece_centro mismo_centro)
open CodexBPonerCualquierPrefijoSobreElPlano (coloca normaliza cero positivo)
open CodexBLasRespuestasDesdeUnConjuntoDelPlano (Punto Valido Acepta Cubre ambas valido rama miembros dos_ramas)
open CodexBUnaFranjaParaTodosLosPrefijos (Ventana)
open CodexBTodoConjuntoFinitoCoincideBajoCadaPrefijo (muchos semilla falla todos)
open CodexBUnaListaFinitaYUnaSolaImplicacion (Dentro inferior hijo padre)
open CodexBLaPrimeraEntradaDesdeFueraDeUnaClase (Fuera avanza)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas)
open CodexBLaFronteraDeTodasLasAlturasSonLasUves (Borde valida hay exacta)
open CodexBTodaEntradaAUnaEsUnaUveReal (genuina real)
open CodexBElMargenQueSeMantieneAlDuplicar (Cerca Radio Local central arbol detiene segmento)
open Reinicios (peso alzar)
open CodexBLasRespuestasDesdeUnConjuntoDelPlano (traslada)
open CodexBElPrefijoQueAdmiteMultiplosDeTres (Sala todos_los_pisos)
open CodexBBloquesDeTresEnTodasLasEscalas (franjas margen)
open CodexBLosDosBordesDeLosBloquesCompletos (Galeria Puerta base avance)
open CodexBElFrenteConservaCadaClase (Conserva orbita)
open CodexBLaPuertaDeUnaPropiedadInvariante (Halo quiebra cambia)
open CodexBLasVentanasBajoUnaUve (Escalas simple)
open CodexBElPrecioDeUnCicloDesconocido (Periodico)
open CodexBEncuentroDieciseis (viajero)
open CodexBTodasLasPrimerasUvesDeUnaSubfamilia (Uve)
open CodexBCadaClaseAcotaSusPropiosPuntosPeriodicos (cota conserva)
open CodexBUnaUveSinVecinosDeSuClaseEnNingunaEscala (Viva hueco contrario)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def CercaDeSuClase (a w R N : ℕ) :=
  ∀ y>N, Viva y → Identicos a y → ∃ j, 1≤j ∧ j≤w+2 ∧
    ∃ x>0, Cerca R (y/3^j) x ∧ (j=1 → x%3≠0) ∧ Identicos a x

theorem flexible (u : 0<a) (w : ℕ) :
    Collatz ↔ ∃ R N, CercaDeSuClase a w R N := by
  constructor
  · intro f
    refine ⟨0,9,fun y v _ _=>⟨2,by omega,by omega,y/3^2,by norm_num;omega,
      by unfold Cerca;omega,by omega,?_⟩⟩
    exact CodexBUnSoloColorQueSeProlongue.todos f u (by norm_num;omega)
  rintro ⟨R,N,h⟩
  by_contra g
  obtain ⟨y,t,_,v,z,c⟩ := hueco g u (by decide : 0<1) w R N
  obtain ⟨j,b,d,x,_,q,e,r⟩ := h y t v z
  exact simple c b d q e r

theorem fijo (u : 0<a) (l : 2≤j) :
    Collatz ↔ ∃ R N, ∀ y>N, Viva y → Identicos a y →
      ∃ x>0, Cerca R (y/3^j) x ∧ Identicos a x := by
  constructor
  · intro f
    refine ⟨0,3^j,fun y v _ _=>?_⟩
    have t : 0<y/3^j := Nat.div_pos v.le (by positivity)
    exact ⟨_,t,by unfold Cerca;omega,CodexBUnSoloColorQueSeProlongue.todos f u t⟩
  rintro ⟨R,N,h⟩
  apply (flexible u j).mpr
  refine ⟨R,N,fun y v z a=>?_⟩
  obtain ⟨x,t,c,e⟩ := h y v z a
  exact ⟨j,by omega,by omega,x,t,c,by omega,e⟩

theorem nueve :
    Collatz ↔ ∃ R N, ∀ y>N, DosRamas y → LlegaA1 y →
      ∃ x>0, Cerca R (y/9) x ∧ LlegaA1 x := by
  constructor
  · intro g
    exact ⟨0,9,fun y v _ _=>⟨y/9,by omega,by unfold Cerca;omega,g _ (by omega)⟩⟩
  rintro ⟨R,N,h⟩
  apply (fijo (by decide : 0<1) (by decide : 2≤2)).mpr
  refine ⟨R,N,fun y v z t=>?_⟩
  obtain ⟨x,p,r,l⟩ := h y v z.1 ((llega_a_1_iff _).mpr (identicos_symm t))
  exact ⟨x,p,r,identicos_symm ((llega_a_1_iff _).mp l)⟩

theorem contraparte (g : ¬Collatz) (R N : ℕ) :
    ∃ y>N, DosRamas y ∧ ¬LlegaA1 y ∧ ∀ x, Cerca R (y/9) x → LlegaA1 x := by
  obtain ⟨y,t,_,d,h,c⟩ := contrario g (by decide : 0<1) (by decide : 0<1) 0 R N
  refine ⟨y,t,d,fun e=>h (identicos_symm ((llega_a_1_iff _).mp e)),fun x v=>?_⟩
  exact (llega_a_1_iff _).mpr (identicos_symm (simple c (by decide : 1≤2) (by decide) v (by omega)))

end CodexBUnSoloVecinoAlBorrarTritos
#print axioms CodexBUnSoloVecinoAlBorrarTritos.flexible
#print axioms CodexBUnSoloVecinoAlBorrarTritos.fijo
#print axioms CodexBUnSoloVecinoAlBorrarTritos.nueve
#print axioms CodexBUnSoloVecinoAlBorrarTritos.contraparte
