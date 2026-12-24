import CodexBCadaClaseAcotaSusPropiosPuntosPeriodicos

/- Codex B · R580. Si dos clases existen, cada clase deja primeras V con huecos simultáneos y arbitrarios en todas las escalas ternarias prescritas. -/
namespace CodexBUnaUveSinVecinosDeSuClaseEnNingunaEscala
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


abbrev Viva := CodexBTodaEntradaAUnaEsUnaUveReal.Real

theorem hueco (g : ¬Collatz) (u : 0<a) (v : 0<r) (w R N : ℕ) :
    ∃ y>N, Dentro r N (y/3^(w+2)) ∧ Viva y ∧ Identicos a y ∧
    Escalas (fun x=>¬Identicos a x) w R y := by
  obtain ⟨B,t⟩ := cota a
  obtain ⟨b,l,h⟩ := CodexBNingunPrefijoDecideLaClase.distinta g a
  obtain ⟨p,q,y,e,f⟩ := cambia (conserva a) u (identicos_refl a) l h v w (max B N) R
  have z := (central q).1
  have m := (CodexBLasVentanasBajoUnaUve.altura e z v).2
  have s := t _ (by omega : B<y) f
  refine ⟨y,by omega,?_,⟨e.2,s,fun _ k _ _=>(CodexBTodasLasPrimerasUvesDeUnaSubfamilia.dos
    k e.2).mpr s⟩,f,CodexBLasVentanasBajoUnaUve.franjas q e⟩
  obtain ⟨d,j,o⟩ := z
  rw [e.1]
  exact ⟨d,by omega,o⟩

theorem contrario (g : ¬Collatz) (u : 0<a) (v : 0<r) (w R N : ℕ) :
    ∃ y>N, Dentro r N (y/3^(w+2)) ∧ DosRamas y ∧ ¬Identicos a y ∧
    Escalas (Identicos a) w R y := by
  obtain ⟨b,l,h⟩ := CodexBNingunPrefijoDecideLaClase.distinta g a
  obtain ⟨p,q,y,e,f⟩ := quiebra (conserva a) u (identicos_refl a) l h v w N R
  have z := (central q).1
  exact ⟨y,(CodexBLasVentanasBajoUnaUve.altura e z v).2,by rw [e.1];exact z,e.2,
    f,CodexBLasVentanasBajoUnaUve.franjas q e⟩

theorem uno (g : ¬Collatz) (v : 0<r) (w R N : ℕ) :
    ∃ y>N, Dentro r N (y/3^(w+2)) ∧ Viva y ∧ LlegaA1 y ∧
      ∀ j, 1≤j → j≤w+2 → ∀ x, Cerca R (y/3^j) x → (j=1 → x%3≠0) → ¬LlegaA1 x := by
  obtain ⟨y,l,e,t,q,s⟩ := hueco g (by decide : 0<1) v w R N
  exact ⟨y,l,e,t,(llega_a_1_iff _).mpr (identicos_symm q),
    fun _ h f _ b a p=>simple s h f b a (identicos_symm ((llega_a_1_iff _).mp p))⟩

end CodexBUnaUveSinVecinosDeSuClaseEnNingunaEscala
#print axioms CodexBUnaUveSinVecinosDeSuClaseEnNingunaEscala.hueco
#print axioms CodexBUnaUveSinVecinosDeSuClaseEnNingunaEscala.contrario
#print axioms CodexBUnaUveSinVecinosDeSuClaseEnNingunaEscala.uno
