import CodexBLasVentanasBajoUnaUve

/- Codex B · R579. Se puede evitar el ciclo de una clase sin suponer ninguna cota común a todas las clases. -/
namespace CodexBCadaClaseAcotaSusPropiosPuntosPeriodicos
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem retorno (h : Periodico y) (e : Identicos x y) : ∃ k, iterar k x=y := by
  obtain ⟨i,j,v⟩ := (CodexBIdentidad.shortcut ..).mp e
  obtain ⟨n,l,f⟩ := h
  obtain ⟨r,g⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right j l)
  have a := CodexBElPrecioDeUnCicloDesconocido.mult f j
  rw [g,sumar,←v,←sumar] at a
  exact ⟨_,a⟩

theorem resto (f : iterar n x=x) (k : ℕ) :
    iterar k x = iterar (k%n) x := by
  have a := CodexBElPrecioDeUnCicloDesconocido.mult f (k/n)
  have b : (k/n)*n+k%n=k := by rw [mul_comm,Nat.div_add_mod]
  calc
    _ = iterar ((k/n)*n+k%n) x := by rw [b]
    _ = _ := by rw [sumar,a]

theorem cota (a : ℕ) : ∃ B, ∀ y>B, Identicos a y → ¬Periodico y := by
  by_cases h : ∃ x, Identicos a x ∧ Periodico x
  · obtain ⟨x,q,n,l,v⟩ := h
    refine ⟨(range n).sup (fun i=>iterar i x),fun y t g p=>?_⟩
    obtain ⟨k,rfl⟩ := retorno p (identicos_trans (identicos_symm q) g)
    rw [resto v] at t
    exact t.not_ge (le_sup (f:=fun i=>iterar i x) (mem_range.mpr (Nat.mod_lt k l)))
  exact ⟨0,fun y _ t u=>h ⟨y,t,u⟩⟩

theorem conserva (a : ℕ) : Conserva (Identicos a) := by
  intro n
  simpa only [iterar] using traslada a n 1

end CodexBCadaClaseAcotaSusPropiosPuntosPeriodicos
#print axioms CodexBCadaClaseAcotaSusPropiosPuntosPeriodicos.retorno
#print axioms CodexBCadaClaseAcotaSusPropiosPuntosPeriodicos.resto
#print axioms CodexBCadaClaseAcotaSusPropiosPuntosPeriodicos.cota
#print axioms CodexBCadaClaseAcotaSusPropiosPuntosPeriodicos.conserva
