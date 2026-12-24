import CodexBLaFronteraDeTodasLasAlturasSonLasUves

/- Codex B · R571. Las entradas en la clase de uno a partir del segundo piso son primeras V de todas las subfamilias. -/
namespace CodexBTodaEntradaAUnaEsUnaUveReal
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
open CodexBLaFronteraDeTodasLasAlturasSonLasUves (Borde valida hay exacta entra sale)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Real (z : ℕ) := DosRamas z ∧ ¬Periodico z ∧
  ∀ a, viajero a → ∀ b h, Uve a b h z

theorem pequena (i : ℕ) : iterar i 1=1 ∨ iterar i 1=2 := by
  induction i with
  | zero => exact Or.inl (by rw [iterar])
  | succ i ih =>
    rw [CodexBVisita.paso]
    rcases ih with ih|ih <;> rw [ih] <;> decide +kernel

theorem sale_del_ciclo (t : 2<x) (h : Identicos 1 x) : ¬Periodico x := by
  obtain ⟨i,j,v⟩ := (CodexBIdentidad.shortcut ..).mp h
  rintro ⟨n,g,f⟩
  have u := Nat.le_mul_of_pos_right j g
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le u
  have a := CodexBElPrecioDeUnCicloDesconocido.mult f j
  rw [e,sumar,←v,←sumar] at a
  have b := pequena (i+r)
  omega

theorem genuina (t : 2<z) (u : DosRamas z) (g : Identicos 1 z) : Real z := by
  have e := sale_del_ciclo t g
  exact ⟨u,e,fun _ p _ _=>(CodexBTodasLasPrimerasUvesDeUnaSubfamilia.dos p u).mpr e⟩

theorem conserva (t : Borde (k+1) y) (p : ℕ) : DosRamas (coloca y p) := by
  have u : 9∣3^(k+2) := by rw [pow_add];exact Nat.dvd_mul_left _ _
  have g : coloca y p≡y [MOD 3^(k+2)] := by
    rw [normaliza t.1,add_comm (p*_)]
    exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_mod _ _)
  have h : coloca y p%9=y%9 := Nat.ModEq.of_dvd u g
  unfold DosRamas
  rw [h]
  exact t.2

theorem real (q : Borde (k+1) y) (v : 0<p) (c : Acepta 1 y p) :
    Real (coloca y p) := by
  refine genuina ?_ (conserva q p) c
  rw [normaliza q.1]
  have a := Nat.le_mul_of_pos_left (3^(k+2)) v
  have t : 0<3^k := by positivity
  have u : 2<3^(k+2) := by rw [pow_add]; omega
  change 2<p*3^(k+2)+y%3^(k+2)
  omega

theorem primera (f : ¬Collatz) (v : 0<r) (k N : ℕ) :
    ∃ p, Dentro r N p ∧ Fuera 1 (tabla (k+1)) p ∧
      ∃ y, Borde (k+1) y ∧ LlegaA1 (coloca y p) ∧ Real (coloca y p) := by
  obtain ⟨p,t,c,y,q,g⟩ := entra f (by decide : 0<1) v (k+1) N
  exact ⟨p,t,c,y,q,(llega_a_1_iff _).mpr (identicos_symm g),real q (inferior t v) g⟩

end CodexBTodaEntradaAUnaEsUnaUveReal
#print axioms CodexBTodaEntradaAUnaEsUnaUveReal.pequena
#print axioms CodexBTodaEntradaAUnaEsUnaUveReal.sale_del_ciclo
#print axioms CodexBTodaEntradaAUnaEsUnaUveReal.genuina
#print axioms CodexBTodaEntradaAUnaEsUnaUveReal.conserva
#print axioms CodexBTodaEntradaAUnaEsUnaUveReal.real
#print axioms CodexBTodaEntradaAUnaEsUnaUveReal.primera
