import CodexBElPrefijoQueAdmiteMultiplosDeTres

/- Codex B · R575. Una clase elegida llena a la vez intervalos completos multiplicados por cada potencia de tres hasta una altura prescrita. -/
namespace CodexBBloquesDeTresEnTodasLasEscalas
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem ventana (h : Ventana r k p) (t : i<2^d) : Ventana r (d+k) (2^d*p+i) := by
  have a := Nat.mul_le_mul_left (2^d) h.1
  have b := Nat.mul_le_mul_left (2^d) h.2
  rw [Nat.mul_succ (2^d) p] at b
  rw [Ventana,pow_add,mul_assoc,mul_assoc]
  omega

theorem franjas (l : 0<a) (v : 0<r) (W L : ℕ) :
    ∃ H, ∀ k≥H, ∃ p, Ventana r k p ∧ Ventana r k (p+L) ∧ ∀ i≤L, Sala a W (p+i) := by
  let d := (L+2)*3^W
  have e : (L+2)*3^W≤2^d := (Nat.lt_two_pow_self (n:=d)).le
  have t : L+2≤2^d := (Nat.le_mul_of_pos_right _ (by positivity : 0<3^W)).trans e
  obtain ⟨H,f⟩ := muchos (valida (W+d)) l v 0
  refine ⟨d+H,fun k g=>?_⟩
  obtain ⟨j,w⟩ := Nat.exists_eq_add_of_le (by omega : d≤k)
  obtain ⟨p,u,_,z⟩ := f j (by omega)
  rw [w]
  refine ⟨2^d*p+1,ventana u (by omega : 1<2^d),?_,?_⟩
  · rw [Nat.add_assoc]
    exact ventana u (by omega : 1+L<2^d)
  · intro i b
    exact todos_los_pisos e (z 0 le_rfl) b

theorem margen (l : 0<a) (v : 0<r) (W N R : ℕ) :
    ∃ p, Radio R (fun q=>Dentro r N q ∧ Sala a W q) p := by
  obtain ⟨H,f⟩ := franjas l v W (2*R)
  obtain ⟨p,t,u,c⟩ := f (max N H) (by omega)
  exact ⟨_,segmento t u (by omega : N≤max N H) c⟩

end CodexBBloquesDeTresEnTodasLasEscalas
#print axioms CodexBBloquesDeTresEnTodasLasEscalas.ventana
#print axioms CodexBBloquesDeTresEnTodasLasEscalas.franjas
#print axioms CodexBBloquesDeTresEnTodasLasEscalas.margen
