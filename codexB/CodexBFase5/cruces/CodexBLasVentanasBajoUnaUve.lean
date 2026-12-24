import CodexBLaPuertaDeUnaPropiedadInvariante

/- Codex B · R578. Al dividir la posición de la V por potencias de tres aparecen intervalos centrados, de radio prescrito, en todas las escalas inferiores. -/
namespace CodexBLasVentanasBajoUnaUve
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Escalas (P : ℕ → Prop) (w R y : ℕ) :=
  ∀ j, 1≤j → j≤w+2 → ∀ x, Cerca (R*3^(w+2-j)) (y/3^j) x → (j=1 → x%3≠0) → P x

theorem reduce (h : Cerca (R*m) x y) (v : 0<m) : Cerca R (x/m) (y/m) := by
  have l := Nat.div_le_div_right (c:=m) h.1
  have u := Nat.div_le_div_right (c:=m) h.2
  rw [Nat.add_mul_div_right _ _ v] at l u
  exact ⟨l,u⟩

theorem despliega (h : Galeria P w (x/3^k)) (e : k≤w+1) (f : k=w+1 → x%3≠0) :
    P x := by
  have u : k=w+1 → x%3^k%3≠0 := by
    intro t
    have v : 3∣3^k := by rw [t,pow_succ];exact Nat.dvd_mul_left _ _
    rw [Nat.mod_mod_of_dvd _ v]
    exact f t
  have a := h k e (x%3^k) (Nat.mod_lt x (by positivity)) u
  rwa [mul_comm,Nat.div_add_mod] at a

theorem franjas (h : Halo P w r N R p) (t : Puerta w p y) : Escalas P w R y := by
  intro j a b x c u
  have g := reduce c (by positivity)
  rw [Nat.div_div_eq_div_mul,←pow_add,Nat.add_sub_of_le b,t.1] at g
  exact despliega (h _ g).2 (by omega) (fun z=>u (by omega))

theorem simple (h : Escalas P w R y) (a : 1≤j) (b : j≤w+2)
    (c : Cerca R (y/3^j) x) (u : j=1 → x%3≠0) : P x := by
  have f := Nat.le_mul_of_pos_right R (by positivity : 0<3^(w+2-j))
  exact h j a b x (by unfold Cerca at *;omega) u

theorem altura (t : Puerta w p y) (v : Dentro r N p) (l : 0<r) : 2<y ∧ N<y := by
  obtain ⟨d,a,g,_⟩ := v
  have e := (Nat.lt_two_pow_self (n:=d)).trans_le
    ((Nat.le_mul_of_pos_right _ l).trans g)
  have z := Nat.div_le_self y (3^(w+2))
  rw [t.1] at z
  have j := Nat.mul_div_le y (3^(w+2))
  rw [t.1] at j
  have c : 0<3^w := by positivity
  have b := Nat.le_mul_of_pos_right (3^(w+2)) (by omega : 0<p)
  have h : 2<3^(w+2) := by rw [pow_add];omega
  exact ⟨(h.trans_le b).trans_le j,by omega⟩

end CodexBLasVentanasBajoUnaUve
#print axioms CodexBLasVentanasBajoUnaUve.reduce
#print axioms CodexBLasVentanasBajoUnaUve.despliega
#print axioms CodexBLasVentanasBajoUnaUve.franjas
#print axioms CodexBLasVentanasBajoUnaUve.simple
#print axioms CodexBLasVentanasBajoUnaUve.altura
