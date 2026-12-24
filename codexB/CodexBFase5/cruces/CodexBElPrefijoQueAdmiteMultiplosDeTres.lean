import CodexBUnCambioAisladoEnCualquierLista

/- Codex B · R574. Un bloque de prefijos de forma binaria fija permite entrar en el plano aun desde múltiplos de tres. -/
namespace CodexBElPrefijoQueAdmiteMultiplosDeTres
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


variable {W : ℕ}

def Sala (a W p : ℕ) :=
  ∀ h≤W, ∀ z<3^h, Identicos a (p*3^h+z)

theorem coloca_centro (q : x%3≠0) (t : x<3^h) (p : ℕ) :
    coloca (centro h x) p=p*3^h+x := by
  rw [normaliza (pertenece_centro q _),show centro h x%3^h=x%3^h from normal _ _,
    Nat.mod_eq_of_lt t]

theorem agrupa (h1 : h≤W) (x1 : 0<x) (x2 : x<2^d)
    (c : Cubre a (tabla (W+d)) p) :
    Identicos a (2^d*(p*3^h)+x) := by
  have t := CodexBUnSufijoBinarioEsUnSufijoTernario.borra x1 x2
  have z : iterar d x<3^(h+peso d x) :=
    t.2.trans_le (Nat.pow_le_pow_right (by decide : 0<3) (by omega : peso d x≤h+peso d x))
  have y := pertenece_centro t.1 (h+peso d x)
  have u : h+peso d x≤W+d := Nat.add_le_add h1 (CodexBTrazo.cota d x)
  have e := c _ (pertenece_tabla.mpr ⟨_,u,y⟩)
  unfold Acepta at e
  rw [coloca_centro t.1 z] at e
  apply (traslada _ _ d).mpr
  rw [add_comm,(alzar d x (p*3^h)).1]
  rw [pow_add] at e
  convert e using 1
  ring

theorem cabe (u : z<3^h) (l : h≤W) (v : i≤L)
    (e : (L+2)*3^W≤2^d) :
    0<(1+i)*3^h+z ∧ (1+i)*3^h+z<2^d := by
  refine ⟨by positivity,?_⟩
  have t := Nat.mul_le_mul (show 1+i+1≤L+2 by omega)
    (Nat.pow_le_pow_right (by decide : 0<3) l)
  rw [add_mul (1+i) 1,one_mul] at t
  omega

theorem todos_los_pisos (e : (L+2)*3^W≤2^d)
    (c : Cubre a (tabla (W+d)) p) (v : i≤L) :
    Sala a W (2^d*p+1+i) := by
  intro h l z u
  obtain ⟨q,t⟩ := cabe u l v e
  convert agrupa l q t c using 1
  ring

end CodexBElPrefijoQueAdmiteMultiplosDeTres
#print axioms CodexBElPrefijoQueAdmiteMultiplosDeTres.coloca_centro
#print axioms CodexBElPrefijoQueAdmiteMultiplosDeTres.agrupa
#print axioms CodexBElPrefijoQueAdmiteMultiplosDeTres.cabe
#print axioms CodexBElPrefijoQueAdmiteMultiplosDeTres.todos_los_pisos
