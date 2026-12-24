import CodexBBloquesDeTresEnTodasLasEscalas

/- Codex B · R576. Al agregar un bit, la única salida de los niveles completos y un nivel de unidades tiene dos ramas. -/
namespace CodexBLosDosBordesDeLosBloquesCompletos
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Galeria (P : ℕ → Prop) (w p : ℕ) :=
  ∀ h≤w+1, ∀ z<3^h, (h=w+1 → z%3≠0) → P (p*3^h+z)

def Puerta (w p y : ℕ) := y/3^(w+2)=p ∧ DosRamas y

theorem base (g : Galeria P w p) : P p := by
  simpa using g 0 (by omega) 0 (by decide) (by omega)

theorem divide (t : h≤w+1) (u : x<2*3^h) (v : x%2=0) (f : h=w+1 → x%3≠0)
    (q : Galeria P w p) : P (T (2*(p*3^h)+x)) := by
  have e : T (2*(p*3^h)+x)=p*3^h+x/2 := by unfold T;split <;> omega
  rw [e]
  exact q h t (x/2) (by omega) (fun t=>by have := f t;omega)

theorem alto (u : x<2*3^h) (v : x%2=1) :
    T (2*(p*3^h)+x)=p*3^(h+1)+(3*x+1)/2 ∧
    (3*x+1)/2<3^(h+1) ∧ (3*x+1)/2%3≠0 := by
  rw [pow_succ,←mul_assoc p]
  unfold T
  split <;> omega

theorem salto (u : x<2*3^(w+1)) (v : x%2=1) (e : x%3≠0) :
    Puerta w p (T (2*(p*3^(w+1))+x)) := by
  obtain ⟨a,b,_⟩ := alto (p:=p) u v
  rw [a]
  refine ⟨?_,?_⟩
  · rw [add_comm,mul_comm p,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt b,zero_add]
  · have d : 9∣p*3^(w+1+1) := by
      refine dvd_mul_of_dvd_right ?_ _
      rw [pow_succ,pow_succ]
      exact ⟨3^w,by ring⟩
    obtain ⟨j,g⟩ := d
    rw [g]
    unfold DosRamas
    omega

theorem avance (a : ∀ n, P n ↔ P (T n)) (q : Galeria P w p)
    (u : ∀ y, Puerta w p y → P y) (l : b<2) : Galeria P w (2*p+b) := by
  intro h t z f g
  let x := b*3^h+z
  have e : x<2*3^h := by unfold x;interval_cases b <;> omega
  have m : h=w+1 → x%3≠0 := by
    intro he
    subst h
    have k := g rfl
    unfold x
    rw [pow_succ,←mul_assoc]
    omega
  rw [show (2*p+b)*3^h+z=2*(p*3^h)+x by unfold x;ring,a]
  by_cases r : x%2=0
  · exact divide t e r m q
  have v : x%2=1 := by omega
  by_cases i : h=w+1
  · subst h
    exact u _ (salto e v (m rfl))
  obtain ⟨j,k,n⟩ := alto (p:=p) e v
  rw [j]
  exact q _ (by omega) _ k (fun _=>n)

end CodexBLosDosBordesDeLosBloquesCompletos
#print axioms CodexBLosDosBordesDeLosBloquesCompletos.base
#print axioms CodexBLosDosBordesDeLosBloquesCompletos.divide
#print axioms CodexBLosDosBordesDeLosBloquesCompletos.alto
#print axioms CodexBLosDosBordesDeLosBloquesCompletos.salto
#print axioms CodexBLosDosBordesDeLosBloquesCompletos.avance
