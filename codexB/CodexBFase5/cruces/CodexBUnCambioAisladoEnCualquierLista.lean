import CodexBElMargenQueSeMantieneAlDuplicar

/- Codex B · R573. Hay cambios en los dos sentidos aun exigiendo que todas las columnas vecinas den la misma respuesta anterior. -/
namespace CodexBUnCambioAisladoEnCualquierLista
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


variable {S : Finset ℕ}

theorem rectangulo (h : Valido S) (l : 0<a) (v : 0<r) (N R : ℕ) :
    ∃ p, Radio R (fun q=>Dentro r N q ∧ Cubre a S q) p := by
  obtain ⟨H,f⟩ := muchos h l v (2*R)
  obtain ⟨p,t,u,c⟩ := f (max N H) (by omega)
  exact ⟨_,segmento t u (by omega : N≤max N H) c⟩

theorem vacio (f : ¬Collatz) (h : Valido S) (a : ℕ) (v : 0<r) (N R : ℕ) :
    ∃ p, Radio R (fun q=>Dentro r N q ∧ Fuera a S q) p := by
  obtain ⟨x,l,g⟩ := CodexBNingunPrefijoDecideLaClase.distinta f a
  obtain ⟨p,c⟩ := rectangulo h l v N R
  exact ⟨p,fun q t=>⟨(c q t).1,fun y u z=>g (identicos_trans z
    (identicos_symm ((c q t).2 y u)))⟩⟩

theorem dentro (f : ¬Collatz) (h : Valido S) (e : S.Nonempty) (l : 0<a)
    (v : 0<r) (N R : ℕ) :
    ∃ p, Radio R (fun q=>Dentro r N q ∧ Fuera a S q) p ∧
    ∃ y∈ambas S, y∉S ∧ Acepta a y p := by
  obtain ⟨p,c⟩ := vacio f h a v N (2*R+1)
  obtain ⟨_,_,x,b,g⟩ := semilla h l (inferior (central c).1 v) 0
  have no : ¬(Dentro r N x ∧ Fuera a S x) := by
    obtain ⟨y,t⟩ := e
    exact fun d=>d.2 y t (g y t)
  obtain ⟨q,t,j,u,z⟩ := detiene c b no
  have m := central t
  have a1 : ¬Fuera a (ambas S) q :=
    fun b1=>z ⟨hijo m.1 u,avanza h _ _ b1 u⟩
  unfold Fuera at a1
  push Not at a1
  obtain ⟨y,g1,g2⟩ := a1
  exact ⟨q,t,y,g1,fun v1=>m.2 y v1 g2,g2⟩

theorem fuera (f : ¬Collatz) (h : Valido S) (e : S.Nonempty) (l : 0<a)
    (v : 0<r) (N R : ℕ) :
    ∃ p, Radio R (fun q=>Dentro r N q ∧ Cubre a S q) p ∧
    ∃ y∈ambas S, y∉S ∧ ¬Acepta a y p := by
  obtain ⟨p,c⟩ := rectangulo h l v N (2*R+1)
  obtain ⟨H,w⟩ := falla f e l (inferior (central c).1 v)
  obtain ⟨x,b,g⟩ := w H le_rfl
  have no : ¬(Dentro r N x ∧ Cubre a S x) := fun d=>g d.2
  obtain ⟨q,t,j,u,z⟩ := detiene c b no
  have m := central t
  have a1 : ¬Cubre a (ambas S) q :=
    fun b1=>z ⟨hijo m.1 u,(dos_ramas h a q).mp b1 j u⟩
  unfold Cubre at a1
  push Not at a1
  obtain ⟨y,g1,g2⟩ := a1
  exact ⟨q,t,y,g1,fun v1=>g2 (m.2 y v1),g2⟩

end CodexBUnCambioAisladoEnCualquierLista
#print axioms CodexBUnCambioAisladoEnCualquierLista.rectangulo
#print axioms CodexBUnCambioAisladoEnCualquierLista.vacio
#print axioms CodexBUnCambioAisladoEnCualquierLista.dentro
#print axioms CodexBUnCambioAisladoEnCualquierLista.fuera
