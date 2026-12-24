import CodexBTodoConjuntoFinitoCoincideBajoCadaPrefijo

/- Codex B · R568. Un conjunto no vacío cualquiera basta si su aceptación conjunta se conserva al avanzar un bit. -/
namespace CodexBUnaListaFinitaYUnaSolaImplicacion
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


variable {S : Finset ℕ}

def Dentro (r N p : ℕ) := ∃ d≥N, Ventana r d p
def Cierra (a r N : ℕ) (S : Finset ℕ) :=
  ∀ p, Dentro r N p → Cubre a S p → Cubre a (ambas S) p

theorem inferior (t : Dentro r N p) (v : 0<r) : 0<p := by
  obtain ⟨_,_,q,_⟩ := t
  exact lt_of_lt_of_le (by positivity) q

theorem hijo (t : Dentro r N p) (h : b<2) : Dentro r N (2*p+b) := by
  obtain ⟨d,l,q,w⟩ := t
  refine ⟨d+1,by omega,?_⟩
  unfold Ventana
  rw [pow_succ',mul_assoc,mul_assoc]
  omega

theorem padre (t : Ventana p (k+1) x) :
    ∃ y, Ventana p k y ∧ ∃ b<2, x=2*y+b := by
  unfold Ventana at t
  rw [pow_succ',mul_assoc,mul_assoc] at t
  exact ⟨x/2,by unfold Ventana;omega,x%2,by omega,by omega⟩

theorem propaga (h : Valido S) (g : Cierra a r N S)
    (t : Dentro r N p) (q : Cubre a S p) (v : Ventana p k x) :
    Dentro r N x ∧ Cubre a S x := by
  induction k generalizing x with
  | zero =>
    simp only [Ventana,pow_zero,one_mul] at v
    have e : x=p := by omega
    rw [e]
    exact ⟨t,q⟩
  | succ k ih =>
    obtain ⟨y,l,b,w,rfl⟩ := padre v
    obtain ⟨o,c⟩ := ih l
    exact ⟨hijo o w,(dos_ramas h a y).mp (g y o c) b w⟩

theorem criterio (h : Valido S) (e : S.Nonempty) (l : 0<a) (v : 0<r) (N : ℕ) :
    Collatz ↔ Cierra a r N S := by
  refine ⟨fun g p t _=>todos g l (inferior t v) _,?_⟩
  intro g
  by_contra f
  obtain ⟨d,u,p,b,q⟩ := semilla h l v N
  have t : Dentro r N p := ⟨d,u,b⟩
  obtain ⟨H,z⟩ := falla f e l (inferior t v)
  obtain ⟨x,i,y⟩ := z H le_rfl
  exact y (propaga h g t q i).2

theorem grieta (f : ¬Collatz) (h : Valido S) (e : S.Nonempty) (l : 0<a) (v : 0<r) (N : ℕ) :
    ∃ p, Dentro r N p ∧ Cubre a S p ∧ ∃ y∈ambas S, y∉S ∧ ¬Acepta a y p := by
  have g := mt (criterio h e l v N).mpr f
  unfold Cierra Cubre at g
  push Not at g
  obtain ⟨p,t,c,y,hb,q⟩ := g
  exact ⟨p,t,c,y,hb,fun m=>q (c y m),q⟩

end CodexBUnaListaFinitaYUnaSolaImplicacion
#print axioms CodexBUnaListaFinitaYUnaSolaImplicacion.inferior
#print axioms CodexBUnaListaFinitaYUnaSolaImplicacion.hijo
#print axioms CodexBUnaListaFinitaYUnaSolaImplicacion.padre
#print axioms CodexBUnaListaFinitaYUnaSolaImplicacion.propaga
#print axioms CodexBUnaListaFinitaYUnaSolaImplicacion.criterio
#print axioms CodexBUnaListaFinitaYUnaSolaImplicacion.grieta
