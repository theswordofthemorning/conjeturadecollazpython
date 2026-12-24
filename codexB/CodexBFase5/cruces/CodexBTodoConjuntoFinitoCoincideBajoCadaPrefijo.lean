import CodexBLasRespuestasDesdeUnConjuntoDelPlano

/- Codex B · R567. Toda lista finita del plano acepta a la vez cualquier clase en bloques de prefijos tan largos como se quiera. -/
namespace CodexBTodoConjuntoFinitoCoincideBajoCadaPrefijo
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


variable {S : Finset ℕ}

theorem incluye (h : Valido S) : ∃ d, S⊆frente d := by
  refine ⟨S.sup (fun x=>precio (nivel x) x),?_⟩
  intro x q
  exact sube (le_sup (f:=fun x=>precio (nivel x) x) q) (fecha (h x q))

theorem muchos (h : Valido S) (l : 0<a) (v : 0<r) (L : ℕ) :
    ∃ H, ∀ d≥H, ∃ p, Ventana r d p ∧ Ventana r d (p+L) ∧
      ∀ i≤L, Cubre a S (p+i) := by
  obtain ⟨k,q⟩ := incluye h
  obtain ⟨H,t⟩ := CodexBLasDosDireccionesDelLimite.muchas l (by decide : 0<1) v 0 L k
  refine ⟨H,fun d g=>?_⟩
  obtain ⟨p,b,c,f⟩ := t d g
  refine ⟨p,b,c,fun i u=>monotona q ((frente_entero a (p+i) k).mpr ?_)⟩
  intro j z
  simpa only [color,linea,one_mul,zero_add] using f i u k le_rfl j z

theorem semilla (h : Valido S) (l : 0<a) (v : 0<r) (N : ℕ) :
    ∃ d≥N, ∃ p, Ventana r d p ∧ Cubre a S p := by
  obtain ⟨H,t⟩ := muchos h l v 0
  obtain ⟨p,b,_,f⟩ := t (max H N) (by omega)
  exact ⟨max H N,by omega,p,b,f 0 le_rfl⟩

theorem falla (g : ¬Collatz) (e : S.Nonempty) (l : 0<a) (v : 0<r) :
    ∃ H, ∀ d≥H, ∃ p, Ventana r d p ∧ ¬Cubre a S p := by
  obtain ⟨x,q⟩ := e
  obtain ⟨H,t⟩ := CodexBNingunPrefijoDecideLaClase.mezcla g l
    (by unfold escala;positivity : 0<escala x) v (x%escala x)
  refine ⟨H,fun d b=>?_⟩
  obtain ⟨_,j,_,p,_,f⟩ := t d b
  refine ⟨j,p,fun c=>f ?_⟩
  unfold color linea
  rw [add_comm,mul_comm]
  exact c x q

theorem todos (g : Collatz) (l : 0<a) (v : 0<p) (S : Finset ℕ) : Cubre a S p := by
  intro x _
  exact identicos_trans ((llega_a_1_iff a).mp (g a l))
    (identicos_symm ((llega_a_1_iff _).mp (g _ (positivo x v))))

end CodexBTodoConjuntoFinitoCoincideBajoCadaPrefijo
#print axioms CodexBTodoConjuntoFinitoCoincideBajoCadaPrefijo.incluye
#print axioms CodexBTodoConjuntoFinitoCoincideBajoCadaPrefijo.muchos
#print axioms CodexBTodoConjuntoFinitoCoincideBajoCadaPrefijo.semilla
#print axioms CodexBTodoConjuntoFinitoCoincideBajoCadaPrefijo.falla
#print axioms CodexBTodoConjuntoFinitoCoincideBajoCadaPrefijo.todos
