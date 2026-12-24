import CodexBUnaListaFinitaYUnaSolaImplicacion

/- Codex B · R569. Cada lista admite una frontera donde todos están fuera de la clase elegida y al menos un sucesor entra. -/
namespace CodexBLaPrimeraEntradaDesdeFueraDeUnaClase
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


variable {S : Finset ℕ}

def Fuera (a : ℕ) (S : Finset ℕ) (p : ℕ) := ∀ x∈S, ¬Acepta a x p

theorem inicio (f : ¬Collatz) (h : Valido S) (a : ℕ) (v : 0<r) (N : ℕ) :
    ∃ p, Dentro r N p ∧ Fuera a S p := by
  obtain ⟨y,l,t⟩ := CodexBNingunPrefijoDecideLaClase.distinta f a
  obtain ⟨d,w,p,u,q⟩ := semilla h l v N
  exact ⟨p,⟨d,w,u⟩,fun x e g=>t (identicos_trans g (identicos_symm (q x e)))⟩

theorem avanza (h : Valido S) (a p : ℕ) (t : Fuera a (ambas S) p) (v : b<2) :
    Fuera a S (2*p+b) := by
  intro x q g
  exact t _ (miembros.mpr ⟨x,q,b,v,rfl⟩) ((rama (h x q) v a p).mp g)

theorem propaga (h : Valido S)
    (g : ∀ i, Dentro r N i → Fuera a S i → Fuera a (ambas S) i)
    (t : Dentro r N p) (q : Fuera a S p) (v : Ventana p k x) :
    Dentro r N x ∧ Fuera a S x := by
  induction k generalizing x with
  | zero =>
    simp only [Ventana,pow_zero,one_mul] at v
    rw [show x=p by omega]
    exact ⟨t,q⟩
  | succ k ih =>
    obtain ⟨y,l,b,w,rfl⟩ := padre v
    obtain ⟨o,c⟩ := ih l
    exact ⟨hijo o w,avanza h a y (g y o c) w⟩

theorem aparece_clase (f : ¬Collatz) (h : Valido S) (e : S.Nonempty)
    (l : 0<a) (v : 0<r) (N : ℕ) :
    ∃ p, Dentro r N p ∧ Fuera a S p ∧ ∃ y∈ambas S, y∉S ∧ Acepta a y p := by
  by_contra! no
  have g : ∀ i, Dentro r N i → Fuera a S i → Fuera a (ambas S) i := by
    intro i t b y q
    by_cases z : y∈S
    · exact b y z
    exact no i t b y q z
  obtain ⟨p,j,u⟩ := inicio f h a v N
  obtain ⟨d,_,x,k,c⟩ := semilla h l (inferior j v) 0
  obtain ⟨y,z⟩ := e
  exact (propaga h g j u k).2 y z (c y z)

end CodexBLaPrimeraEntradaDesdeFueraDeUnaClase
#print axioms CodexBLaPrimeraEntradaDesdeFueraDeUnaClase.inicio
#print axioms CodexBLaPrimeraEntradaDesdeFueraDeUnaClase.avanza
#print axioms CodexBLaPrimeraEntradaDesdeFueraDeUnaClase.propaga
#print axioms CodexBLaPrimeraEntradaDesdeFueraDeUnaClase.aparece_clase
