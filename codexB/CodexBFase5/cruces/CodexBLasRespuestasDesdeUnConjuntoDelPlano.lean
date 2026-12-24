import CodexBPonerCualquierPrefijoSobreElPlano

/- Codex B · R566. Leer los bits de derecha a izquierda actualiza las preguntas sobre una lista finita de destinos. -/
namespace CodexBLasRespuestasDesdeUnConjuntoDelPlano
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBElMenorYLasDosCabeceras (llegada avanza paso_uno duplica)
open CodexBTodoViajeroTocaLaUltimaTerceraParte (cabecera punto frente pertenece en_frente contiene sube)
open CodexBElDestinoAltoRecuerdaAlBajo (nivel escala bajo escribe limite base)
open CodexBLosPisosDelFrenteTernario (piso tabla forma altura pertenece_tabla tamano)
open CodexBElFrenteAgotaLosPisos (sitio piso_de ubica_punto aparece)
open CodexBDosMandosParaElFrente (boton gira sube_piso paso_frente ambas)
open CodexBReglasDeLaVueltaYElAscenso (mismo arriba)
open CodexBCadaCandidataTieneOrigenUnico (centro normal pertenece_centro mismo_centro)
open CodexBElPrecioDeLaDireccionEnElFrente (precio fecha completa)
open CodexBLasTresCopiasYElCambioDeBit (copia triple seleccion)
open CodexBTrazo (Trazo junta)
open CodexBPonerCualquierPrefijoSobreElPlano (coloca normaliza cero dos uno positivo lee pasa)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Punto (x : ℕ) := x∈piso (nivel x)
def Valido (S : Finset ℕ) := ∀ x∈S, Punto x
def Acepta (a x p : ℕ) := Identicos a (coloca x p)
def Cubre (a : ℕ) (S : Finset ℕ) (p : ℕ) := ∀ x∈S, Acepta a x p
def ambas (S : Finset ℕ) := S.image gira ∪ S.image sube_piso

variable {S U : Finset ℕ}

theorem valido (q : x∈piso w) : Punto x := by rw [Punto,altura q];exact q

theorem raiz (a p : ℕ) : Acepta a 2 p ↔ Identicos a p := by rw [Acepta,cero]

theorem traslada (a x d : ℕ) : Identicos a x ↔ Identicos a (iterar d x) := by
  have h := QuinceMenos.adelante d x
  exact ⟨fun r=>identicos_trans r h,fun r=>identicos_trans r (identicos_symm h)⟩

theorem rama (q : Punto x) (v : b<2) (a p : ℕ) :
    Acepta a x (2*p+b) ↔ Acepta a (boton b x) p := by
  have e := traslada a (coloca x (2*p+b)) 1
  rw [iterar,iterar,pasa q v] at e
  exact e

theorem lector (u : i<2^d) (a p : ℕ) :
    Identicos a (2^d*p+i) ↔ Acepta a (punto d i) p := by
  rw [traslada a _ d,(lee u p).1]
  rfl

theorem frente_entero (a p d : ℕ) :
    Cubre a (frente d) p ↔ ∀ i<2^d, Identicos a (2^d*p+i) := by
  constructor
  · intro g i u
    exact (lector u a p).mpr (g _ (pertenece u))
  · intro g x h
    obtain ⟨i,v,rfl⟩ := en_frente.mp h
    exact (lector v a p).mp (g _ v)

theorem monotona (h : U⊆S) (g : Cubre a S p) : Cubre a U p := fun _ t=>g _ (h t)

theorem miembros : y∈ambas S ↔ ∃ x∈S, ∃ b<2, boton b x=y := by
  rw [ambas,mem_union,mem_image,mem_image]
  constructor
  · rintro (⟨x,q,rfl⟩|⟨x,q,rfl⟩)
    · exact ⟨x,q,x%2,by omega,by rw [seleccion _ (by omega : x%2<2),ite_eq_left rfl]⟩
    exact ⟨x,q,1-x%2,by omega,by rw [seleccion _ (by omega : 1-x%2<2),
      ite_eq_right (by omega : x%2≠1-x%2)]⟩
  · rintro ⟨x,q,b,v,rfl⟩
    rw [seleccion _ v]
    split
    · exact Or.inl ⟨x,q,rfl⟩
    exact Or.inr ⟨x,q,rfl⟩

theorem dos_ramas (h : Valido S) (a p : ℕ) :
    Cubre a (ambas S) p ↔ ∀ b<2, Cubre a S (2*p+b) := by
  constructor
  · intro g b v x q
    exact (rama (h x q) v a p).mpr (g _ (miembros.mpr ⟨x,q,b,v,rfl⟩))
  intro g y e
  obtain ⟨x,q,b,v,rfl⟩ := miembros.mp e
  exact (rama (h x q) v a p).mp (g b v x q)

end CodexBLasRespuestasDesdeUnConjuntoDelPlano
#print axioms CodexBLasRespuestasDesdeUnConjuntoDelPlano.valido
#print axioms CodexBLasRespuestasDesdeUnConjuntoDelPlano.raiz
#print axioms CodexBLasRespuestasDesdeUnConjuntoDelPlano.traslada
#print axioms CodexBLasRespuestasDesdeUnConjuntoDelPlano.rama
#print axioms CodexBLasRespuestasDesdeUnConjuntoDelPlano.lector
#print axioms CodexBLasRespuestasDesdeUnConjuntoDelPlano.frente_entero
#print axioms CodexBLasRespuestasDesdeUnConjuntoDelPlano.monotona
#print axioms CodexBLasRespuestasDesdeUnConjuntoDelPlano.miembros
#print axioms CodexBLasRespuestasDesdeUnConjuntoDelPlano.dos_ramas
