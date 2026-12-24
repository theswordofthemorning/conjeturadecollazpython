import CodexBTodoViajeroTocaLaUltimaTerceraParte

/- Codex B · R537. El frente a fecha d representa exactamente las clases de los positivos menores que tres veces dos elevado a d. La sustitución es válida para toda propiedad invariante por T. -/
namespace CodexBElFrenteConservaCadaClase
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBMenorContraejemplo (Menor)
open CodexBTodaClaseTieneUnaUveDelOcho (dobla)
open CodexBIdentidad (shortcut)
open CodexBElMenorYLasDosCabeceras (Banda menor llegada avanza paso_uno duplica anteriores grande impar banda indice)
open CodexBAgregarUnCeroTrasElPrimerUno (Falla Marca Primera Paso par doble agrega persiste impar_sufijo antes primero debajo)
open CodexBLaHuellaDelMenorEnLosPrefijos (baja alta unos marca)
open CodexBUnaSolaExcepcionEnElCorte (Cubierto Unos excepcion izquierda derecha finita inferior)
open CodexBNingunaExcepcionEnLasPotenciasDeCuatro (relevo)
open CodexBTodoViajeroTocaLaUltimaTerceraParte (cabecera punto frente pertenece en_frente extremo contiene crece sube cubre)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Conserva (P : ℕ → Prop) := ∀ x, P x ↔ P (T x)

theorem orbita {P : ℕ → Prop} (h : Conserva P) (d x : ℕ) : P x ↔ P (iterar d x) := by
  induction d with
  | zero => rw [iterar]
  | succ d ih => rw [paso];exact ih.trans (h _)

theorem testigo (g : y∈frente d) :
    ∃ x, 0<x ∧ x<3*2^d ∧ iterar d x=y := by
  obtain ⟨i,v,rfl⟩ := en_frente.mp g
  exact ⟨cabecera d i,by unfold cabecera;positivity,by unfold cabecera;omega,rfl⟩

theorem representa {P : ℕ → Prop} (h : Conserva P) (d : ℕ) :
    (∀ x, 0<x → x<3*2^d → P x) ↔ ∀ y∈frente d, P y := by
  constructor
  · intro t y v
    obtain ⟨x,p,l,rfl⟩ := testigo v
    exact (orbita h d x).mp (t x p l)
  intro t x p l
  obtain ⟨j,_,u⟩ := cubre p l
  exact (orbita h j x).mpr (t _ u)

theorem cubierto (d : ℕ) : Cubierto d ↔ ∀ y∈frente d, LlegaA1 y :=
  representa paso_uno d

theorem clase (n d : ℕ) :
    (∃ x, 0<x ∧ x<3*2^d ∧ Identicos n x) ↔ ∃ y∈frente d, Identicos n y := by
  constructor
  · rintro ⟨x,t,h,v⟩
    obtain ⟨j,_,u⟩ := cubre t h
    exact ⟨_,u,identicos_trans v (QuinceMenos.adelante j x)⟩
  rintro ⟨y,u,v⟩
  obtain ⟨x,t,h,rfl⟩ := testigo u
  exact ⟨x,t,h,identicos_trans v (identicos_symm (QuinceMenos.adelante d x))⟩

theorem total : Collatz ↔ ∀ d, ∀ y∈frente d, LlegaA1 y := by
  refine ⟨fun g d=>(cubierto d).mp (fun x t _=>g x t),?_⟩
  intro g n l
  exact (cubierto n).mpr (g n) n l (by have := Nat.lt_two_pow_self (n:=n);omega)

theorem suficientes : Collatz ↔ ∀ H, ∃ d≥H, ∀ y∈frente d, LlegaA1 y := by
  constructor
  · exact fun g H=>⟨H,le_rfl,total.mp g H⟩
  intro h
  apply total.mpr
  intro k y t
  obtain ⟨d,v,u⟩ := h k
  exact u y (sube v t)

end CodexBElFrenteConservaCadaClase
#print axioms CodexBElFrenteConservaCadaClase.orbita
#print axioms CodexBElFrenteConservaCadaClase.testigo
#print axioms CodexBElFrenteConservaCadaClase.representa
#print axioms CodexBElFrenteConservaCadaClase.cubierto
#print axioms CodexBElFrenteConservaCadaClase.clase
#print axioms CodexBElFrenteConservaCadaClase.total
#print axioms CodexBElFrenteConservaCadaClase.suficientes
