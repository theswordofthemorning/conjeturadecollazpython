import CodexBNingunaExcepcionEnLasPotenciasDeCuatro

/- Codex B · R536. Frente de la última tercera parte. Todo positivo menor que tres veces dos elevado a d alcanza en a lo sumo d+1 pasos uno de sus destinos a fecha d. Se usa sólo la dinámica de T. -/
namespace CodexBTodoViajeroTocaLaUltimaTerceraParte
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def cabecera (d i : ℕ) := 2*2^d+i
def punto (d i : ℕ) := iterar d (cabecera d i)
def frente (d : ℕ) := (range (2^d)).image (punto d)

theorem pertenece (h : i<2^d) : punto d i∈frente d :=
  mem_image.mpr ⟨i,mem_range.mpr h,rfl⟩

theorem en_frente : y∈frente d ↔ ∃ i<2^d, punto d i=y := by
  simp only [frente,mem_image,mem_range]

theorem extremo (l : 2*2^d≤n) (h : n<3*2^d) : iterar d n∈frente d := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  exact pertenece (show i<2^d by omega)

theorem cero (d : ℕ) : punto d 0=2 := by
  unfold punto cabecera
  rw [add_zero,mul_comm,CodexBCopiasEnProgresion.quita]

theorem contiene (d : ℕ) : 2∈frente d :=
  (en_frente).mpr ⟨0,by positivity,cero d⟩

theorem un_bit (d i : ℕ) : punto (d+1) (2*i)=punto d i := by
  unfold punto cabecera
  rw [show d+1=1+d by omega,show 2*2^(1+d)+2*i=2^1*(2*2^d+i) by ring,
    sumar,CodexBCopiasEnProgresion.quita]

theorem crece (d : ℕ) : frente d⊆frente (d+1) := by
  intro y t
  obtain ⟨i,v,rfl⟩ := en_frente.mp t
  exact en_frente.mpr ⟨2*i,by rw [pow_succ];omega,un_bit d i⟩

theorem sube (l : d≤k) : frente d⊆frente k := by
  induction k, l using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih => exact ih.trans (crece k)

theorem cubre (u : 0<n) (h : n<3*2^d) : ∃ j≤d+1, iterar j n∈frente d := by
  induction d generalizing n with
  | zero =>
    rw [pow_zero] at h
    interval_cases n
    · exact ⟨1,by decide,by rw [show iterar 1 1=2 by decide +kernel];exact contiene _⟩
    exact ⟨0,by decide,by rw [iterar];exact contiene _⟩
  | succ d ih =>
    by_cases v : n<3*2^d
    · obtain ⟨j,t,r⟩ := ih u v
      exact ⟨j,by omega,crece d r⟩
    by_cases e : 2*2^(d+1)≤n
    · exact ⟨d+1,by omega,extremo e h⟩
    rw [pow_succ] at e
    by_cases f : n%2=0
    · have c : iterar 1 n=n/2 := by rw [iterar,iterar,T,ite_eq_left f]
      obtain ⟨j,t,r⟩ := ih (by omega : 0<n/2) (by omega)
      exact ⟨1+j,by omega,by rw [sumar,c];exact crece d r⟩
    have c : iterar 1 n=(3*n+1)/2 := by rw [iterar,iterar,T,ite_eq_right f]
    refine ⟨1+(d+1),by omega,?_⟩
    rw [sumar,c]
    exact extremo (by rw [pow_succ];omega) (by rw [pow_succ];omega)

end CodexBTodoViajeroTocaLaUltimaTerceraParte
#print axioms CodexBTodoViajeroTocaLaUltimaTerceraParte.pertenece
#print axioms CodexBTodoViajeroTocaLaUltimaTerceraParte.en_frente
#print axioms CodexBTodoViajeroTocaLaUltimaTerceraParte.extremo
#print axioms CodexBTodoViajeroTocaLaUltimaTerceraParte.cero
#print axioms CodexBTodoViajeroTocaLaUltimaTerceraParte.contiene
#print axioms CodexBTodoViajeroTocaLaUltimaTerceraParte.un_bit
#print axioms CodexBTodoViajeroTocaLaUltimaTerceraParte.crece
#print axioms CodexBTodoViajeroTocaLaUltimaTerceraParte.sube
#print axioms CodexBTodoViajeroTocaLaUltimaTerceraParte.cubre
