/- Un regreso que nunca rebasa la marca permite activar una sola
   altura para conectar el origen y el punto de regreso. -/
import MarcaAcotada
import AntesDelEvento
namespace TramoAcotado
open Salidas TechoTerminal PrimeraMarca MinimosTecho EsperaMarcas
open MarcaAcotada ConexionMarca
variable {M X Y k a m v j i L : Nat}

theorem siguiente (u : Evento M m a) : Limpio (24*a+17) (T m) := by
  intro b t
  have d := formas.mp u
  have e := formas.mp t
  unfold T at e
  split at e <;> omega

theorem limpio (p : Acotada M X Y k a) (q : Fecha M m a v)
    (u : i≤v+2+k) : Limpio (24*a+17) (iterar i m) := by
  by_cases t : i<v
  · exact fun b h => q.2 _ t b ⟨by have := h.1; have := q.1.1; omega,h.2⟩
  by_cases b : i=v
  · subst i
    intro d h
    have g := q.1.2
    have := h.2
    have := h.1
    omega
  by_cases b : i=v+1
  · subst i
    rw [sumar]
    exact siguiente q.1
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : v+2≤i)
  have z : iterar (v+2) m=27*a+20 := by rw [sumar]; exact q.1.2
  rw [sumar,z]
  have r : iterar l (27*a+20)≤27*a+20 := by
    cases l with
    | zero => exact Nat.le_refl _
    | succ l => exact Nat.le_of_lt (p.2.2.2 _ (by omega) (by omega))
  intro d h
  have := formas.mp h
  omega

theorem pico (b : m≤L) (g : ∀ i, i≤j → Limpio L (iterar i m))
    (t : iterar j m≤L) (u : i≤j) : 2*(iterar i m+1)≤9*(L+1) := by
  generalize h : j-i=d
  induction d generalizing i with
  | zero => rw [show i=j by omega]; omega
  | succ d paso =>
    have ih := paso (i:=i+1) (by omega) (by omega)
    by_cases e : iterar i m%2=0
    · exact (PicoOrdinario.parHasta b g i (by omega) e).1
    rw [sumar i 1] at ih
    change 2*(T (iterar i m)+1)≤9*(L+1) at ih
    unfold T at ih
    rw [if_neg e] at ih
    omega

theorem ruta (p : Acotada M X Y k a) (q : Fecha M m a v)
    (g : Minimo M m) (u : j≤v+2+k) (t : iterar j m<m) :
    Red (24*a+17) m (iterar j m) ∧
    (∀ i, i≤j → iterar i m<72*M) ∧ v<j ∧ 2*M<iterar v m := by
  have b := g.2.1
  have d := g.1
  have y := q.1.1
  have z := p.2.2.1
  have x := p.2.1
  have c (i : Nat) (l : i≤j) := limpio p q (by omega : i≤v+2+k)
  refine ⟨?_,?_,?_,?_⟩
  · apply (conexion (by omega) (by omega) (TerminalesHuella.positivo
      (by omega : 0<m) _) (by omega)).mpr
    exact ⟨⟨j,0,rfl⟩,AntesDelEvento.desplazar (fun i l => c i (by omega))⟩
  · intro i l
    have := pico (by omega : m≤24*a+17) c (by omega) l
    omega
  · exact Nat.lt_of_not_ge (fun e => Nat.not_le.mpr t
      (AntesDelEvento.previo g (fun i l => q.2 i (by omega))))
  have := formas.mp q.1
  omega

end TramoAcotado
#print axioms TramoAcotado.siguiente
#print axioms TramoAcotado.limpio
#print axioms TramoAcotado.pico
#print axioms TramoAcotado.ruta
