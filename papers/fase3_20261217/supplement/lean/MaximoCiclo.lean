/- La marca es intrínseca. Es el máximo de los miembros del ciclo
   que son 20 módulo 27. -/
import CotaCiclo
namespace MaximoCiclo
open Salidas VecinasPrefijo TechoTerminal MinimosTecho CicloTecho PersistenciaTecho
open NacimientoTecho CierreTecho PicosTecho CotaCiclo
variable {x y d i j k n : Nat}

def Mayor (n : Nat) :=
  ∀ i k, iterar i (27*n+20)=27*k+20 → k≤n

theorem previo (h : Admite n x) (e : T (T x)=27*k+20) : k≤n := by
  have w : x=36*k+26 ∨ x=108*k+80 := by
    unfold T at e
    repeat' first | omega | split at e
  rcases w with g|g
  · rcases h with r|⟨l,v,t⟩
    · rcases r _ (par (by omega)) with b|b|⟨l,v,t⟩ <;> omega
    omega
  have := altura h
  omega

theorem vuelta (p : Ciclo x d) (j : Nat) : iterar (d+j) x=iterar j x := by
  rw [sumar,p.2.1]

theorem mayor (u : Cierre n) : Mayor n := by
  obtain ⟨d,p⟩ := retorno u
  intro i k h
  have g := p.1
  obtain ⟨l,b⟩ := Nat.exists_eq_add_of_le (by omega : 2≤d+(d+i))
  have t : iterar (d+(d+i)) (27*n+20)=27*k+20 := by rw [vuelta p,vuelta p,h]
  rw [b,Nat.add_comm 2 l,sumar l 2] at t
  exact previo (marca u l) t

theorem recobrar (p : Ciclo y d) (e : Copa.Junta x y) : ∃ i, iterar i x=y := by
  obtain ⟨i,j,r⟩ := e
  have t (a : Nat) : iterar (a*d) y=y := by
    induction a with
    | zero => rw [Nat.zero_mul]; rfl
    | succ a ih => rw [Nat.succ_mul,sumar,ih,p.2.1]
  obtain ⟨b,h⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right j p.1)
  have v := t j
  rw [h,sumar j,← r,← sumar] at v
  exact ⟨_,v⟩

theorem existeMarca (p : Ciclo x d) : ∃ n i, Cierre n ∧ iterar i x=27*n+20 := by
  obtain ⟨M,g⟩ := acota p
  obtain ⟨m,r,u⟩ := extra p g
  obtain ⟨n,_,c,h⟩ := indiceDe u
  obtain ⟨d,v⟩ := retorno c
  have w : Copa.Junta (18*n+13) (27*n+20) := ⟨1,0,paso n⟩
  obtain ⟨i,a⟩ := recobrar v (TresUnos.trans (reunion (.unir r h)) w)
  exact ⟨n,i,c,a⟩

theorem caracteriza (n : Nat) :
    Cierre n ↔ (∃ d, Ciclo (27*n+20) d) ∧ Mayor n := by
  constructor
  · exact fun u => ⟨retorno u,mayor u⟩
  rintro ⟨⟨d,p⟩,h⟩
  obtain ⟨k,i,c,e⟩ := existeMarca p
  have t := h i k e
  have w : Copa.Junta (27*k+20) (27*n+20) := ⟨0,i,e.symm⟩
  obtain ⟨j,a⟩ := recobrar p w
  have := mayor c j n a
  rwa [show n=k by omega]

theorem unica (u : Cierre n) (v : Cierre k) (e : Copa.Junta (27*n+20) (27*k+20)) : n=k := by
  obtain ⟨_,p⟩ := retorno u
  obtain ⟨_,q⟩ := retorno v
  obtain ⟨i,t⟩ := recobrar q e
  obtain ⟨j,r⟩ := recobrar p (show Copa.Junta (27*k+20) (27*n+20) from ⟨0,i,t.symm⟩)
  exact Nat.le_antisymm (mayor v _ _ r) (mayor u _ _ t)

end MaximoCiclo
#print axioms MaximoCiclo.previo
#print axioms MaximoCiclo.mayor
#print axioms MaximoCiclo.existeMarca
#print axioms MaximoCiclo.caracteriza
#print axioms MaximoCiclo.unica
