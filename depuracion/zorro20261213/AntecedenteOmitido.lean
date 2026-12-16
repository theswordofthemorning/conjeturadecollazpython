/- El primer retorno a y_m da un cruce ya en la fecha de la fuente.
   Un apoyo perdido tiene valoración ternaria acotada. -/
import ApoyoOmitido
namespace AntecedenteOmitido
open Salidas VecinasPrefijo TerminalesHuella RedHuellas IndiceTerminal
open InduccionImpares FuenteTerminal RelojFuente TechoFuente BiyeccionRetorno ApoyoOmitido

variable {s l m d v L H h : Nat}

theorem cruce (q : Indice s l) (p : Reloj s (3*m) d) (a : codigo l/2<L)
    (b : m<L) (u : d≤H) : Red L H (origen (codigo l)) (81*m+20) := by
  obtain ⟨i,y,r⟩ := (exacto q p).mpr u
  obtain ⟨t,z⟩ := hay (a:=18*(3*m)+13) (by omega)
  have g : Baja (81*m+20) (18*(3*m)+13) := Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
  have w : RaicesGrafo.Lado (codigo l/2) (9*l+2) := by
    unfold codigo
    split
    · exact Or.inr (by omega)
    exact Or.inl (by omega)
  rw [InduccionImpares.valor]
  exact .unir (.hoja a w ⟨i,y,unir r (unir (uno (ramaD _)) z.1),z.2⟩)
    (.vuelta (.hoja b (Or.inr rfl) ⟨0,Nat.zero_le _,FechasTerminales.paso g z⟩))

theorem orden (r : Perdido v m (2^(h+1)) H) (b : maximo h≤H) (p : Par l (3*m)) :
    v≤codigo l := by
  have e := (clasificacion _).mpr (show ∃ j, (j=0 ∨ Clases j) ∧ codigo j=codigo l from
    ⟨l,Or.inr (entrada p),rfl⟩)
  by_cases a : v≤codigo l
  · exact a
  obtain ⟨g,u,w,y⟩ := r
  obtain ⟨s,q,t⟩ := p
  obtain ⟨d,f⟩ := reloj t
  have z : codigo l/2<2^(h+1) := by omega
  have x := cruce q f z (by omega) (Nat.le_trans (techo q f z) b)
  exact False.elim (w ⟨_,by omega,e,y.unir x.vuelta⟩)

theorem inversa (q : Indice s l) (p : Reloj s (3*m) d) :
    ∃ j u, d=j+1 ∧ 4*m+1=3^j*u ∧ u%3≠0 ∧ s+1=2^(j+3)*u := by
  obtain ⟨u,x,_,f⟩ := p
  have a := q.2.2
  have t : u%3≠0 := by
    intro w
    rw [show u=3*(u/3) by omega,Nat.mul_left_comm] at x
    omega
  cases d with
  | zero => omega
  | succ j =>
    rw [Nat.pow_add 3 j 3,Nat.mul_comm (3^j),Nat.mul_assoc] at f
    exact ⟨j,u,rfl,by omega,t,x⟩

theorem limite (r : Perdido v m (2^(h+1)) H) (b : maximo h≤H) :
    (4*m+1)%729≠0 := by
  obtain ⟨l,p⟩ := BiyeccionRetorno.origen (3*m)
  have a := orden r b p
  have g := r.2.1
  obtain ⟨s,q,t⟩ := p
  obtain ⟨d,f⟩ := reloj t
  obtain ⟨j,u,_,e,o,z⟩ := inversa q f
  have x : 3*m+4≤s+1 := by
    have := q.2.2
    unfold codigo at a
    split at a <;> omega
  by_cases w : 6≤j
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le w
    rw [show 6+i+3=9+i by omega,Nat.pow_add,Nat.mul_assoc] at z
    rw [Nat.pow_add,Nat.mul_assoc] at e
    have := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : 2≤3) i)
    omega
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> omega

#print axioms cruce
#print axioms orden
#print axioms inversa
#print axioms limite
end AntecedenteOmitido
