/- Dicotomía exacta para la clase y_k con k igual a tres módulo ocho. -/
import AntecedenteOmitido
namespace RetornoTres
open TerminalesHuella RelojFuente IndiceTerminal BiyeccionRetorno
open InduccionImpares AntecedenteOmitido FuenteTerminal

variable {k d s m n : Nat}

theorem retorno (g : k%8=3) : ∃ m, Vuelta (9*k+2) (9*m+2) := by
  obtain ⟨n,s,q,p⟩ := destino (l:=9*k+2) (by unfold Clases;omega)
  obtain ⟨d,r⟩ := reloj p
  have e : n%3=0 := by
    obtain ⟨u,x,o,y⟩ := r
    have z := q.2.2
    cases d with
    | zero => omega
    | succ j =>
      rw [Nat.pow_add 3 j 3,Nat.mul_comm (3^j),Nat.mul_assoc] at y
      omega
  refine ⟨n/3,BiyeccionRetorno.derecha.mpr ?_⟩
  rw [show 3*(n/3)=n by omega]
  exact ⟨s,q,p⟩

theorem salto (g : k%8=3) (q : Indice s (9*k+2)) (r : Reloj s (3*m) d) :
    (d=1 ∧ 32*m+1=27*k ∧ k%32=19 ∧ m<k) ∨
    (2≤d ∧ 81*k+5≤64*m ∧ k<m) := by
  obtain ⟨j,u,a,e,_,z⟩ := inversa q r
  have b := q.2.2
  cases j with
  | zero => left;omega
  | succ j =>
    right
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    rw [Nat.pow_add 2 j 4,Nat.mul_comm (2^j),Nat.mul_assoc] at z
    have := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : 2≤3) j)
    omega

theorem estrecho (t : Nat) : Vuelta (9*(32*t+19)+2) (9*(27*t+16)+2) := by
  refine ⟨by omega,5,RetornoElegido.primero (r:=3) ?_⟩
  exact ⟨3*(108*t+65),by omega,by omega,by omega⟩

theorem caracteriza (g : k%8=3) (p : Vuelta (9*k+2) (9*m+2)) :
    m<k ↔ k%32=19 := by
  obtain ⟨s,q,f⟩ := BiyeccionRetorno.derecha.mp p
  obtain ⟨d,r⟩ := reloj f
  have := salto g q r
  constructor
  · omega
  intro u
  have e := estrecho (k/32)
  rw [show 32*(k/32)+19=k by omega] at e
  have y := BiyeccionRetorno.unico p e
  omega

theorem perdido {h H : Nat} (g : k%8=3) (u : k<2^(h+1)) (b : TechoFuente.maximo h≤H)
    (p : Vuelta (9*k+2) (9*m+2)) (w : m<k)
    (a : ¬Menor (2*k+1) (2^(h+1)) H) :
    ApoyoOmitido.Perdido (2*k+1) m (2^(h+1)) H := by
  obtain ⟨s,q,f⟩ := BiyeccionRetorno.derecha.mp p
  obtain ⟨d,r⟩ := reloj f
  have c : codigo (9*k+2)=2*k+1 := by unfold codigo;split <;> omega
  have e : codigo (9*k+2)/2<2^(h+1) := by omega
  have y := cruce q r e (by omega) (Nat.le_trans (TechoFuente.techo q r e) b)
  rw [c] at y
  exact ⟨by omega,by omega,a,y⟩

#print axioms retorno
#print axioms salto
#print axioms estrecho
#print axioms caracteriza
#print axioms perdido
end RetornoTres
