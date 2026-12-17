/- Una sola búsqueda inversa completa permite reconstruir las
   conexiones a todos los techos inferiores dentro de la componente. -/
import CorteCircuito
namespace ComponenteLocal
open Salidas PrimeraMarca EsperaMarcas CorteInverso TechoTerminal
open MinimosTecho PersistenciaTecho
variable {x y n M H h i k r v : Nat}

def Lista (M n h x : Nat) :=
  0<x ∧ x≤M ∧ ∃ i, i<h ∧ Fecha M x n i

def Etiqueta (H h x k : Nat) := ∃ j, j<h ∧ Fecha H x k j

theorem bajar (p : Lista M n h x) (g : H≤M) : ∃ k, Etiqueta H h x k := by
  obtain ⟨_,_,i,t,e⟩ := p
  have w : ∃ k, Evento H (iterar i x) k := ⟨n,by have := e.1.1; omega,e.1.2⟩
  obtain ⟨j,⟨k,u⟩,a⟩ := OctavaDoble.primero (P:=fun l => ∃ k, Evento H (iterar l x) k) w
  have v : j≤i := Nat.le_of_not_lt fun d => a _ d w
  exact ⟨k,j,by omega,u,fun l b m z => a _ b ⟨m,z⟩⟩

theorem completa (p : Lista M n h x) (g : H≤M) (s : ¬Rastro M h n)
    (v : Red H x y) : Lista M n h y := by
  have b := limites (ampliar g v)
  obtain ⟨_,_,i,_,e⟩ := p
  have u : Primera M x n := ⟨i,e⟩
  exact ⟨b.2.2.1,b.2.2.2,(corta b.2.2.2 s).mp ((conserva (ampliar g v)).mp u)⟩

theorem conexion (p : Lista M n h x) (g : H≤M) (s : ¬Rastro M h n)
    (a : x≤H) (b : y≤H) :
    Red H x y ↔ Lista M n h y ∧ ∃ k, Etiqueta H h x k ∧ Etiqueta H h y k := by
  constructor
  · intro v
    have q := completa p g s v
    obtain ⟨k,i,t,u⟩ := bajar p g
    obtain ⟨l,j,d,w⟩ := bajar q g
    have e : k=l := DetectorTecho.unicoEvento ((conserva v).mp ⟨i,u⟩) ⟨j,w⟩
    exact ⟨q,k,⟨i,t,u⟩,j,d,by rwa [e]⟩
  rintro ⟨q,k,⟨i,_,u⟩,j,_,w⟩
  exact SaltoMinimo.misma (n:=k) ⟨i,u⟩ ⟨j,w⟩ p.1 a q.1 b

theorem racha (p : Lista M n h x) (g : x+1=2^r*v) : r<h := by
  obtain ⟨_,_,i,t,e⟩ := p
  apply Nat.lt_of_not_le
  intro w
  have u : x+1=2^i*(2^(r-i)*v) := by
    rw [← Nat.mul_assoc,← Nat.pow_add,show i+(r-i)=r by omega,g]
  have d := Triangulo.racha _ _ _ u
  obtain ⟨j,q⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r-i≠0)
  rw [q,Nat.pow_succ',Nat.mul_assoc 2,Nat.mul_left_comm (3^i) 2] at d
  have a := (formas.mp e.1).2
  omega

end ComponenteLocal
#print axioms ComponenteLocal.bajar
#print axioms ComponenteLocal.completa
#print axioms ComponenteLocal.conexion
#print axioms ComponenteLocal.racha
