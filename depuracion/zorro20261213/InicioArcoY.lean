/- Quitar los dos pasos pares de la entrada de un arco sin cambiar
   el conjunto de hojas iniciales. -/
import GiroY
import EtiquetasRegreso
namespace InicioArcoY
open GiroY TerminalesHuella FechasTerminales VecinasPrefijo
open FuenteTerminal RelojFuente HojasFuente Salidas IndiceTerminal

variable {n m a e c t v s : Nat}

theorem par (g : a%2=0) (p : a%3≠2) : Hoja a t ↔ Hoja (a/2) t := by
  have h : Baja a (a/2) := Or.inl ⟨g,rfl⟩
  refine ⟨fun x => ?_,FechasTerminales.paso h⟩
  obtain ⟨r,f,w⟩ := abrir h x
  unfold Baja at f
  rwa [show a/2=r by omega]

theorem cuatro (g : a%9=5) : Hoja (4*a) t ↔ Hoja a t := by
  have h : Baja (4*a) (2*a) := Or.inl ⟨by omega,by omega⟩
  have u : Hoja (2*a) t ↔ Hoja a t := by
    rw [par (by omega) (by omega),show 2*a/2=a by omega]
  refine ⟨fun x => ?_,fun x => FechasTerminales.paso h (u.mpr x)⟩
  obtain ⟨r,f,w⟩ := abrir h x
  unfold Baja at f
  by_cases z : r=2*a
  · exact u.mp (z ▸ w)
  have fr : 3*r+1=8*a := by omega
  clear f
  have k : Baja r (2*a) := Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  obtain ⟨b,o,p⟩ := abrir k w
  unfold Baja at o
  by_cases l : b=2*a
  · exact u.mp (l ▸ p)
  have bo : b=r/2 := by omega
  clear o
  have y : Baja a (b/2) := Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
  exact FechasTerminales.paso y ((par (by omega) (by omega)).mp p)

theorem preparar (g : Giro e c n m) :
    ∃ a, a%9=5 ∧ 81*n+20=4*a ∧ Entrada a (3*m) (e+1) := by
  obtain ⟨u,v,q,w⟩ := g
  have z := q.1
  have o := GiroY.impar q
  let a := (81*n+20)/4
  let b := 2^(e+2)*(3*v)-1
  have f : b+1=2^(e+1)*(2*(3*v)) := by
    unfold b
    rw [show 2^(e+2)=2*2^(e+1) from Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm]
    have := Nat.mul_pos (Nat.two_pow_pos (e+1)) (show 0<2*(3*v) by omega)
    omega
  rw [show e+4+c=2+(e+2)+c by omega,Nat.pow_add _ _ c,Nat.pow_add _ 2,
    Nat.mul_assoc,Nat.mul_assoc] at w
  refine ⟨a,by unfold a;omega,by unfold a;omega,b,3*v,?_,f,by omega,?_⟩
  · unfold a
    rw [Nat.mul_left_comm (2^(e+1)) 2,Nat.mul_left_comm (2^(e+1)) 3] at f
    rw [show 2^(e+2)=2*2^(e+1) from Nat.pow_succ',Nat.mul_assoc] at w
    rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
    · simp at w
      omega
    rw [Nat.mul_left_comm (2^(e+1))] at w
    omega
  rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (3^e),← z]
  omega

theorem inicial (g : Giro e c n m) (p : Fuente (3*m) s) :
    Hoja (81*n+20) t ↔ t=s := by
  obtain ⟨a,h,q,r⟩ := preparar g
  rw [q,cuatro h]
  obtain ⟨l,u⟩ := hay (show 0<a by omega)
  exact ⟨primera p r,fun y => by rw [y,← primera p r u];exact u⟩

end InicioArcoY
#print axioms InicioArcoY.inicial
