/- Quitar hasta dos pares de divisiones antes de la racha.
   Se incluyen ahora todos los índices no negativos. -/
import TramoGeneral
namespace RegresoTotal
open Salidas TramoGeneral RetornoElegido

def Inicio (l a p : Nat) := p≤2 ∧ a%3=2 ∧ 9*l+2=4^p*a
def Ficha (l j r b : Nat) := ∃ a p, Inicio l a p ∧ Bloque a j r b

variable {a l p j r b t i : Nat}

theorem salida (l : Nat) : ∃ a p, Inicio l a p ∧ (a%4≠0 ∨ a%9=8) := by
  by_cases v : (9*l+2)%4=0
  · by_cases w : (9*l+2)%16=0
    · exact ⟨(9*l+2)/16,2,⟨by omega,by omega,by omega⟩,by omega⟩
    exact ⟨(9*l+2)/4,1,⟨by omega,by omega,by omega⟩,by omega⟩
  exact ⟨9*l+2,0,⟨by omega,by omega,by omega⟩,Or.inl v⟩

theorem volver (g : a%3=2) : ∃ l p, Inicio l a p := by
  rcases (show a%9=2 ∨ a%9=5 ∨ a%9=8 by omega) with r|r|r
  · exact ⟨a/9,0,by omega,g,by omega⟩
  · exact ⟨4*a/9,1,by omega,g,by omega⟩
  exact ⟨16*a/9,2,by omega,g,by omega⟩

theorem una {k q : Nat} (u : Inicio l a p) (v : Inicio k a q) : l=k ∧ p=q := by
  obtain ⟨h,g,x⟩ := u
  obtain ⟨b,_,y⟩ := v
  rcases (show p=0 ∨ p=1 ∨ p=2 by omega) with rfl|rfl|rfl <;>
    rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;> omega

theorem previo (u : Inicio l a p) :
    iterar (2*p) (9*l+2)=a ∧ ∀ i, 0<i → i<2*p → iterar i (9*l+2)%9≠2 := by
  obtain ⟨h,g,x⟩ := u
  rcases (show p=0 ∨ p=1 ∨ p=2 by omega) with rfl|rfl|rfl
  · exact ⟨by change 9*l+2=_;omega,by intros;omega⟩
  · have y : T (9*l+2)=2*a := by unfold T;split <;> omega
    constructor
    · change T (T (9*l+2))=_
      rw [y];unfold T;split <;> omega
    intro i e f
    rw [show i=1 by omega]
    change T (9*l+2)%9≠2
    omega
  have y : T (9*l+2)=8*a := by unfold T;split <;> omega
  have z : T (8*a)=4*a := by unfold T;split <;> omega
  have w : T (4*a)=2*a := by unfold T;split <;> omega
  constructor
  · change T (T (T (T (9*l+2))))=_
    rw [y,z,w];unfold T;split <;> omega
  intro i e f
  rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl
  · change T (9*l+2)%9≠2;omega
  · change T (T (9*l+2))%9≠2
    rw [y,z];omega
  change T (T (T (9*l+2)))%9≠2
  rw [y,z,w];omega

theorem fecha (u : Inicio l a p) (v : Bloque a j r b) :
    Primero l j (2*p+(r+2)) := by
  obtain ⟨h,g⟩ := previo u
  obtain ⟨e,f⟩ := TramoGeneral.primero v
  refine ⟨by omega,by rw [sumar,h,e],?_⟩
  intro i k m
  by_cases w : i<2*p
  · exact g i k w
  by_cases z : i=2*p
  · rw [z,h]
    obtain ⟨t,y,x⟩ := u
    rcases (show p=1 ∨ p=2 by omega) with rfl|rfl <;> omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*p≤i)
  rw [sumar,h]
  exact f d (by omega) (by omega)

theorem total (l : Nat) : ∃ j r b, Ficha l j r b := by
  obtain ⟨a,p,u,q⟩ := salida l
  obtain ⟨j,r,b,v⟩ := posible u.2.1 q
  exact ⟨j,r,b,a,p,u,v⟩

theorem caracterizacion : (∃ t, Primero l j t) ↔ ∃ r b, Ficha l j r b := by
  constructor
  · rintro ⟨t,u⟩
    obtain ⟨k,r,b,a,p,w,y⟩ := total l
    rw [(univoco u (fecha w y)).2]
    exact ⟨r,b,a,p,w,y⟩
  rintro ⟨r,b,a,p,w,y⟩
  exact ⟨_,fecha w y⟩

#print axioms salida
#print axioms volver
#print axioms una
#print axioms fecha
#print axioms total
#print axioms caracterizacion
end RegresoTotal
