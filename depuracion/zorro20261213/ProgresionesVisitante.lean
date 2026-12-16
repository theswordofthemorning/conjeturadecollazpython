/- Toda fecha del visitante se descompone en progresiones con índice
   anterior q·v+s y sitio de llegada a·v+b. -/
import CribaIzquierda
namespace ProgresionesVisitante
open Salidas TresUnos RaicesGrafo

structure Fila where
  q : Nat
  s : Nat
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

def Dato (p : Fila) (k z : Nat) := ∃ v, p.q*v+p.s<k ∧ z=p.a*v+p.b
def Reloj (k J z : Nat) := ∃ l b j, l<k ∧ Lado l b ∧ j≤J ∧ z=iterar j b
def ContactoX (k H J : Nat) := ∃ i, i≤H ∧ Reloj k J (iterar i (9*k+2))

theorem mismo (k H : Nat) : ContactoX k H H ↔ Contacto H k (9*k+2) := by
  constructor
  · rintro ⟨i,e,l,b,j,u,t,g,w⟩
    exact ⟨l,b,i,j,u,t,e,g,w⟩
  rintro ⟨l,b,i,j,u,t,e,g,w⟩
  exact ⟨i,e,l,b,j,u,t,g,w⟩

def fila (m c j s : Nat) : Fila :=
  ⟨2^j,s,m*3^(peso j (m*s+c)),iterar j (m*s+c)⟩

theorem traslacion (m c j s v : Nat) :
    iterar j (m*(2^j*v+s)+c)=(fila m c j s).a*v+(fila m c j s).b := by
  have r : m*(2^j*v+s)+c=m*s+c+2^j*(m*v) := by
    rw [Nat.mul_add,Nat.mul_left_comm (2^j)]
    omega
  rw [r,trasladar]
  simp only [fila]
  rw [Nat.mul_left_comm (3^_),← Nat.mul_assoc]
  omega

def inicios := [(9,2),(81,20)]
def tabla (J : Nat) : List Fila :=
  (List.range (J+1)).flatMap (fun j =>
    inicios.flatMap (fun e => (List.range (2^j)).map (fila e.1 e.2 j)))

theorem progresiones (k J z : Nat) :
    Reloj k J z ↔ ∃ p ∈ tabla J, Dato p k z := by
  constructor
  · rintro ⟨l,b,j,h,u,g,e⟩
    have f : ∃ t ∈ inicios, b=t.1*l+t.2 := by
      rcases u with rfl|rfl
      · exact ⟨(9,2),by simp [inicios],rfl⟩
      · exact ⟨(81,20),by simp [inicios],rfl⟩
    obtain ⟨⟨m,c⟩,t,rfl⟩ := f
    let s := l%2^j
    let v := l/2^j
    have a : 2^j*v+s=l := by rw [Nat.add_comm]; exact Nat.mod_add_div _ _
    refine ⟨fila m c j s,?_,v,?_,?_⟩
    · exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),
        List.mem_flatMap.mpr ⟨(m,c),t,List.mem_map.mpr
          ⟨s,List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos j)),rfl⟩⟩⟩
    · change 2^j*v+s<k
      omega
    · rw [← traslacion,a]; exact e
  rintro ⟨p,o,h⟩
  obtain ⟨j,e,f⟩ := List.mem_flatMap.mp o
  obtain ⟨⟨m,c⟩,t,w⟩ := List.mem_flatMap.mp f
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp w
  obtain ⟨v,u,g⟩ := h
  refine ⟨2^j*v+s,m*(2^j*v+s)+c,j,u,?_,Nat.le_of_lt_succ (List.mem_range.mp e),?_⟩
  · simp only [inicios,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at t
    rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [traslacion]; exact g

#print axioms mismo
#print axioms traslacion
#print axioms progresiones
end ProgresionesVisitante
