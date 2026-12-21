import Reinicios
/- Para una unidad módulo 3 basta esperar el primer sitio de resto 1.
   Sus dos paridades seleccionan sendos destinos auxiliares. -/
namespace UnSigno
open Salidas Reinicios

def izquierda (z : Nat) := z/3
def derecha (z : Nat) := 3*z+z%3
def auxiliar (z b : Nat) := if b=0 then izquierda z else derecha z
def primero (z i : Nat) := iterar i z%3=1 ∧ ∀ t<i, iterar t z%3=2
def signo (z i b : Nat) := primero z i ∧ iterar i z%2=b

theorem desde_dos (z : Nat) (h : z%3=2) :
    T (izquierda z) = izquierda (T z) ∧ T (derecha z) = derecha (T z) ∧
    izquierda z%2=z%2 ∧ derecha z%2=z%2 ∧
    T z%3=1+z%2 := by
  unfold izquierda derecha T
  split <;> split <;> split <;> omega

theorem desde_uno (z : Nat) (h : z%3=1) :
    T (auxiliar z (z%2)) = T z := by
  unfold auxiliar izquierda derecha T
  split <;> split <;> omega

theorem uno_tras_pares (z : Nat) (h : z%3=2) (p : z%2=0) : primero z 1 := by
  refine ⟨?_,fun t ht => ?_⟩
  · change T z%3=1
    have := (desde_dos z h).2.2.2.2
    omega
  rw [show t=0 by omega,iterar]
  exact h

theorem aparece (z : Nat) (h : z%3≠0) : ∃ i, primero z i := by
  obtain ⟨s,u,hu,hz⟩ : ∃ s u : Nat, u%2=1 ∧ z+1=2^s*u := by
    suffices q : ∀ n : Nat, 0<n → ∃ s u : Nat, u%2=1 ∧ n=2^s*u from q (z+1) (by omega)
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases v : n%2=1
      · exact ⟨0,n,v,by simp⟩
      obtain ⟨s,u,r,e⟩:=ih (n/2) (by omega) (by omega)
      exact ⟨s+1,u,r,by rw [Nat.pow_succ',Nat.mul_assoc,←e]; omega⟩
  induction s generalizing z u with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at hz
    by_cases v : z%3=1
    · exact ⟨0,v,fun t ht => by omega⟩
    exact ⟨1,uno_tras_pares z (by omega) (by omega)⟩
  | succ s ih =>
    by_cases v : z%3=1
    · exact ⟨0,v,fun t ht => by omega⟩
    have r : z%3=2 := by omega
    rw [Nat.pow_succ',Nat.mul_assoc] at hz
    have e : T z+1=2^s*(3*u) := by
      rw [Nat.mul_left_comm _ 3]
      unfold T
      split <;> omega
    have p : (3*u)%2=1 := by omega
    have q : T z%3≠0 := by have :=(desde_dos z r).2.2.2.2; omega
    obtain ⟨i,a,b⟩:=ih (T z) q (3*u) p e
    refine ⟨i+1,a,fun t ht=>?_⟩
    cases t with
    | zero => exact r
    | succ t => exact b t (by omega)

theorem coincide {i z b : Nat} (s : signo z i b) :
    iterar (i+1) (auxiliar z b) = iterar (i+1) z := by
  induction i generalizing z with
  | zero =>
    obtain ⟨⟨p,_⟩,rfl⟩:=s
    exact desde_uno z p
  | succ i ih =>
    have p : z%3=2 := s.1.2 0 (by omega)
    have h : T (auxiliar z b) = auxiliar (T z) b := by
      unfold auxiliar
      split
      · exact (desde_dos z p).1
      exact (desde_dos z p).2.1
    have q : signo (T z) i b := ⟨⟨s.1.1,fun t ht=>s.1.2 (t+1) (by omega)⟩,s.2⟩
    change iterar (i+1) (T (auxiliar z b))=iterar (i+1) (T z)
    rw [h]
    exact ih q

#print axioms aparece
#print axioms coincide

theorem unico {z i j a b : Nat} (p : signo z i a) (q : signo z j b) :
    i=j ∧ a=b := by
  have e : i=j := by
    rcases Nat.lt_trichotomy i j with h|h|h
    · have := q.1.2 i h
      have := p.1.1
      omega
    · exact h
    have := p.1.2 j h
    have := q.1.1
    omega
  subst j
  exact ⟨rfl,p.2.symm.trans q.2⟩

def socio (x : Nat) := ∃ y, 0<y ∧ y<x ∧ ∃ j d, iterar j x=iterar d y
def visita (x z : Nat) := ∃ y, 0<y ∧ y<x ∧ ∃ d, iterar d y=z

theorem aprovechar {i j x b : Nat} (s : signo (iterar j x) i b)
    (h : visita x (auxiliar (iterar j x) b)) : socio x := by
  obtain ⟨y,a,c,d,e⟩:=h
  exact ⟨y,a,c,j+(i+1),d+(i+1),by rw [sumar,sumar d (i+1),e,coincide s]⟩

theorem ambos {j x : Nat} (p : iterar j x%3≠0)
    (a : visita x (izquierda (iterar j x)))
    (c : visita x (derecha (iterar j x))) : socio x := by
  obtain ⟨i,h⟩:=aparece _ p
  apply aprovechar (b:=iterar i (iterar j x)%2) ⟨h,rfl⟩
  unfold auxiliar
  split
  · exact a
  exact c

theorem levantar {x z y l a p c : Nat}
    (positivo : 0<y) (menor : y<x) (cita : iterar l y=z)
    (coef : 3^peso l y*a=c) (ventaja : 2^l*a≤p) (q : Nat) :
    visita (x+p*q) (z+c*q) := by
  have := Nat.mul_le_mul_right q ventaja
  refine ⟨y+2^l*a*q,by omega,by omega,l,?_⟩
  rw [Nat.mul_assoc,(alzar l y _).1,←Nat.mul_assoc,coef,cita]

theorem tres_filas {j x u c : Nat} (hc : 3^peso j x*u=3*c) (q : Nat) :
    let z:=iterar j x
    let w:=iterar j (x+2^j*u*q)
    w=z+3*c*q ∧ izquierda w=izquierda z+c*q ∧ derecha w=derecha z+9*c*q := by
  dsimp only
  rw [Nat.mul_assoc,(alzar j x _).1,←Nat.mul_assoc,hc]
  unfold izquierda derecha
  rw [Nat.mul_assoc 3 c,Nat.mul_assoc 9 c]
  omega

theorem uno_siguiente {z : Nat} (h : z%2=1) :
    T z%3=2 ∧ T (3*z+1)=T z ∧ izquierda (T z)=(z-1)/2 ∧
    derecha (T z)=T (3*z+2) := by
  unfold T izquierda derecha
  split <;> split <;> split <;> omega

#print axioms unico
#print axioms aprovechar
#print axioms ambos
#print axioms levantar
#print axioms tres_filas
#print axioms uno_siguiente
end UnSigno
