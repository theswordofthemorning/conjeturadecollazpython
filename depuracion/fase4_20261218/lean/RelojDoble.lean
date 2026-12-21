import ReflejoUnos
import DosCierres

/- La parada de las dos filas y la ausencia de una llegada anticipada
   al primer paso par. -/
namespace RelojDoble
open Salidas Reinicios UnSigno

theorem avanza {x z : Nat} (p : visita x z) (n : Nat) :
    visita x (iterar n z) := by
  obtain ⟨y,a,b,d,rfl⟩:=p
  exact ⟨y,a,b,d+n,sumar d n y⟩

theorem fecha {x z i : Nat} (p : primero z i)
    (l : visita x (izquierda z)) (r : visita x (derecha z)) :
    visita x (iterar (i+1) z) := by
  let b:=iterar i z%2
  have c : signo z i b := ⟨p,rfl⟩
  rw [←coincide c]
  apply avanza
  unfold auxiliar
  split
  · exact l
  exact r

theorem racha {n z : Nat} (u : z%3=2) (p : peso n z=n)
    (q : iterar n z%2=0) : primero z (n+1) ∧ iterar n z%3=2 := by
  induction n generalizing z with
  | zero => exact ⟨uno_tras_pares z u q,u⟩
  | succ n ih =>
    rw [peso] at p
    have := UltimoImpar.tope n (T z)
    have e:=(desde_dos z u).2.2.2.2
    obtain ⟨⟨a,b⟩,c⟩:=ih (z:=T z) (by omega) (by omega) q
    refine ⟨⟨a,?_⟩,c⟩
    rintro (_|k) h
    · exact u
    exact b k (by omega)

theorem par {x z : Nat} (u : z%3=2) (p : z%2=0) (h : 2*x≤z) :
    visita x (T z) ↔ visita x z := by
  constructor
  · rintro ⟨y,a,b,d,e⟩
    cases d with
    | zero =>
      change y=T z at e
      rw [T,ite_eq_left p] at e
      omega
    | succ d =>
      rw [sumar] at e
      change T (iterar d y)=T z at e
      refine ⟨y,a,b,d,?_⟩
      unfold T at e
      split at e <;> omega
  intro v
  exact avanza v 1

theorem crece {n z : Nat} (p : peso n z=n) :
    z≤iterar n z ∧ (2≤n → 2*z≤iterar n z) := by
  induction n generalizing z with
  | zero => simp [iterar]
  | succ n ih =>
    rw [peso] at p
    have := UltimoImpar.tope n (T z)
    obtain ⟨m,l⟩:=ih (z:=T z) (by omega)
    have e : 2*T z=3*z+1 := by unfold T; split <;> omega
    rw [iterar]
    refine ⟨by omega,fun r=>?_⟩
    by_cases s : 2≤n
    · have := l s
      omega
    have hn : n=1 := by omega
    subst n
    have f : (T z)%2=1 := by simp only [peso] at p; omega
    change 2*z≤T (T z)
    rw [show T (T z)=(3*T z+1)/2 by rw [T,ite_eq_right (by omega : T z%2≠0)]]
    omega

theorem exacta {x z n : Nat} (u : z%3=2) (p : peso n z=n) (q : iterar n z%2=0)
    (l : visita x (izquierda z)) (r : visita x (derecha z))
    (g : x≤z) (a : 2≤n) :
    visita x (iterar (n+2) z) ∧ (visita x (iterar (n+1) z) ↔ visita x (iterar n z)) := by
  obtain ⟨b,d⟩:=racha u p q
  refine ⟨fecha b l r,?_⟩
  have := (crece p).2 a
  rw [sumar]
  exact par d q (by omega)

theorem dos {j x c y d a t e b : Nat} (hc : 3^peso j x=3*c)
    (l : 0<y ∧ y<x ∧ iterar d y=izquierda (iterar j x) ∧
      3^peso d y*a=c ∧ 2^d*a≤2^j)
    (r : 0<t ∧ t<x ∧ iterar e t=derecha (iterar j x) ∧
      3^peso e t*b=9*c ∧ 2^e*b≤2^j) (q : Nat) :
    let X:=x+2^j*q
    let Z:=iterar j X
    visita X (izquierda Z) ∧ visita X (derecha Z) := by
  obtain ⟨_,u,v⟩:=DosCierres.filas hc q
  dsimp only
  rw [u,v]
  exact ⟨levantar l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2 q,
    levantar r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 q⟩

#print axioms exacta
#print axioms fecha
#print axioms dos
end RelojDoble
