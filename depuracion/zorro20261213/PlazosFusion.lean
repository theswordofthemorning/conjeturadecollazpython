/- Gatas y Ratón. Separación máxima que se puede garantizar de modo
   uniforme entre un certificado de prefijo y la primera fusión. -/
import UnaOptima
import DemoraOptima
import DemoraCuatro
namespace Franjas.Plazos
open Salidas Reinicios AlturaVecinas

def Certificado (n i J : Nat) :=
  ∃ j m b, j≤J ∧ j≤i ∧ 0<m ∧ m<n%2^i ∧ 0<b ∧ b≤2^i ∧
    ∀ t, iterar j (m+b*t) = iterar i (n%2^i+2^i*t)

def Garantia (J d : Nat) :=
  ∀ n h, 0<n → Llega n n (n+1) 0 0 h →
    (∀ i<h, iterar i n ≠ iterar i (n+1)) →
    ∃ i, i+d≤h ∧ Certificado n i J

theorem fisica {n i J : Nat} (c : Certificado n i J) :
    ∃ j u, j≤J ∧ j≤i ∧ u<n ∧ iterar j u=iterar i n := by
  obtain ⟨j,m,b,a,e,_,f,_,g,y⟩ := c
  let t := n/2^i
  have v : n%2^i+2^i*t = n := Nat.mod_add_div n (2^i)
  have z := y t
  rw [v] at z
  exact ⟨j,m+b*t,a,e,by have := Nat.mul_le_mul_right t g; omega,z⟩

theorem optimo {J d : Nat} (hJ : 1≤J) :
    Garantia J d ↔ d ≤ if J<4 then 4 else 41 := by
  constructor
  · intro g
    split
    · obtain ⟨a,l,f,_,_,_,r⟩ := Una.Ejemplo.optima
      obtain ⟨i,p,c⟩ := g _ _ (by omega) l f
      obtain ⟨j,u,v,_,b,e⟩ := fisica c
      have t : 141≤i := by
        apply Nat.le_of_not_lt
        intro hj
        exact r i hj j (by omega) u b e
      omega
    · obtain ⟨a,l,f,_,_,_,r⟩ := Demora.Ejemplo.optima
      obtain ⟨i,p,c⟩ := g _ _ (by omega) l f
      obtain ⟨j,u,_,v,b,e⟩ := fisica c
      have t : 66≤i := by
        apply Nat.le_of_not_lt
        intro hj
        exact r i hj j (by omega) u b e
      omega
  · intro e n h hn l _
    split at e
    · obtain ⟨i,m,b,a,p,_,_,c,u,f,v,_,z⟩ := Una.prefijoUno hn l
      exact ⟨i,by omega,1,m,b,hJ,by omega,c,by omega,f,by omega,z⟩
    · obtain ⟨i,m,b,a,p,_,_,c,u,f,v,_,z,_⟩ := Demora.prefijoCuatro hn l
      exact ⟨i,by omega,4,m,b,by omega,by omega,c,u,f,by omega,z⟩

#print axioms optimo
end Franjas.Plazos
