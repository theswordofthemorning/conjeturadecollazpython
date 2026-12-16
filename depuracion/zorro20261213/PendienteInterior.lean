/- Caso residual y transmisión a una altura mayor. No se excluye que
   un ciclo distinto del de 1 permanezca dentro de una componente. -/
import SalidaInterior
namespace PendienteInterior
open Salidas TerminalesHuella ComponenteTerminal RedHuellas
open RetornoElegido InduccionImpares SalidaInterior Copa

variable {h g H K L x i j t l v : Nat}

theorem salida (s : Salida L H x j) : Llega x ↔ Llega (9*j+2) := by
  obtain ⟨_,l,t,r,_,p⟩ := s
  have y : Junta (9*l+2) (9*j+2) := ⟨t,0,p.2.1⟩
  exact (mismo_fin (reunion r)).trans (mismo_fin y)

theorem propio (p : ¬Menor v L H) (w : 0<v) (a : En L H (origen v) i) :
    2<iterar i (origen v) := by
  have q := a.2
  obtain ⟨n,k,d|d⟩ := a.1
  · by_cases b : n=0
    · subst n
      rw [d] at q
      exact (p ⟨0,w,Or.inl rfl,q⟩).elim
    omega
  omega

theorem siguiente (p : ¬Menor v (2^(h+1)) H) (w : 0<v)
    (m : 13≤h) (k : 6*h/5≤H) (u : Admite (2^(h+1)) (origen v)) :
    (∃ j, Salida (2^(h+1)) H (origen v) j) ∨
      ∃ i t, 0<t ∧ 2<iterar i (origen v) ∧ iterar t (iterar i (origen v))=iterar i (origen v) := by
  rcases alternativa m k u with y|⟨a,d,f,b,c⟩
  · exact Or.inl y
  exact Or.inr ⟨a,d,b,propio p w f,c⟩

theorem reducir (s : Salida (2^(h+1)) H (origen v) j) (m : 13≤g)
    (a : h≤g) (k : H≤K) (b : 6*g/5≤K)
    (q : Admite (2^(g+1)) (9*j+2))
    (z : ∃ u, u<v ∧ Elegido u ∧ Red (2^(g+1)) K (9*j+2) (origen u)) :
    Menor v (2^(g+1)) K := by
  have y := subir s m (Nat.pow_le_pow_right (by decide) (by omega)) k b q
  obtain ⟨u,d,f,r⟩ := z
  exact ⟨u,d,f,.unir y r⟩

theorem induccion (s : Salida (2^(h+1)) H (origen v) j) (m : 13≤g)
    (a : h≤g) (k : H≤K) (b : 6*g/5≤K)
    (q : Admite (2^(g+1)) (9*j+2))
    (z : ∃ u, u<v ∧ Elegido u ∧ Red (2^(g+1)) K (9*j+2) (origen u))
    (antes : ∀ u, u<v → Elegido u → Llega (origen u)) : Llega (origen v) := by
  obtain ⟨u,d,f,r⟩ := reducir s m a k b q z
  exact (mismo_fin (reunion r)).mpr (antes u d f)

end PendienteInterior
#print axioms PendienteInterior.salida
#print axioms PendienteInterior.siguiente
#print axioms PendienteInterior.reducir
#print axioms PendienteInterior.induccion
