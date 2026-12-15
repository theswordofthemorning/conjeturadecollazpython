/- Cupo antes de la visita de cuatro, aunque llegue antes que uno.
   La estimación del cupo y la separación logarítmica son externas. -/
import CupoResto
import Simultanea
namespace Franjas.Cuenta
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Umbral
set_option maxHeartbeats 6000000

theorem tardia {n H h i L N : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 H)
    (a : i≤H) (e : Primera n i) (f : ¬Afin n i 1)
    (b : h≤i) (v : ∀ j<h, ¬Visita n j 4) (t : i^21≤h^25)
    (alto : n%2^i≤1024*2^L) (bajo : 256*(N+21)≤n%2^i)
    (cantidad : (N+L+22)^25 ≤ (2^L)^4)
    (cap : N+L+21<h → (∀ j, 21≤j → j<h → En n j (Cuarta.Estable n)) →
      Cupo n (n%2^i) L N) :
    ∃ q≤i, (q+1)^21≤(2^L)^4 ∧ ∃ p, Brecha (n%2^i) q p := by
  by_cases d : h≤N+L+21
  · have pos := (Umbral.datos hn l a e).1
    refine ⟨i-1,by omega,?_,_,necesaria hn l a e f⟩
    rw [Nat.sub_add_cancel (by omega : 1≤i)]
    exact Nat.le_trans t (Nat.le_trans (Nat.pow_le_pow_left (by omega : h≤N+L+22) 25)
      cantidad)
  have antes := fun j u w => Simultanea.sinCuatro hn l u (by omega) (v j w)
  have hr : 0<n%2^i := by omega
  have c := codificar hn l a (by omega : N+L+21<i) hr alto bajo (cap (by omega) antes)
  obtain ⟨q,qi,k,r⟩ := acotar (N:=N) (L:=L) hn l a e f hr (fun _ => c)
  refine ⟨q,qi,?_,r⟩
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega : q+1≤N+L+22) 21)
    (Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<N+L+22) (by decide : 21≤25))
      cantidad)

#print axioms tardia
end Franjas.Cuenta
