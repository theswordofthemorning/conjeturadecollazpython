/- Un solo sesgo en las paridades de x, para todos los y=R^d(x).
   Los ahorros están en tercios de paso. -/
import PlazoQuinto
namespace LeyComun
open Salidas TresUnos PlazoQuinto
set_option maxHeartbeats 1500000

theorem pasoPar {u v d b : Int} {x y : Nat}
    (a : 2*u=3*d+1) (c : 2*v=d-b) (e : b%4=3)
    (p : x≤4) (q : y≤4) (f : u%2=1 → x≤1) (g : v%2=1 → y≤1) :
    2*x+y+3≤2*4+4 := by
  rcases salePar a c e with r|r <;> omega

theorem pasoImpar {u v d b : Int} {x y a₁ a₂ r : Nat}
    (a : 2*u=3*d+1) (c : 2*v=d-b) (e : b%8=1)
    (p : x≤a₁) (q : y≤a₂) (f : u%4≠0 → x≤2) (g : v%4≠0 → y≤2)
    (h : 6≤a₁) (j : 5+r≤a₂) (k : r≤5) :
    2*x+y+(3+r)≤2*a₁+a₂ := by
  rcases saleImpar a c e with s|s <;> omega

-- g_j=(3F_j+g_{j-1})/2. L_i es la cota del tiempo al llegar a i.
-- El incremento medio del potencial es F_j=L_j-b_j.
theorem potencial {actual previo espera antes despues L b : Int}
    (h : 2*actual=3*L-b+previo) (j : espera+b≤antes+2*despues) :
    espera+3*L-(antes+2*despues)≤2*actual-previo := by omega

-- 3*(11/2−1−31/96)=401/32, con M=⌊159h/2000⌋.
theorem reserva : 3*(11*48-96-31)=401*3 ∧
    401*159*1000 < 997*32*2000 ∧ 159*1000>79*2000 := by decide

-- Para 6000w ≥ 1999h, h*log₂(3)−h+w > 918h/1000.
theorem entropia : (3:Nat)^10000>2^15849 ∧
    (15849-10000)*6000+1999*10000 > 9180*6000 := by decide +kernel

theorem todos {x y h j d : Nat} (a : peso h x+79*h/1000<2*d+peso h y)
    (b : h≤j) (c : j≤h+79*h/1000) : peso j x<2*d+peso j y := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le b
  have := limites x h r
  have := limites y h r
  omega

#print axioms pasoPar
#print axioms pasoImpar
#print axioms potencial
#print axioms reserva
#print axioms entropia
#print axioms todos
end LeyComun
