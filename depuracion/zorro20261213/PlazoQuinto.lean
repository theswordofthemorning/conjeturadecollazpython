/- Un quinto más de reloj. Preparación de cada discordancia, constantes
   del cambio de ley y preservación de la diferencia de pesos. -/
import TresUnos
namespace PlazoQuinto
open Salidas TresUnos
set_option maxHeartbeats 1500000

theorem restos (n : Nat) : (3:Nat)^(2*n)%8=1 := by
  rw [Nat.pow_mul,Nat.pow_mod]
  simp

theorem vecinos (n : Nat) : (3:Nat)^(2*n+1)%4=3 := by
  have := restos n
  rw [Nat.pow_succ]
  omega

-- i par. Los aditivos después de la discordancia tienen paridad opuesta.
theorem salePar {u v d b : Int} (a : 2*u=3*d+1) (c : 2*v=d-b) (e : b%4=3) :
    u%2=1 ∨ v%2=1 := by omega

-- i impar. Al menos un aditivo tiene valoración menor que dos.
theorem saleImpar {u v d b : Int} (a : 2*u=3*d+1) (c : 2*v=d-b) (e : b%8=1) :
    u%4≠0 ∨ v%4≠0 := by omega

theorem ahorro {x y a b r : Nat} (u : x≤a) (v : y≤b) (e : x+r≤a ∨ y+r≤b) :
    15*x+y+r≤15*a+b := by omega

-- 139/32 = 9/2 − (2+3)/32, 7/8 = deriva. Reserva estricta para Markov.
theorem margen :
    139*8*2001*225*500+32*7*10000*500 < 499*32*7*10000*225 := by decide

theorem rapidez : 7*228*10000 < 8*1000*2001 := by decide

theorem precio : (15:Nat)^100<2^391 := by decide +kernel

-- log2 del cociente ≤ (m+M)·391/200 − 3m ≤ 153h/1000.
theorem coste {m M h : Nat} (a : 1000*m≥228*h) (b : 10000*M≤2001*h) :
    1000*391*(m+M)≤600000*m+153*200*h := by omega

-- H_2(1/4) = 2 − 3 log2(3)/4 < 5/6, y 2^(1/5)<3^(3/20).
theorem descarte : (2:Nat)^14<3^9 ∧ (2:Nat)^4<3^3 ∧ 5*1000<6*847 := by decide

theorem limites (x h r : Nat) :
    peso h x≤peso (h+r) x ∧ peso (h+r) x≤peso h x+r := by
  induction h generalizing x with
  | zero =>
    have t : peso r x≤r := by
      induction r generalizing x with
      | zero => simp [peso]
      | succ r ih =>
        have := ih (T x)
        rw [peso]
        omega
    simp [peso,t]
  | succ h ih =>
    have := ih (T x)
    rw [show h+1+r=h+r+1 by omega]
    simp only [peso]
    omega

theorem conserva {x y h j : Nat} (a : 5*peso h x+h<5*(2+peso h y))
    (b : h≤j) (c : 5*j≤6*h) : peso j x<2+peso j y := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le b
  have := limites x h r
  have := limites y h r
  omega

#print axioms vecinos
#print axioms salePar
#print axioms saleImpar
#print axioms ahorro
#print axioms margen
#print axioms rapidez
#print axioms precio
#print axioms coste
#print axioms descarte
#print axioms conserva
end PlazoQuinto
