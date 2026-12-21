import GrupoDos

/- Una ruta de k impares a un sitio de resto -2 también es legal
   desde -2 hacia atrás. Esto da una restricción de longitud exacta. -/
namespace FinalDos
open Salidas Reinicios ImparesSocio Cota
variable {k d m V y l a s q x : ℕ}

theorem lleva_dos (r : 3^k ∣ V+2) (v : iterar l y=V) (h : peso l y=k) :
    ∃ z, llega k l z := by
  obtain ⟨u,t⟩ := r
  have b := Precio.inferior l y
  rw [h,v] at b
  have g : y<2^l*u := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^k)
    rw [mul_left_comm,←t]
    exact lt_of_le_of_lt b (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))
  let z := 2^l*u-y
  have p : y+z=2^l*u := by unfold z;omega
  have f := misma_paridad p
  have a : 0<z := by unfold z;omega
  have e := PuenteFases.traslado _ _ _ _ a p
  rw [v,←f,h,←t] at e
  exact ⟨z,a,by omega,f.symm.trans h⟩

theorem consume (c : primero k d) (r : 3^k ∣ V+2) (v : iterar l y=V)
    (h : k≤peso l y) : d+peso l y≤l+k := by
  obtain ⟨b,n,e,w⟩ := tramo h
  rw [e,sumar] at v
  obtain ⟨z,p⟩ := lleva_dos r v w
  have f := c.2 _ _ p
  have t := tope b y
  rw [e,sumaPeso,w]
  omega

theorem minimo_final (c : primero k d) (r : 3^k ∣ V+2)
    (v : iterar l y=V) (h : peso l y=k+a) : d+a≤l :=
  by have e := consume c r v (by omega)
     omega

theorem maximo_final (c : primero k d) (r : 3^k ∣ V+2)
    (v : iterar (d+a) y=V) : peso (d+a) y≤k+a := by
  by_cases h : k≤peso (d+a) y
  · have e := consume c r v h
    omega
  · omega

theorem alineacion (c : primero k d) (r : 3^k ∣ V+2)
    (v : iterar (l+(d+a)) y=V)
    (h : peso (s+(d+a)) x=peso s x+(k+a))
    (e : q+peso (s+(d+a)) x=peso (l+(d+a)) y) :
    q+peso s x ≤ peso l y := by
  rw [sumar] at v
  have b := maximo_final c r v
  rw [h,sumaPeso l] at e
  omega

#print axioms lleva_dos
#print axioms consume
#print axioms minimo_final
#print axioms maximo_final
#print axioms alineacion
end FinalDos
