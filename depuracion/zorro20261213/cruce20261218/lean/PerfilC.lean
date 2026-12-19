import PrefijoC

/-! Ratón y Leonas. En los 6800 padres, separación exhaustiva de los
    2625 de peso 11. Los otros padres se codifican con el valor cero. -/
namespace PrefijoC
open Salidas Reinicios PrecioLateral Precio Cota IgualdadIdentitaria QuinceMenos Letras

def etiqueta (r : Nat) :=
  if peso 16 r ≠ 11 then 0 else
  if profundidad r ≠ 0 then profundidad r else x0 r%3

def contar : List Nat → Nat × Nat × Nat × Nat × Nat × Nat × Nat
  | [] => (0,0,0,0,0,0,0)
  | v::l =>
    let (a,b,c,d,e,f,g) := contar l
    match v with
    | 0 => (a+1,b,c,d,e,f,g)
    | 1 => (a,b+1,c,d,e,f,g)
    | 2 => (a,b,c+1,d,e,f,g)
    | 8 => (a,b,c,d+1,e,f,g)
    | 10 => (a,b,c,d,e+1,f,g)
    | 15 => (a,b,c,d,e,f+1,g)
    | _ => (a,b,c,d,e,f,g+1)

set_option maxRecDepth 85000
set_option maxHeartbeats 0

theorem cifras :
    contar (pendientes.map etiqueta) = (4175,1055,1544,20,5,1,0) := by
  decide +kernel

theorem entrada :
    pendientes.all (fun r => decide (peso 16 r ≠ 11 ∨
      91 ≤ r ∧ 100*x0 r ≤ 276*r ∧ x0 r % 3 ≠ 0 ∧ (0 < grupo r → x0 r%3 = 2)))
      = true := by decide +kernel

theorem limites {r : Nat} (hr : r ∈ pendientes) (hw : peso 16 r = 11) :
    91 ≤ r ∧ 100*x0 r ≤ 276*r ∧ x0 r % 3 ≠ 0 ∧ (0 < grupo r → x0 r%3 = 2) :=
  (of_decide_eq_true (List.all_eq_true.mp entrada r hr)).resolve_left (by omega)

theorem casoC {r t : Nat} (hr : r ∈ pendientes) (h : 0 < grupo r)
    (hp : iterar 16 (inicio r t)%8=2) : Baja (inicio r t) := by
  have hw : peso 16 r=11 := by unfold grupo at h; split at h <;> omega
  have a := limites hr hw
  exact reduce h a.1 a.2.1 hp

theorem piloto (t : Nat) (hp : t%8=7) : Baja (inicio 212383 t) := by
  apply reduce (r:=212383) (by decide +kernel) (by decide) (by decide +kernel)
  rw [(prefijo 212383 t).1]
  change (574085+1594323*t)%8=2
  omega

#print axioms cifras
#print axioms entrada
#print axioms casoC
#print axioms piloto
end PrefijoC
