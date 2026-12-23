import CodexBSeparacionDePrecios

/- Codex B · Condición para cualquier socio menor, aunque no sea
   afín y llegue a una fecha arbitraria. Si el origen de un padre
   no ha pasado de su paso 16, el socio lleva cuatro impares más
   como mínimo. El umbral se alcanza. -/
namespace CodexBCuatroImpares
open Salidas Reinicios CodexBSeparacionDePrecios CodexBPrecioDeTres
open CodexBTarjeta CodexBMenorAfin CodexBReduccionClasica
variable {x y d j B : ℕ}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem bajas : QuinceMenos.pendientes.all (fun r=>
    if r<700 then prueba r 16 3 else true)=true := by decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes

theorem corte (a : x%589824∈QuinceMenos.pendientes)
    (l : y<x) (g : iterar d y=iterar 16 x) : peso 16 x+4≤peso d y := by
  by_contra! h
  have p : peso d y≤peso 16 x+3 := by omega
  by_cases b : 700≤x
  · exact alta a g l b p
  rw [Nat.mod_eq_of_lt (by omega : x<589824)] at a
  have t := List.all_eq_true.mp bajas x a
  rw [ite_eq_left (by omega)] at t
  have r := (completa.mp t)
  have v : 0<2^d*3^(peso 16 x+3-peso d y) := by positivity
  exact l.not_ge (r y _ v ((cambia v).mpr ((inversa v).mpr ⟨d,g,p,rfl⟩))).1

theorem todas (a : x%589824∈QuinceMenos.pendientes) (u : j≤16)
    (l : y<x) (g : iterar d y=iterar j x) : peso j x+4≤peso d y := by
  obtain ⟨i,v⟩ := Nat.exists_eq_add_of_le u
  have f : iterar (d+i) y=iterar 16 x := by rw [v,sumar d,sumar j,g]
  have t := corte a l f
  rw [v,Cota.sumaPeso j,Cota.sumaPeso d,g] at t
  omega

theorem aguda : 91∈QuinceMenos.pendientes ∧ (71:ℕ)<91 ∧
    iterar 22 71=iterar 16 91 ∧ peso 22 71=peso 16 91+4 := by decide +kernel

theorem minima (a : x%589824∈QuinceMenos.pendientes) :
    Base x 1769472 := by
  intro y B b g
  change Clasica y B x (2^16*3^3) at g
  obtain ⟨d,t,p,rfl⟩ := (inversa b).mp ((cambia b).mp g)
  constructor
  · by_contra! h
    have := corte a h t
    omega
  by_contra! h
  exact h.ne (tres a t p h.le).2

theorem padre (a : x%589824∈QuinceMenos.pendientes) : Base x 589824 := by
  intro y B b g
  obtain ⟨D,f⟩ := g
  have h : Clasica y (3*B) x 1769472 := by
    refine ⟨D,fun n=>?_⟩
    convert f (3*n) using 2 <;> ring
  have t := minima a y _ (by positivity) h
  omega

end CodexBCuatroImpares
#print axioms CodexBCuatroImpares.bajas
#print axioms CodexBCuatroImpares.corte
#print axioms CodexBCuatroImpares.todas
#print axioms CodexBCuatroImpares.aguda
#print axioms CodexBCuatroImpares.minima
#print axioms CodexBCuatroImpares.padre
