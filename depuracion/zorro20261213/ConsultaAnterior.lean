/- La entrada inmediata en x se enlaza con R de un índice menor.
   La hipótesis Antes sólo abarca las reuniones ya resueltas por inducción. -/
import TablaMenor

namespace ConsultaAnterior
open Salidas Copa FalloMenor

theorem derecha (u : Nat) : iterar 4 (9*(1152*u+326)+2) = 1944*u+551 := by
  simp only [iterar]
  rw [paso (x:=9*(1152*u+326)+2) (5184*u+1468) (by omega), paso (x:=5184*u+1468) (2592*u+734) (by omega),
      paso (x:=2592*u+734) (1296*u+367) (by omega), paso (x:=1296*u+367) (1944*u+551) (by omega)]

theorem izquierda (u : Nat) : iterar 7 (1152*u+326) = 81*u+23 := by
  simp only [iterar]
  rw [paso (x:=1152*u+326) (576*u+163) (by omega), paso (x:=576*u+163) (864*u+245) (by omega),
      paso (x:=864*u+245) (1296*u+368) (by omega), paso (x:=1296*u+368) (648*u+184) (by omega),
      paso (x:=648*u+184) (324*u+92) (by omega), paso (x:=324*u+92) (162*u+46) (by omega),
      paso (x:=162*u+46) (81*u+23) (by omega)]

theorem raiz (u : Nat) (h : Antes (1944*u+551)) : Llega (1944*u+551) := by
  have j := h (128*u+36) (by omega)
  unfold Bien at j
  rw [show 9*(128*u+36)+2=1152*u+326 by omega,
      show 81*(128*u+36)+20=9*(1152*u+326)+2 by omega] at j
  have a := base completa h (81*u+23) (by omega) (by omega)
  rw [← izquierda u, avanza] at a
  rw [← derecha u, avanza]
  exact (mismo_fin j).mp a

theorem enlace (u : Nat) (h : Antes (1944*u+551))
    (b : Bajo (1944*u+551) (9*(1944*u+551)+2)) : Bien (216*u+61) := by
  obtain ⟨i,a⟩ := raiz u h
  obtain ⟨j,z⟩ := llega completa h b
  unfold Bien
  rw [show 9*(216*u+61)+2=1944*u+551 by omega,
      show 81*(216*u+61)+20=9*(1944*u+551)+2 by omega]
  exact ⟨i,j,a.trans z.symm⟩

theorem primero (u : Nat) (b : Bajo (1944*u+551) (9*(1944*u+551)+2))
    (f : ¬Bien (216*u+61)) : ∃ l, l < 216*u+61 ∧ ¬Bien l := by
  apply Classical.byContradiction
  intro e
  exact f (enlace u (fun l hl => Classical.byContradiction (fun z => e ⟨l,by omega,z⟩)) b)

theorem resto {k : Nat} (a : k%27=7) (b : (9*k+2)%8=7) :
    ∃ u, k=216*u+61 := by
  exact ⟨k/216, by omega⟩

theorem altura : (3:Nat)^617 < 2^979 := by decide +kernel

-- Primer caso nuevo del bloque h=20, u=4868. El test de veinte pasos
-- se compara con las reuniones físicas en plazos más largos.
set_option maxHeartbeats 3000000 in
theorem ejemplo :
    1944*4868+551=9463943 ∧ 9*9463943+2=85175489 ∧
    1152*4868+326=5608262 ∧ 9*5608262+2=50474360 ∧
    iterar 7 5608262=394331 ∧ iterar 15 85175489=631642 ∧
    12*(631642+1)≤9463943 ∧ 12*(394331+1)≤9463943 ∧
    iterar 44 5608262=90038 ∧ iterar 44 50474360=90038 ∧ iterar 77 90038=1 ∧
    iterar 107 9463943=11 ∧ iterar 145 85175489=11 ∧ iterar 10 11=1 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem sinVeinte :
    (List.range 21).all (fun i =>
      decide (9463943 < 12*(iterar i 9463943+1)) &&
      (List.range 21).all (fun j => iterar i 9463943 != iterar j 85175489)) = true := by
  decide +kernel

#print axioms ejemplo
#print axioms sinVeinte
#print axioms derecha
#print axioms izquierda
#print axioms raiz
#print axioms enlace
#print axioms primero
#print axioms resto
#print axioms altura
end ConsultaAnterior
