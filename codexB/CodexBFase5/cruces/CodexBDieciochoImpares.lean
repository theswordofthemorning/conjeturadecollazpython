import CodexBCruceVeintisiete

/- Codex B · El peso 18 conserva al origen por encima de su altura
   en la reunión y deja el otro brazo más bajo desde la fila cero. -/
namespace CodexBDieciochoImpares
open Salidas (T iterar sumar)
open Reinicios (alzar peso)
open CodexBArranque (Padre P traslada valida rasgo)
open CodexBPadresAltos (todas)
open CodexBNudoDeV (En dentro origen)
open CodexBUltimoBrazo (V)
open CodexBOncePasosDeV (sirve)
open CodexBCruceVeintisiete (por peso_total)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedAmpliada (via)
set_option maxHeartbeats 100000000
set_option maxRecDepth 65000
variable {r s y x i j k q : ℕ}

def prueba (y : ℕ) := decide (13005≤y) || peso 27 y != 18 || decide (iterar 27 y<V y)

theorem cortas : QuinceMenos.pendientes.all prueba=true := by decide +kernel
attribute [local irreducible] T iterar peso QuinceMenos.pendientes

theorem orden (p : viajero y) (w : peso 27 y=18) (e : iterar 27 y=V x) : x<y := by
  by_cases g : y<13005
  · have q : y∈QuinceMenos.pendientes := by
      rwa [viajero,Nat.mod_eq_of_lt (by omega : y<589824)] at p
    have c := List.all_eq_true.mp cortas _ q
    simp [prueba,w,not_le.mpr g] at c
    rw [e,V,V] at c;omega
  have f := RelojPar.altos 27 y
  rw [e,w,V] at f
  omega

theorem inicio (p : En r y) (l : 0 < i) (b : i≤16) : 2^i<3^peso i y := by
  rw [origen p,traslada _ b]
  exact (rasgo (todas p.1)).2.2.1 i l b

theorem altos (p : En r y) (a : iterar 16 y=q+2048*j)
    (g : sirve (peso 16 r) q (V s%27)) (l : 0 < i) (b : i≤27) : 2^i<3^peso i y := by
  rcases le_or_gt i 16 with u|u
  · exact inicio p l u
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le u.le
  have z : m≤11 := by omega
  have d : peso 16 y=peso 16 r := by rw [origen p,traslada _ le_rfl]
  have t : peso m (q+2048*j)=peso m q := by
    rw [show q+2048*j=q+2^m*(2^(11-m)*j) by
      rw [←mul_assoc,←pow_add,Nat.add_sub_of_le z];rfl,(alzar _ _ _).2]
  rw [hm,Cota.sumaPeso,d,a,t,pow_add,pow_add]
  exact (valida g.2.2.1).1 m (by omega) z

theorem no_baja (h : por r s q y x) (g : sirve (peso 16 r) q (V s%27)) (l : 0 < i) (b : i≤28) :
    y < iterar i y := by
  obtain ⟨p,f,⟨j,a⟩,e⟩ := h
  have c : 0<y := (show 0<27 by decide).trans_le (CodexBEncuentroDieciseis.grande (via p))
  have w : 2^i<3^peso i y := by
    rcases lt_or_eq_of_le b with b|rfl
    · exact altos p a g l (by omega)
    have o := CodexBNudoDeV.cuatro f
    have t : peso 1 (V x)=0 := by rw [peso,peso,V];omega
    rw [show 28=27+1 by rfl,Cota.sumaPeso,peso_total p g a,e,t]
    decide
  exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_lt_mul_of_pos_right w c).trans_le (BasesPadres.cota i y))

end CodexBDieciochoImpares
#print axioms CodexBDieciochoImpares.cortas
#print axioms CodexBDieciochoImpares.orden
#print axioms CodexBDieciochoImpares.altos
#print axioms CodexBDieciochoImpares.no_baja
