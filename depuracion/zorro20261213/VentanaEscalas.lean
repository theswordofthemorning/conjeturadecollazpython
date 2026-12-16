/- Cotas discretas para transportar dos colores por una ventana de bandas. -/
import TrasladoBandas
import DosHijas
namespace IndiceOnce.Ventana
set_option maxHeartbeats 1800000

-- Los cambios al duplicar caben en la misma banda de consultas.
theorem zona {Y b q : Nat} (a : 72*Y<b) (c : b≤144*Y)
    (p : b≤16*q) (h : q≤6144*b) : Y≤q ∧ q≤18874368*Y := by omega

-- El índice central recibe los dos descendientes y su propia marca.
theorem pliega {X b : Nat} (a : 2*X<b) (c : b≤4*X) :
    X<(b+1)/2 ∧ (b+1)/2≤2*X ∧
    (b=2*((b+1)/2) ∨ b+1=2*((b+1)/2)) := by omega

-- Cota tras reemplazar las celdas con redondeo hacia abajo por las de techo.
theorem giro {D E L B : Nat} (d : D≤648*L*E) (e : E≤120*B) :
    12*D+6*E≤(933120*L+720)*B := by
  have h := Nat.mul_le_mul_left (648*L) e
  rw [Nat.mul_left_comm (648*L) 120,←Nat.mul_assoc] at h
  rw [Nat.add_mul,Nat.mul_assoc 933120]
  rw [Nat.mul_assoc 648] at d
  simp only [Nat.mul_assoc] at h
  omega

-- Si hay r intervalos, se pagan tres posiciones adicionales por intervalo.
theorem malla {q r w s : Nat} (h : 12*r≤q) (g : 2*w≤q) (a : s≤w+3*r) :
    4*s≤3*q := by omega

-- Tras despejar X, se expresa la discrepancia en una unidad común U.
theorem dos_colores {P B M U T R : Nat}
    (a : P≤8*(1+27*B+3*M))
    (b : U*M≤16*T+4*R) :
    U*P≤8*U+216*(U*B)+384*T+96*R := by
  have c := Nat.mul_le_mul_left U a
  simp only [Nat.mul_add,Nat.mul_one] at c
  rw [Nat.mul_left_comm U 8,Nat.mul_left_comm U 8,Nat.mul_comm U 8,
      Nat.mul_left_comm U 27,Nat.mul_left_comm U 3] at c
  omega

-- 0,84·7,616 + 0,16 = 6,55744 < 41·0,16.
theorem margen :
    84*7616+16*1000 < 41*16*1000 ∧
    84+16 < 7*16 ∧
    84*7616 < 640000 := by decide

#print axioms zona
#print axioms pliega
#print axioms giro
#print axioms malla
#print axioms dos_colores
#print axioms margen
end IndiceOnce.Ventana
