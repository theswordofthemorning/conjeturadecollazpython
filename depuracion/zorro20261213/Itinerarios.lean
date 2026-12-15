/- Fase en los cortes cortos, composición de mayorantes y paso a la
   brecha. El puente a partir de los vectores conserva sus hipótesis. -/
import VentanasInteriores
namespace Franjas.Itinerarios
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Umbral Cuenta Estrecha Enlace
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1000000

-- Antes de un largo, con a lo sumo tres cortos aún por recorrer.
theorem antesDelLargo {x y : Nat}
    (h : x * 3^317340 < y * 2^502972) :
    67000*x < 67001*y := by
  have a := Nat.mul_lt_mul_of_pos_left h (by decide : 0<67000)
  have b := Nat.mul_le_mul_left y (by decide +kernel :
    67000*2^502972 ≤ 67001*3^317340)
  rw [Nat.mul_left_comm y 67000, Nat.mul_left_comm y 67001] at b
  have c := Nat.lt_of_lt_of_le a b
  rw [← Nat.mul_assoc, ← Nat.mul_assoc 67001] at c
  exact Nat.lt_of_mul_lt_mul_right c

-- Tras uno largo, incluso después de otros dos cortos.
theorem despuesDelLargo {x y : Nat} (p : 0<y)
    (h : y * 3^238670 ≤ x * 2^378283) :
    31001*y < 31000*x := by
  have a := Nat.mul_le_mul_left 31000 h
  have b := Nat.mul_lt_mul_of_pos_left (by decide +kernel :
    31001*2^378283 < 31000*3^238670) p
  rw [Nat.mul_left_comm y 31001, Nat.mul_left_comm y 31000] at b
  have c := Nat.lt_of_lt_of_le b a
  rw [← Nat.mul_assoc, ← Nat.mul_assoc 31000] at c
  exact Nat.lt_of_mul_lt_mul_right c

theorem obligaCorto {x y : Nat} (p : 31001*y < 31000*x) :
    y * 2^125743 < x * 3^79335 := by
  have b := Nat.mul_le_mul_left y (by decide +kernel :
    31000*2^125743 ≤ 31001*3^79335)
  rw [Nat.mul_left_comm y 31000, Nat.mul_left_comm y 31001] at b
  have a := Nat.mul_lt_mul_of_pos_right p (by decide +kernel : 0<3^79335)
  rw [Nat.mul_assoc, Nat.mul_assoc 31000] at a
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt b a)

theorem maximo {l m : Nat} (h : l+8≤521817) (u : 125743*m≤l) :
    m≤4 := by omega

def Cubre (N v e : Nat) := 2^164*N ≤ v*2^e

theorem hoja {N v e : Nat} (h : 2^32*N≤v*2^e) : Cubre N (2^132*v) e := by
  have q := Nat.mul_le_mul_left (2^132) h
  rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_assoc] at q
  exact q

-- El producto de las cotas se representa sin truncar en la escala común.
theorem paso {N T v r e s j w : Nat}
    (h : Cubre N v e) (m : 2^32*T≤r*2^s*N)
    (equiv : (r*v)*2^(s+e)=2^32*(w*2^j)) : Cubre T w j := by
  unfold Cubre at *
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2^32)
  calc
    _ = 2^164*(2^32*T) := by ac_rfl
    _ ≤ 2^164*(r*2^s*N) := Nat.mul_le_mul_left _ m
    _ = r*2^s*(2^164*N) := by ac_rfl
    _ ≤ r*2^s*(v*2^e) := Nat.mul_le_mul_left _ h
    _ = (r*v)*2^(s+e) := by rw [Nat.pow_add]; ac_rfl
    _ = _ := equiv

theorem suma {N M v w e : Nat} (a : Cubre N v e) (b : Cubre M w e) :
    Cubre (N+M) (v+w) e := by
  unfold Cubre at *
  rw [Nat.mul_add, Nat.add_mul]
  exact Nat.add_le_add a b

def Cupo (N l : Nat) := limite (N+2) l

theorem normalizar {l N v : Nat} (a : 276214≤l+8) (b : l+8≤521817)
    (h : Cubre N v (23715*l/100000)) :
    Cubre (Cupo N l) (25781*v+1) (23715*l/100000) := by
  let e := 23715*l/100000
  have f : 2^164*(l+51584)≤2^e := by
    apply Nat.le_trans (Nat.mul_le_mul_left (2^164) (show l+51584≤2^21 by omega))
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold e; omega)
  unfold Cubre at *
  unfold Cupo limite
  rw [show 25781*(N+2)+l+22=25781*N+(l+51584) by omega]
  rw [Nat.mul_add, Nat.mul_left_comm (2^164) 25781, Nat.add_mul, Nat.one_mul, Nat.mul_assoc 25781 v]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h) f

theorem holgura : 2049^593*2^100 < 2304^593 := by decide +kernel

theorem tabla {N v e t a : Nat} (h : Cubre N v e)
    (raiz : a^2500 ≤ 2^(80000+t%2500))
    (marca : v*2^e ≤ a*2^(132+t/2500)) :
    N^2500 ≤ 2^t := by
  have c := Nat.pow_le_pow_left (Nat.le_trans h marca) 2500
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at c
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (164*2500))
  apply Nat.le_trans c
  apply Nat.le_trans (Nat.mul_le_mul_right _ raiz)
  rw [← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem escalaGlobal {N L : Nat}
    (h : N^2500 ≤ 2^(237227*L/400)) :
    N^1000000 ≤ (2^L)^237227 := by
  have c := Nat.pow_le_pow_left h 400
  rw [← Nat.pow_mul,← Nat.pow_mul] at c
  rw [← Nat.pow_mul]
  apply Nat.le_trans c
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem despuesDelIntervalo {L : Nat} (h : 521818≤L) :
    (23715*(L-8)/100000+28)*1000000 ≤ L*237227 := by omega

theorem porVentanas {n H i l N : Nat}
    (hn : 0<n) (ruta : Llega n n (n+1) 0 0 H) (a : i≤H)
    (e : Primera n i) (sin : ¬Afin n i 1) (ini : 276214≤l+8)
    (al : n%2^i≤1024*2^(l+8)) (ba : 512*2^(l+8)<n%2^i)
    (cap : Cupo N l ≤ i → Interiores.Interiores n (n%2^i) l N)
    (num : Cupo N l ≤ 2^(l/3)) (sep : Separa) :
    2^65536 < Cupo N l ∧
    ∃ q≤i, 2^65536<q ∧ q+1≤Cupo N l ∧ ∃ p, Brecha (n%2^i) q p := by
  obtain ⟨q,qi,x,p,w⟩ := Enlace.obtener hn ruta a e sin al
    (sitioCorto (by omega : 512≤l) num ba) (fun t => Interiores.completar (cap t))
  have z := Nat.le_trans (Nat.le_trans x num) (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : l/3≤(l+8)/3))
  have d := excluye (by omega : 512≤l+8) ba w z (sep q p w.1 w.2.1)
  exact ⟨Nat.lt_of_lt_of_le d (Nat.le_trans (Nat.le_succ q) x),q,qi,d,x,p,w⟩

theorem cabe {N L : Nat} (m : 276214≤L)
    (n : N^1000000 ≤ (2^L)^237227) : N ≤ 2^((L-8)/3) := by
  apply Nat.le_of_not_gt
  intro h
  have w := Nat.pow_lt_pow_left h (by decide : 1000000 ≠ 0)
  apply Nat.not_lt_of_ge (Nat.le_trans n _) w
  rw [← Nat.pow_mul,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms tabla
#print axioms escalaGlobal
#print axioms despuesDelIntervalo
#print axioms porVentanas
#print axioms cabe
#print axioms antesDelLargo
#print axioms despuesDelLargo
#print axioms obligaCorto
#print axioms maximo
#print axioms hoja
#print axioms paso
#print axioms suma
#print axioms normalizar
#print axioms holgura
end Franjas.Itinerarios
