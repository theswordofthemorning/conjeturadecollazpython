/- Extremos de la frecuencia de cuatro en un intervalo arbitrario.
   Se explicitan las desigualdades que debe dar el recuento de códigos. -/
import PesoLocal
namespace Franjas.Frecuencia
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Umbral Cuenta Estrecha
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 140000

def tramo (g L : Nat) := 2^(g*L/10000)
def reserva (L : Nat) := 3*L/10000-21

theorem error {L : Nat} (h : 275985≤L) :
    1000000*L < 2^reserva L := by
  let p := reserva L
  have hp : 61≤p := by unfold p reserva; omega
  have z : 2^p = 2^49 * 2^(p-49) := by
    rw [←Nat.pow_add, Nat.add_sub_of_le (by omega : 49≤p)]
  have v : p-49 < 2^(p-49) := Nat.lt_two_pow_self
  change 1000000*L < 2^p
  rw [z]
  unfold p reserva at *
  omega

theorem margen {L g N : Nat} (h : 275985≤L) (m : 250≤g)
    (b : 2^reserva L*N≤tramo g L) :
    100000*((N+3)*L)<tramo g L := by
  have lt := error h
  have u := Nat.mul_le_mul_right L m
  have p : reserva L ≤ g*L/10000 := by unfold reserva; omega
  have t : 2^reserva L≤tramo g L := Nat.pow_le_pow_right (by decide) p
  have j := Nat.le_trans (Nat.mul_le_mul_right N (Nat.le_of_lt lt)) b
  rw [Nat.mul_assoc, Nat.mul_comm L N] at j
  rw [Nat.add_mul]
  omega

theorem presupuesto {L g N : Nat} (h : 275985≤L) (m : 250≤g)
    (b : N≤2^((g-3)*L/10000+20)) :
    100000*((N+3)*L)<tramo g L := by
  have s : g*L=(g-3)*L+3*L := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega : 3≤g)]
  apply margen h m
  apply Nat.le_trans (Nat.mul_le_mul_left _ b)
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold reserva; omega)

theorem muchas {E L D N M A C : Nat} (h : 275985≤L) (p : 0<C)
    (e : 100000*((N+3)*L)<D) (m : M*(L-1054)≤D)
    (b : C*E ≤ A*(M*L)+C*((N+2)*L)) :
    100000*C*E < (400*251*A+C)*D := by
  have f : 250*L ≤ 251*(L-1054) := by omega
  have u := Nat.mul_le_mul_left M f
  rw [Nat.mul_left_comm M, Nat.mul_left_comm M 251] at u
  have a : 250*(M*L)≤251*D := by omega
  have v : 100000*((N+2)*L)<D := by
    have := Nat.mul_le_mul_right L (by omega : N+2≤N+3)
    omega
  have k := Nat.mul_lt_mul_of_pos_left v p
  have l := Nat.mul_le_mul_left A a
  rw [Nat.mul_left_comm A,Nat.mul_left_comm A 251] at l
  rw [Nat.mul_left_comm C] at k
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc (400*251)]
  omega

theorem pocas {E L D N M A C : Nat} (h : 275985≤L) (p : 0<C) (t : A≤C)
    (e : 100000*((N+3)*L)<D) (m : D≤M*(L+1054)+2*L)
    (b : A*(M*L)≤C*E+A*(N*L)) :
    400*249*A*D < 100000*C*E+C*D := by
  have f : 249*(L+1054)≤250*L := by rw [Nat.mul_add]; omega
  have u := Nat.mul_le_mul_left M f
  rw [Nat.mul_left_comm M,Nat.mul_left_comm M 250] at u
  have a : 249*D≤250*(M*L)+498*L := by omega
  have v := Nat.mul_le_mul_left A a
  rw [Nat.mul_add,Nat.mul_left_comm A 249,Nat.mul_left_comm A 250,
    Nat.mul_left_comm A 498] at v
  have k := Nat.mul_lt_mul_of_pos_left e p
  rw [Nat.mul_left_comm C] at k
  have l := Nat.mul_le_mul_right ((N+3)*L) t
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_left_comm A 3] at l
  rw [Nat.add_mul] at k
  rw [Nat.mul_assoc,Nat.mul_assoc (100000)]
  omega

-- Seis saltos caben en 64 fechas, siete ya no. h es la cantidad de
-- saltos de once. La banda de los dos extremos da el intervalo de razón.
def admisible (s h : Nat) : Bool :=
  8*2^(8*s+3*h)<9*3^(5*s+2*h) && 8*3^(5*s+2*h)<9*2^(8*s+3*h)

theorem tabla64 : (List.range 8).all (fun s => (List.range (s+1)).all fun h =>
    !admisible s h || decide ((8*s+3*h<64) ↔ s≤6)) := by decide +kernel

theorem en64 {s h : Nat} (a : h≤s) (b : admisible s h) :
    8*s+3*h<64 ↔ s≤6 := by
  by_cases c : s<8
  · have t := List.all_eq_true.mp (List.all_eq_true.mp tabla64 s
      (List.mem_range.mpr c)) h (List.mem_range.mpr (by omega))
    simpa [b] using t
  omega

-- Siete visitas con extremos 0 y 14 y sin cuatro en 64 fechas.
theorem siete {a b u v w : Nat} (h : 0<a ∧ a<b ∧ b<u ∧ u<v ∧ v<w ∧ w<14) :
    (7≤u ∧ a+7≤v ∧ b+7≤w ∧ u+7≤14) ↔
    (u=7 ∧ a≤v-7 ∧ b≤w-7) := by omega

theorem cientoCinco :
    ((List.range 7).map fun d => ((List.range d).map fun c =>
      ((List.range (c+1)).map fun a =>
        ((List.range (d+1)).filter fun b => 0<a && a<b).length).sum).sum).sum = 105 :=
  by decide +kernel

#print axioms en64
#print axioms siete
#print axioms cientoCinco
#print axioms presupuesto
#print axioms muchas
#print axioms pocas
end Franjas.Frecuencia
