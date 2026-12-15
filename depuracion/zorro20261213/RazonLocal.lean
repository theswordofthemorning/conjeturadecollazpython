/- Paso a la densidad conjunta y eliminación de la frecuencia.
   En la conclusión V y P cuentan fechas, sin redondear densidades. -/
import SolapeLocal
namespace Franjas.Parejas
open Frecuencia
set_option maxHeartbeats 5000000

theorem extremos {L g : Nat} (l : 275985≤L) (p : 250≤g) :
    100000*(L*(L+21)) < tramo g L := by
  have h := error l
  have v := Nat.mul_lt_mul_of_pos_right
    (by omega : 100000*L<2^reserva L) (by omega : 0<L+21)
  have w := Nat.mul_le_mul_left (2^reserva L) (by omega : L+21≤2^reserva L)
  rw [←Nat.pow_add] at w
  rw [Nat.mul_assoc] at v
  apply Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le v w)
  have := Nat.mul_le_mul_right L p
  exact Nat.pow_le_pow_right (by decide) (by unfold reserva; omega)

theorem sumarBordes {D L M Q S E R : Int} (l : 275985≤L)
    (m : D=M+L+21) (d : 100000*(L*(L+21))<D) (p : 0<D)
    (x : L*(Q-9*(L+21))≤S)
    (c : S≤M*E+D) (a : -L≤E)
    (b : 10000*(E+1)≤R*L+540000) :
    10000*Q < (R+2)*D := by
  have k := Int.mul_le_mul_of_nonneg_left a (by omega : 0≤L+21)
  rw [Int.mul_neg,Int.mul_comm (L+21) L] at k
  have v := Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt p)
  rw [Int.mul_assoc,Int.add_mul E,Int.one_mul,Int.add_mul,Int.mul_comm E D,
      Int.mul_assoc R,Int.mul_left_comm R L] at v
  have y := Int.mul_le_mul_of_nonneg_right l (Int.le_of_lt p)
  have u : D*E=M*E+(L+21)*E := by rw [m,Int.add_assoc M L,Int.add_mul]
  rw [Int.mul_sub,Int.mul_left_comm L 9] at x
  apply Int.lt_of_mul_lt_mul_left (a:=L) _ (by omega)
  rw [Int.mul_left_comm L 10000,Int.add_mul R,Int.mul_add,Int.mul_left_comm L 2]
  omega

theorem cota {X f : Nat → Int} {L g M b s K e R : Nat}
    (l : 275985≤L) (p : 250≤g) (t : g≤2374)
    (d : tramo g L=M+L+21) (x : X 0=0) (k : K+e≤52)
    (pasos : ∀ a j, a≤j → j≤tramo g L → X j-X a≤9*((j:Int)-a))
    (enlace : ∀ j<M, X (21+(L+j))-X (21+j) ≤ f j+e)
    (escala : b+g*L/10000=s+R*L/10000+K)
    (cuenta : suma (fun i => ((2^(f i+s).toNat : Nat) : Int)) M ≤ ↑(2^b*tramo g L : Nat)) :
    10000*X (tramo g L) < ((R:Int)-g+2)*tramo g L := by
  have u := deslizar d x pasos enlace
  have v := ponderada cuenta
  have h := extremos l p
  have z := Int.ofNat_lt.mpr h
  simp only [Int.natCast_mul,Int.natCast_add] at z
  have a := Nat.mul_le_mul_right L t
  have w : 0<tramo g L := Nat.two_pow_pos _
  apply sumarBordes (M:=M) (E:=(b:Int)-s+e) (L:=L) (by omega)
    (by omega) z (by omega) u
  · rw [Int.mul_add]; omega
  · omega
  rw [Int.sub_mul,←Int.natCast_mul,←Int.natCast_mul]
  omega

theorem razon2250 {V P D : Nat}
    (a : 30000*P+29*D < 20000*V) (b : 20000*P<10000*V+71*D) :
    271*P<171*V := by omega

theorem razon2374 {V P D : Nat}
    (a : 17*D<10000*P) (b : 10000*P<93*D)
    (c : 20000*P+53*D<10000*V) (d : 10000*V<20000*P+169*D) :
    17*V<203*P ∧ 239*P<93*V := by omega

theorem longitud2374 {L : Nat} (h : 640000≤L) :
    23735*L/100000+32 ≤ 2374*L/10000 := by omega

#print axioms extremos
#print axioms sumarBordes
#print axioms cota
#print axioms razon2250
#print axioms razon2374
#print axioms longitud2374
end Franjas.Parejas
