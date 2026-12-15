/- Gatas y Ratón. La primera visita próxima a 7/6 exige al menos
   47 entradas adicionales hasta una fusión equilibrada. -/
import UmbralUno
namespace Franjas.Umbral
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Una
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

-- Desde la visita a la marca obligada previa a H-4.
def descarta : Nat → Nat → Nat → Nat → Banda → Bool
  | 0,z,c,t,r => !(z==0 && c==2 && t==59 && r.1≤532)
  | k+1,z,c,t,r =>
    tapa z c r || (z≤4 && 0<c && [0,1].all fun a =>
      let j := indice z c a
      Una.fuera z c a || descarta k j (distancia z c a) (resto81 t a) (mover j a r))

def inicio (w : Casilla) : Bool :=
  w.t%3!=2 || 583<w.r.1 || w.r.2<583 || descarta 16 w.z w.c w.t (583,584)

set_option maxHeartbeats 200000000 in
theorem tabla16 : Una.filas.all inicio := by decide +kernel

def admite (d p : Nat) : Bool :=
  d==16 || 1000*2^d>1168*3^p || 1166*3^p>1064*2^d

theorem reloj : (List.range 43).all fun d =>
    (List.range (d+1)).all fun p => admite d p := by decide +kernel

theorem excluir {n h i k z c : Nat} {r : Banda} (hn : 500≤n)
    (l : Llega n n (n+1) 0 0 h) (a : i+k≤h)
    (f : En n i (Figura z c)) (d : Dentro n (iterar i n) r)
    (b : descarta k z c (iterar i n%81) r)
    (g : Punto81 n (i+k)) : False := by
  induction k generalizing i z c r with
  | zero =>
    rw [Nat.add_zero] at g
    have u := marcaFinal81 g
    unfold filaEn81 at u
    rw [leerFigura81 f] at u
    simp at u
    have v : r.1≤532 := Nat.le_of_mul_le_mul_right
      (Nat.le_trans d.1 g.2.2.1) (by omega : 0<n)
    simp [descarta,u.1,u.2.1,u.2.2,v] at b
  | succ k ih =>
    have lc := desplazar81 l i (by omega)
    rw [show h-i=h-(i+1)+1 by omega] at lc
    simp only [descarta,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at b
    rcases b with b|⟨⟨hz,hc⟩,b⟩
    · exact imposible hn (sellar hn f d b) lc
    have m : Marco n (T (iterar i n)) (T (iterar i (n+1))) := lc.1 1 (by omega)
    have v := b (iterar i n%2) (by simp; omega)
    simp only [dentroPaso f m,Bool.false_eq_true,false_or,←mod81] at v
    have f' := (forma hz hc f (marcha _) (marcha _) m).1
    have d' := cubre hn f' (marcha _) m d
    rw [show i+(k+1)=i+1+k by omega] at g
    rw [←(ultimo i n).1,←(ultimo i (n+1)).1,←(ultimo i n).2,←(ultimo i (n+1)).2] at f'
    rw [←(ultimo i n).1] at d' v
    exact ih (by omega) f' d' v g


theorem suma (d i n : Nat) : iterar (i+d) n = iterar d (iterar i n) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [←Nat.add_assoc,(ultimo (i+d) n).1,ih,(ultimo d _).1]

theorem fecha {n i d : Nat} (hn : 2^52≤n) (h : d≤42)
    (p : 1166*n≤1000*iterar i n) (q : 1000*iterar i n≤1167*n)
    (u : n≤iterar (i+d) n) (v : 500*iterar (i+d) n≤532*n) : d=16 := by
  rw [suma] at u v
  let x := iterar i n
  let b := peso d x
  have w := List.all_eq_true.mp (List.all_eq_true.mp reloj d (List.mem_range.mpr (by omega)))
    b (List.mem_range.mpr (Nat.lt_succ_of_le (pesoMax d x)))
  have a0 : 1000*2^d≤n := by
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have a1 : 1000*2^d≤1168*3^b := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<n)
    have r := Nat.le_trans (Nat.mul_le_mul_left (2^d) u) (visitante d x)
    calc
      _ = 1000*(2^d*n) := by rw [Nat.mul_assoc]
      _ ≤ 1000*(3^b*(x+2^d)) := Nat.mul_le_mul_left _ r
      _ = 3^b*(1000*(x+2^d)) := by ac_rfl
      _ ≤ 3^b*(1168*n) := Nat.mul_le_mul_left _ (by unfold x; omega)
      _ = _ := by ac_rfl
  have a2 : 1166*3^b≤1064*2^d := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<n)
    calc
      _ = 3^b*(1166*n) := by ac_rfl
      _ ≤ 3^b*(1000*x) := Nat.mul_le_mul_left _ p
      _ = 1000*(3^b*x) := by ac_rfl
      _ ≤ 1000*(2^d*iterar d x) := Nat.mul_le_mul_left _ (pendiente x d)
      _ = 2^d*(1000*iterar d x) := by ac_rfl
      _ ≤ 2^d*(1064*n) := Nat.mul_le_mul_left _ (by unfold x; omega)
      _ = _ := by ac_rfl
  simp [admite] at w
  omega

theorem plazo {n h i : Nat} (hn : 2^52≤n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (e : Primera n i)
    (p : 1166*n≤1000*iterar i n) (q : 1000*iterar i n≤1167*n) :
    i+47≤h := by
  have pos : 0<n := by omega
  obtain ⟨hi,t,_⟩ := datos pos l a e
  obtain ⟨j,m,b,_,jh,g,_,m0,u,_,v,_,f⟩ := prefijoUno pos l
  have ij : i≤j := by
    apply Nat.le_of_not_lt
    intro r
    apply e.2 j r
    have fw := f (n/2^j)
    rw [Nat.mod_add_div] at fw
    have z := Nat.mul_le_mul_right (n/2^j) (by omega : b≤2^j)
    have eq := Nat.mod_add_div n (2^j)
    exact ⟨j,Nat.le_refl _,1,by have := g.1; omega,_,by omega,by omega,fw⟩
  apply Nat.le_of_not_lt
  intro corta
  have d := fecha (i:=i) (d:=j-i) hn (by omega) p q
    (by rw [Nat.add_sub_of_le ij]; exact (l.1 j (by omega)).1)
    (by rw [Nat.add_sub_of_le ij]; exact g.2.2.1)
  obtain ⟨⟨w,hw,f,r,lw,uw⟩,_⟩ := g.2.2.2 i (by omega) (by omega)
  have test := List.all_eq_true.mp tabla16 w hw
  simp only [inicio,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at test
  have z : descarta 16 w.z w.c (iterar i n%81) (583,584) := by
    rw [r]
    rcases test with ((o|o)|o)|o
    · omega
    · have := Nat.mul_le_mul_right n (by omega : 584≤w.r.1); omega
    · have := Nat.mul_le_mul_right n (by omega : w.r.2≤582); omega
    exact o
  rw [show j=i+16 by omega] at g
  exact excluir (by omega) l (by omega : i+16≤h) f
    (by unfold Dentro; dsimp; omega) z g

#print axioms tabla16
#print axioms reloj
#print axioms plazo
end Franjas.Umbral
