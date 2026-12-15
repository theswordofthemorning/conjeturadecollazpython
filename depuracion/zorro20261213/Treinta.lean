/- Tritonas. Intercambios hasta doce pasos. En una fila (l,r,y,d), d es
   el número de entradas impares del segundo recorrido. -/
import TresMarcas

namespace TresMarcas.Treinta
open IgualdadIdentitaria Salidas QuinceMenos Intercambios Orden

abbrev Dato := Nat × Nat × Nat × Nat
def datos : List Dato := [
  (6,56,8,1), (7,108,23,2), (8,216,23,2), (9,220,35,3),
  (9,264,14,2), (9,428,68,3), (10,100,8,3), (10,856,68,3),
  (10,892,212,4), (10,972,77,3), (11,200,8,3), (11,420,50,4),
  (11,1032,41,3), (11,1052,125,4), (11,1708,203,4), (11,1944,77,3),
  (11,2012,239,4), (12,380,68,5), (12,588,35,4), (12,740,44,4),
  (12,840,50,4), (12,1160,23,3), (12,1768,35,3), (12,1948,347,5),
  (12,2508,149,4), (12,2660,158,4), (12,3116,185,4), (12,3416,203,4),
  (12,3420,203,4), (12,3488,23,2)]

def restos (d y : Nat) : Bool :=
  (y+1)%9==6 || (y+1)%27==9 ||
    (4≤d && ((y+1)%729==126 || (y+1)%729==45))

def valida : Dato → Bool
  | (l,r,y,d) =>
    0<y && 1≤d &&
    iterar l r == 3*y+2 && Reinicios.peso l r == d+2 &&
    iterar l (3*r+2) == y && Reinicios.peso l (3*r+2) == d &&
    (List.range 3).all (fun i =>
      (r+2^l*i+1)%3 != 0 || restos d (y+3^(d+1)*i))

set_option maxHeartbeats 3000000 in
theorem control : datos.all valida = true := by decide +kernel

theorem extiende {d x y t : Nat} (hd : 1≤d) (g : restos d x)
    (e : y=x+3^(d+2)*t) : 3 ∣ y+1 ∧ ∃ a, admite a y := by
  have a : 27 ∣ 3^(d+2)*t :=
    Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (show 3≤d+2 by omega)) _
  simp only [restos,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  rcases g with (h|h)|⟨b,h⟩
  · exact ⟨by omega,.m,1,(y+1)/3,by omega,by omega⟩
  · exact ⟨by omega,.m,2,(y+1)/9,by omega,by omega⟩
  have z : 729 ∣ 3^(d+2)*t :=
    Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (show 6≤d+2 by omega)) _
  rcases h with h|h
  · exact ⟨by omega,.n,2,(y+1)/9,by decide,by omega,by omega⟩
  · exact ⟨by omega,.o,2,(y+1)/9,by decide,by omega,by omega⟩

def Filas (x y : Nat) :=
  ∃ l r v d t, (l,r,v,d) ∈ datos ∧ x=r+2^l*t ∧ y=v+3^(d+1)*t

theorem llegaMoviendo {x y : Nat} (fila : Filas x y) (dv : 3 ∣ x+1) :
    (P x ↔ P y) ∧ ∃ w a, 0<w ∧ Entrada w ∧ admite a w ∧ Mueve y w ∧ (P y ↔ P w) := by
  obtain ⟨l,r,v,d,t,b,rfl,rfl⟩ := fila
  have h := List.all_eq_true.mp control _ b
  simp only [valida,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hv,hd⟩,a⟩,p⟩,c⟩,q⟩,s⟩ := h
  constructor
  · apply intercambia (h:=l)
    · have u := afin (k:=l) (r:=r) ⟨a,p⟩ 1 t
      rw [Nat.mul_one,Nat.mul_one,Nat.pow_succ',Nat.mul_assoc 3] at u
      rw [u,Nat.mul_add]
      omega
    · have u := afin (k:=l) (r:=3*r+2) ⟨c,q⟩ 3 t
      rw [show 3*(r+2^l*t)+2=3*r+2+2^l*3*t by
        rw [Nat.mul_add,Nat.mul_left_comm 3 (2^l),←Nat.mul_assoc (2^l)]; omega]
      rw [u,Nat.pow_succ]
  have test := List.all_eq_true.mp s (t%3) (List.mem_range.mpr (by omega))
  have dv' : (r+2^l*(t%3)+1)%3=0 := by
    have := Nat.mod_eq_zero_of_dvd dv
    rw [Nat.add_mod, Nat.add_mod r, Nat.mul_mod] at this
    rwa [Nat.add_mod, Nat.add_mod r, Nat.mul_mod, Nat.mod_mod t]
  simp only [dv',bne_self_eq_false,Bool.false_or] at test
  obtain ⟨g,a,m⟩ := extiende (y:=v+3^(d+1)*t) (t:=t/3) hd test (by
    rw [Nat.pow_succ _ (d+1),Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add,
        Nat.mod_add_div])
  obtain ⟨i,b,w,ay,_,aw,hw,par,eq⟩ := par_siguiente (show 0<v+3^(d+1)*t by omega)
  have u : 3 ∣ w+1 := by
    cases i with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at ay aw; omega
    | succ i => rw [aw,Nat.pow_succ',Nat.mul_assoc]; exact Nat.dvd_mul_right _ _
  refine ⟨w,a,hw,⟨u,Or.inl par⟩,?_,⟨i,b,ay,aw⟩,eq⟩
  cases a with
  | m => exact conserva m ay aw
  | n => exact Ruptura.conserva_nueva m ay aw
  | o => exact conserva_tercera m ay aw

theorem llega {x y : Nat} (fila : Filas x y) (dv : 3 ∣ x+1) :
    (P x ↔ P y) ∧ ∃ w a, 0<w ∧ Entrada w ∧ admite a w ∧ (P y ↔ P w) := by
  obtain ⟨p,w,a,hw,ew,ha,_,q⟩ := llegaMoviendo fila dv
  exact ⟨p,w,a,hw,ew,ha,q⟩

def costes : Clase → Nat
  | .m => 13
  | .n => 21
  | .o => 43

def Region (a b c : Nat) :=
  0<a ∧ 6561*a<4096*b ∧ 19683*b<32768*a ∧
  1594323*a<524288*c ∧ 19683*c<65536*a ∧
  531441*b<262144*c ∧ 59049*c<131072*b

theorem minima : Region (costes .m) (costes .n) (costes .o) ∧
    ∀ a b c, Region a b c → 13≤a ∧ 21≤b ∧ 43≤c := by
  refine ⟨by unfold Region costes; decide +kernel,?_⟩
  intro a b c h
  unfold Region at h
  have e : 13≤a := by
    apply Nat.le_of_not_gt
    intro d
    have t : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨
        a=10 ∨ a=11 ∨ a=12 := by omega
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  omega

theorem reduccion :
    Collatz ↔ ∀ x, 0<x → x%4=0 → 3 ∣ x+1 → Queda Filas costes x → P x :=
  general Filas llega costes

#print axioms minima
#print axioms control
#print axioms llegaMoviendo
#print axioms llega
#print axioms reduccion
end TresMarcas.Treinta
