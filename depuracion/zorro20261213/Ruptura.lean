/- Tritonas y Vicuñas. La primera excepción a la marca de las seis
   y siete salidas admite una segunda condición de llegada. -/
import Orden

namespace Ruptura
open IgualdadIdentitaria Salidas QuinceMenos Intercambios Orden

theorem pasos (t : Nat) :
    iterar 11 (1052+2048*t) = 3*(125+243*t)+2 ∧
    iterar 11 (3*(1052+2048*t)+2) = 125+243*t := by
  have a := afin (k:=11) (r:=1052) (s:=6) (x:=377) (by decide +kernel) 1 t
  have b := afin (k:=11) (r:=3158) (s:=4) (x:=125) (by decide +kernel) 3 t
  change iterar 11 (1052+2048*t)=377+729*t at a
  change iterar 11 (3158+6144*t)=125+243*t at b
  rw [a,show 3*(1052+2048*t)+2=3158+6144*t by omega,b]
  omega

theorem once (t : Nat) : P (1052+2048*t) ↔ P (125+243*t) :=
  intercambia (pasos t).1 (pasos t).2

def Nueva (x : Nat) := ∃ k a : Nat, 2≤k ∧ x+1=3^k*a ∧ (2^k*a)%81=56
def Admite (x : Nat) := Marca x ∨ Nueva x

theorem marca_once {x t : Nat} (e : x=1052+2048*t) (dv : 3 ∣ x+1) : Nueva (125+243*t) := by
  exact ⟨2,14+27*t,by decide,by omega,by omega⟩

theorem conserva_nueva {x y j b : Nat} (hx : Nueva x)
    (e : x+1=2^j*b) (f : y+1=3^j*b) : Nueva y := by
  obtain ⟨k,a,hk,g,h⟩ := hx
  have cop : (3^k).Coprime (2^j) :=
    ((by decide : Nat.Coprime 3 2).pow_left k).pow_right j
  obtain ⟨c,hc⟩ := cop.dvd_of_dvd_mul_left (show 3^k ∣ 2^j*b from ⟨a,e.symm.trans g⟩)
  rw [hc,Nat.mul_left_comm] at e
  have eq := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<3)) (g.symm.trans e)
  refine ⟨k+j,c,by omega,?_,?_⟩
  · rw [f,hc,Nat.mul_left_comm,Nat.pow_add,Nat.mul_assoc]
  · rw [Nat.pow_add,Nat.mul_assoc,←eq,h]

theorem compara {i j a b : Nat} (e : 3^i*a=3^j*b) (h : ¬3 ∣ 2^i*a) : j≤i := by
  by_cases v : j≤i
  · exact v
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show i+1≤j by omega)
  rw [hd,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc] at e
  have g := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<3)) e
  rw [g,Nat.mul_left_comm] at h
  exact False.elim (h (Nat.dvd_mul_right _ _))

theorem disjuntas {x : Nat} (h : Nueva x) : ¬Marca x := by
  obtain ⟨k,a,_,e,f⟩ := h
  rintro ⟨j,b,g,hb⟩
  have eq := e.symm.trans g
  have q := compara eq (by omega)
  have q' := compara eq.symm (by omega)
  have t : j=k := by omega
  subst j
  have u := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<3)) eq
  subst b
  omega

theorem ejemplo : Marca 1052 ∧ Nueva 188 ∧ ¬Marca 188 ∧ (P 1052 ↔ P 188) := by
  have m : Nueva 188 := ⟨3,7,by decide,by decide,by decide⟩
  have h := transportar (y:=125) (r:=1) (b:=63) (by decide)
  obtain ⟨w,hw,e⟩ := h
  rw [show w=188 by omega] at e
  exact ⟨⟨4,13,by decide,by decide⟩,m,disjuntas m,(once 0).trans e⟩

def BordeOnce (x y : Nat) : Prop :=
  ∃ r, r≤2 ∧ 2^r ∣ y+1 ∧ 3^(10-r) ∣ x+1

private theorem factor (d : Nat) (h : d≤5) : 3^d ≤ 8*2^d := by
  have t : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem menor {z x b w j q r t : Nat}
    (az : z+1=2^j*q) (ax : x+1=3^j*q) (ay : 125+243*t+1=2^r*b) (aw : w+1=3^r*b)
    (e : x=1052+2048*t) (bound : j+r≤5) : w<z := by
  have base : 8*(2^r*b) < 3^j*q := by rw [←ay,←ax,e]; omega
  have h := Nat.mul_lt_mul_of_pos_left base (Nat.pow_pos (n:=r) (by decide : 0<3))
  have f := Nat.mul_le_mul_right q (factor (j+r) bound)
  rw [Nat.pow_add,Nat.pow_add] at f
  have cmp : 8*2^r*(w+1) < 8*2^r*(z+1) := by
    rw [aw,az]
    calc
      _ = 3^r*(8*(2^r*b)) := by ac_rfl
      _ < 3^r*(3^j*q) := h
      _ = 3^j*3^r*q := by ac_rfl
      _ ≤ 8*(2^j*2^r)*q := f
      _ = _ := by ac_rfl
  have lt := Nat.lt_of_mul_lt_mul_left cmp
  omega

theorem baja_once {z x j q t : Nat} (az : z+1=2^j*q) (ax : x+1=3^j*q)
    (p : 0<j → 3^(j+4) ∣ x+1) (dv : 3 ∣ x+1)
    (e : x=1052+2048*t) (h : ¬BordeOnce x (125+243*t)) :
    ∃ w, 0<w ∧ w<z ∧ Entrada w ∧ Nueva w ∧ (P x ↔ P w) := by
  obtain ⟨r,b,w,hr,ay,aw,hw,he,eq⟩ := recortar (show 0<125+243*t by omega) 2
    (by decide) (by change 9 ∣ 125+243*t+1; omega)
  have bound : j+r≤5 := by
    by_cases g : 6≤j+r
    · exfalso
      exact h ⟨r,hr,⟨b,ay⟩,Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 10-r≤j+4 by omega))
        (p (by omega))⟩
    omega
  refine ⟨w,hw,?_,he,conserva_nueva (marca_once e dv) ay aw,
    (show P x ↔ P (125+243*t) by rw [e]; exact once t).trans eq⟩
  exact menor az ax ay aw e bound

def Fila (x y : Nat) : Prop :=
    (∃ t, x=56+64*t ∧ y=8+9*t) ∨ (∃ t, x=108+128*t ∧ y=23+27*t) ∨
    (∃ t, x=1052+2048*t ∧ y=125+243*t)

theorem visita {x y : Nat} (h : Fila x y) (dv : 3 ∣ x+1) :
    (P x ↔ P y) ∧ ∃ w, 0<w ∧ Entrada w ∧ Admite w ∧ (P y ↔ P w) := by
  rcases h with ⟨t,e,rfl⟩|⟨t,e,rfl⟩|⟨t,e,rfl⟩
  · obtain ⟨r,b,w,_,ay,aw,hw,he,eq⟩ := recortar (show 0<8+9*t by omega) 2
      (by decide) (by change 9 ∣ 8+9*t+1; omega)
    exact ⟨by rw [e]; exact seis t,w,hw,he,Or.inl (conserva (marca_seis e dv) ay aw),eq⟩
  · obtain ⟨r,b,w,_,ay,aw,hw,he,eq⟩ := recortar (show 0<23+27*t by omega) 3
      (by decide) (by change 3 ∣ 23+27*t+1; omega)
    exact ⟨by rw [e]; exact siete t,w,hw,he,Or.inl (conserva (marca_siete t) ay aw),eq⟩
  · obtain ⟨r,b,w,_,ay,aw,hw,he,eq⟩ := recortar (show 0<125+243*t by omega) 2
      (by decide) (by change 9 ∣ 125+243*t+1; omega)
    exact ⟨by rw [e]; exact once t,w,hw,he,Or.inr (conserva_nueva (marca_once e dv) ay aw),eq⟩

def Resta (x : Nat) : Prop :=
  Pendiente x ∧ (∀ t, x=1052+2048*t → BordeOnce x (125+243*t)) ∧
  (∀ y, Fila x y → Admite x ∧ ¬Gana y)

theorem reduccion_once :
    Collatz ↔ ∀ x, 0<x → x%4=0 → 3 ∣ x+1 → Resta x → P x := by
  rw [Orden.reduccion]
  constructor
  · exact fun h x hx he dv g => h x hx he dv g.1
  intro h
  have admitidas : ∀ z, 0<z → Entrada z → Admite z → P z := by
    intro z
    induction z using Nat.strongRecOn with
    | ind z ih =>
      intro hz he hm
      obtain ⟨j,q,x,az,ax,hx,par,dv,p,e⟩ := salida hz he
      apply e.mpr
      by_cases f : x%4=2
      · exact Intercambios.fusion f
      by_cases g : Pendiente x
      · have m : Admite x := hm.elim (fun a => Or.inl (conserva a az ax))
          (fun a => Or.inr (conserva_nueva a az ax))
        by_cases bb : ∃ t, x=1052+2048*t ∧ ¬BordeOnce x (125+243*t)
        · obtain ⟨t,eq,b⟩ := bb
          obtain ⟨w,hw,lt,ew,mw,eq⟩ := baja_once az ax p dv eq b
          exact eq.mpr (ih w lt hw ew (Or.inr mw))
        by_cases gg : ∃ y, Fila x y ∧ Gana y
        · obtain ⟨y,hf,hg⟩ := gg
          exact (visita hf dv).1.mpr (por_fusion hg)
        exact h x hx (by omega) dv ⟨g,
          fun t e => Classical.byContradiction fun n => bb ⟨t,e,n⟩,
          fun y u => ⟨m,fun n => gg ⟨y,u,n⟩⟩⟩
      obtain ⟨w,hw,lt,ew,mw,eq⟩ := desciende az ax p dv g
      exact eq.mpr (ih w lt hw ew (Or.inl mw))
  intro x hx hp dv g
  by_cases e : ∃ y, Fila x y
  · obtain ⟨y,hy⟩ := e
    obtain ⟨a,w,hw,ew,mw,b⟩ := visita hy dv
    exact a.mpr (b.mpr (admitidas w hw ew mw))
  refine h x hx hp dv ⟨g,?_,fun y f => False.elim (e ⟨y,f⟩)⟩
  exact fun t b => False.elim (e ⟨_,Or.inr (Or.inr ⟨t,b,rfl⟩)⟩)

#print axioms visita
#print axioms reduccion_once
#print axioms pasos
#print axioms conserva_nueva
#print axioms disjuntas
#print axioms ejemplo
#print axioms baja_once
end Ruptura
