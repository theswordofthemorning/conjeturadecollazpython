/- Tritonas. El intercambio de doce pasos y una inducción por marcas. -/
import Ruptura
namespace TresMarcas
open IgualdadIdentitaria Salidas QuinceMenos Intercambios Orden

theorem pasos (t : Nat) :
    iterar 12 (740+4096*t) = 3*(44+243*t)+2 ∧
    iterar 12 (3*(740+4096*t)+2) = 44+243*t := by
  have a := afin (k:=12) (r:=740) (s:=6) (x:=134) (by decide +kernel) 1 t
  have b := afin (k:=12) (r:=2222) (s:=4) (x:=44) (by decide +kernel) 3 t
  change iterar 12 (740+4096*t)=134+729*t at a
  change iterar 12 (2222+12288*t)=44+243*t at b
  rw [a,show 3*(740+4096*t)+2=2222+12288*t by omega,b]
  omega

theorem doce (t : Nat) : P (740+4096*t) ↔ P (44+243*t) :=
  intercambia (pasos t).1 (pasos t).2

def Tercera (x : Nat) := ∃ k a : Nat, 2≤k ∧ x+1=3^k*a ∧ (2^k*a)%81=20

theorem marca {x t : Nat} (e : x=740+4096*t) (dv : 3 ∣ x+1) : Tercera (44+243*t) := by
  exact ⟨2,5+27*t,by decide,by omega,by omega⟩

theorem disjuntas {x : Nat} (h : Tercera x) : ¬Ruptura.Admite x := by
  obtain ⟨k,a,_,e,f⟩ := h
  rintro (⟨j,b,g,hb⟩|⟨j,b,_,g,hb⟩)
  all_goals
    have eq := e.symm.trans g
    have q := Ruptura.compara eq (by omega)
    have q' := Ruptura.compara eq.symm (by omega)
    have t : j=k := by omega
    subst j
    have u := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<3)) eq
    subst b
    omega

theorem ejemplo : Tercera 44 ∧ ¬Ruptura.Admite 44 ∧ (P 740 ↔ P 44) := by
  have m : Tercera 44 := ⟨2,5,by decide,by decide,by decide⟩
  exact ⟨m,disjuntas m,doce 0⟩

theorem conserva_tercera {x y j b : Nat} (hx : Tercera x)
    (e : x+1=2^j*b) (f : y+1=3^j*b) : Tercera y := by
  obtain ⟨k,a,hk,g,h⟩ := hx
  have cop : (3^k).Coprime (2^j) :=
    ((by decide : Nat.Coprime 3 2).pow_left k).pow_right j
  obtain ⟨c,hc⟩ := cop.dvd_of_dvd_mul_left (show 3^k ∣ 2^j*b from ⟨a,e.symm.trans g⟩)
  rw [hc,Nat.mul_left_comm] at e
  have eq := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<3)) (g.symm.trans e)
  refine ⟨k+j,c,by omega,?_,?_⟩
  · rw [f,hc,Nat.mul_left_comm,Nat.pow_add,Nat.mul_assoc]
  · rw [Nat.pow_add,Nat.mul_assoc,←eq,h]

inductive Clase where
  | m | n | o

def admite : Clase → Nat → Prop
  | .m => Marca
  | .n => Ruptura.Nueva
  | .o => Tercera

def peso : Clase → Nat
  | .m => 19
  | .n => 31
  | .o => 42

def Fila (x y : Nat) := Ruptura.Fila x y ∨ ∃ t, x=740+4096*t ∧ y=44+243*t

theorem visita {x y : Nat} (h : Fila x y) (dv : 3 ∣ x+1) :
    (P x ↔ P y) ∧ ∃ w a, 0<w ∧ Entrada w ∧ admite a w ∧ (P y ↔ P w) := by
  rcases h with g|⟨t,e,rfl⟩
  · obtain ⟨p,w,b,c,m,q⟩ := Ruptura.visita g dv
    rcases m with m|m
    · exact ⟨p,w,.m,b,c,m,q⟩
    · exact ⟨p,w,.n,b,c,m,q⟩
  obtain ⟨r,b,w,_,ay,aw,hw,he,eq⟩ := recortar (show 0<44+243*t by omega) 2
    (by decide) (by change 9 ∣ 44+243*t+1; omega)
  exact ⟨by rw [e]; exact doce t,w,.o,hw,he,conserva_tercera (marca e dv) ay aw,eq⟩

/-- Un movimiento por pasos impares comunes. -/
def Mueve (z x : Nat) := ∃ j q : Nat, z+1=2^j*q ∧ x+1=3^j*q

theorem transporta {y w : Nat} (e : Mueve y w) : P y ↔ P w := by
  obtain ⟨r,b,f,g⟩ := e
  obtain ⟨w',e',p⟩ := transportar f
  rwa [show w=w' by omega]

/-- Conservar una pregunta si algún representante de entrada no tiene
    ninguna salida de rango menor. Fuera de las filas se conservan todas. -/
def Queda (filas : Nat → Nat → Prop) (c : Clase → Nat) (x : Nat) : Prop :=
  ∀ y, filas x y → ¬Gana y ∧
    ∃ z a, 0<z ∧ Entrada z ∧ admite a z ∧ Mueve z x ∧
      ∀ w b, 0<w → Entrada w → admite b w → Mueve y w → c a*(z+1) ≤ c b*(w+1)

theorem general (filas : Nat → Nat → Prop)
    (llega : ∀ {x y}, filas x y → 3 ∣ x+1 →
      (P x ↔ P y) ∧ ∃ w a, 0<w ∧ Entrada w ∧ admite a w ∧ (P y ↔ P w))
    (c : Clase → Nat) :
    Collatz ↔ ∀ x, 0<x → x%4=0 → 3 ∣ x+1 → Queda filas c x → P x := by
  constructor
  · intro g x hx _ _ _
    exact identicos_trans ((llega_a_1_iff _).mp (g x hx))
      (identicos_symm ((llega_a_1_iff _).mp (g (3*x+2) (by omega))))
  intro h
  have sube : ∀ k z a, c a*(z+1)=k → 0<z → Entrada z → admite a z → P z := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro z a hk hz he ha
      obtain ⟨j,q,x,az,ax,hx,par,dv,_,e⟩ := salida hz he
      apply e.mpr
      by_cases f : x%4=2
      · exact Intercambios.fusion f
      apply Classical.byContradiction
      intro np
      apply np
      apply h x hx (by omega) dv
      intro y hf
      have eq := (llega hf dv).1
      refine ⟨fun p => np (eq.mpr (por_fusion p)),z,a,hz,he,ha,⟨j,q,az,ax⟩,?_⟩
      intro w b hw ew hb m
      rw [hk]
      exact Nat.le_of_not_gt (fun lt => np (eq.mpr ((transporta m).mpr
        (ih _ lt w b rfl hw ew hb))))
  apply Orden.reduccion.mpr
  intro x hx hp dv _
  by_cases e : ∃ y, filas x y
  · obtain ⟨y,hy⟩ := e
    obtain ⟨p,w,a,hw,ew,ha,q⟩ := llega hy dv
    exact p.mpr (q.mpr (sube _ w a rfl hw ew ha))
  exact h x hx hp dv (fun y g => False.elim (e ⟨y,g⟩))

abbrev Resta := Queda Fila

theorem reduccion (c : Clase → Nat) :
    Collatz ↔ ∀ x, 0<x → x%4=0 → 3 ∣ x+1 → Resta c x → P x :=
  general Fila visita c

theorem ponderada :
    Collatz ↔ ∀ x, 0<x → x%4=0 → 3 ∣ x+1 → Resta peso x → P x :=
  reduccion peso

/-- Intervalos abiertos que se obtienen al optimizar la densidad por pares.
    La identificación de la región de óptimos es una prueba escrita. -/
def Region (a b c : Nat) :=
  0<a ∧ 6561*a<4096*b ∧ 59049*b<98304*a ∧
  6561*a<4096*c ∧ 177147*c<393216*a ∧
  177147*b<131072*c ∧ 177147*c<262144*b

theorem minima : Region (peso .m) (peso .n) (peso .o) ∧
    ∀ a b c, Region a b c → 19≤a ∧ 31≤b ∧ 42≤c := by
  refine ⟨by unfold Region peso; decide +kernel,?_⟩
  intro a b c h
  unfold Region at h
  have e : 19≤a := by
    apply Nat.le_of_not_gt
    intro d
    have t : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨
        a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      omega
  omega

#print axioms minima
#print axioms pasos
#print axioms ejemplo
#print axioms visita
#print axioms general
#print axioms reduccion
#print axioms ponderada
end TresMarcas
