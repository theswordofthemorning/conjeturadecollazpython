/- La identidad de hojas incluye el margen en que el regreso
   aún no ocurrió, para todo h≥20 al plazo de seis quintos. -/
import EtiquetasRegreso
namespace RegresoQuinto
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal IndiceTerminal
open RelojFuente FechasTerminales RetornoElegido InduccionImpares TechoFuente
open EtiquetasRegreso

variable {n s l d t H i h : Nat}

theorem margen (g : 20≤h) (b : 6*h/5≤H) (u : d≤maximo h) :
    d+1≤H ∧ (H<d+3 → h=29 ∧ (d=32 ∨ d=33)) := by
  unfold maximo at u
  repeat' first | split at u | omega

theorem borde (q : Indice s l) (r : Reloj s n d) (a : codigo l/2<2^(h+1))
    (g : 20≤h) (b : 6*h/5≤H) (v : H<d+3) :
    h=29 ∧ d=33 ∧ s=34359738367 ∧ (18*n+13)%4=1 := by
  obtain ⟨rfl,f⟩ := (margen g b (techo q r a)).2 v
  obtain ⟨u,x,o,y⟩ := r
  have w := q.2.2
  have z : s+1≤54*2^30 := by
    unfold codigo at a
    split at a <;> omega
  have t : u%3≠0 := by
    intro e
    rw [show u=3*(u/3) by omega,Nat.mul_left_comm] at x
    omega
  have un : u=1 := by
    have w1 := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 34≤d+2))
    have w2 : 2^34*u≤54*2^30 := by rw [x] at z;exact Nat.le_trans w1 z
    clear w1 x z y a w q
    omega
  subst u
  clear z t o a w q
  rcases f with rfl|rfl
  · have : 36*n+27=16677181699666569 := y
    clear y x
    omega
  have c : s+1=34359738368 := x
  have e : 36*n+27=50031545098999707 := y
  clear x y
  omega

theorem regla (q : Indice s l) (r : Reloj s n d) (p : Fuente n s)
    (c : d≤H) (y : s=3*l → d+1≤H) (m : H<d+3 → (18*n+13)%4=1)
    (w : Primero l (3*n+2) i) :
    Hojas H (9*l+2) t ↔ t=s ∨ Hojas (H-i) (27*n+20) t := by
  by_cases u : i≤H
  · exact despues q r p w u
  have z : Hojas (H-i) (27*n+20) t ↔ Hoja (27*n+20) t := by
    constructor
    · rintro ⟨j,f,o⟩
      rw [show j=0 by omega] at o
      exact o
    exact fun o => ⟨0,Nat.zero_le _,o⟩
  rw [z]
  rcases fechas q r with ⟨v,j⟩|⟨v,j⟩
  · have := (univoco w j).1
    exact dos q r p v (y v) (by omega)
  have := (univoco w j).1
  have o := m (by omega)
  rw [una q r p v c (by omega)]
  have e : T (18*n+13)=27*n+20 := by unfold T;split <;> omega
  rw [←e]
  refine or_congr Iff.rfl ⟨FechasTerminales.paso (impar (by omega)),fun m => ?_⟩
  exact Classical.byContradiction (fun l => unoCuatro o ⟨t,m,l⟩)

theorem comprimir (q : Indice s l) (r : Reloj s n d) (p : Fuente n s)
    (a : codigo l/2<2^(h+1)) (g : 20≤h) (b : 6*h/5≤H)
    (w : Primero l (3*n+2) i) :
    Hojas H (9*l+2) t ↔ t=s ∨ Hojas (H-i) (27*n+20) t := by
  have y := (margen g b (techo q r a)).1
  exact regla q r p (by omega) (fun _ => y) (fun z => (borde q r a g b z).2.2.2) w

#print axioms regla
#print axioms margen
#print axioms borde
#print axioms comprimir
end RegresoQuinto
