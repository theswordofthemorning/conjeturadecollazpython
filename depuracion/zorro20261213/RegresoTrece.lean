/- Las siete alturas anteriores también conservan las hojas al
   truncar el plazo restante por cero. -/
import RegresoQuinto
namespace RegresoTrece
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal IndiceTerminal
open RelojFuente FechasTerminales RetornoElegido InduccionImpares TechoFuente
open EtiquetasRegreso

variable {n s l d t H i h : Nat}

def prueba (h d v : Nat) :=
  let a := 2^(d+2)*v
  let F := 3^(d+2)*v
  decide (d≤maximo h → v%2=1 → (a%12=4 ∨ a%12=8) → F%4=3 →
    a≤54*2^(h+1) → (a≤6*2^(h+1) ∨ a%27=7 ∨ a%27=14) →
      a%12=8 ∧ F%8=3)

theorem tabla {v : Nat} (g : 13≤h) (u : h<20) (w : 6*h/5≤d+2)
    (y : d≤6*h/5) (o : v<28) : prueba h d v=true := by
  have p : (List.range' 13 7).all (fun a =>
      (List.range' (6*a/5-2) 3).all (fun b => (List.range 28).all (prueba a b)))=true := by
    decide +kernel
  have z := List.all_eq_true.mp p h (by rw [List.mem_range'];exact ⟨h-13,by omega,by omega⟩)
  have f := List.all_eq_true.mp z d (by rw [List.mem_range'];exact ⟨d-(6*h/5-2),by omega,by omega⟩)
  exact List.all_eq_true.mp f v (List.mem_range.mpr o)

theorem borde (q : Indice s l) (r : Reloj s n d) (a : codigo l/2<2^(h+1))
    (g : 13≤h) (u : h<20) (b : 6*h/5≤H) (f : H<d+3) :
    s=6*l+1 ∧ (18*n+13)%4=1 := by
  have m := techo q r a
  have k := Nat.le_trans m ((MaximoFuente.plazo h).mpr (by omega))
  obtain ⟨v,x,o,y⟩ := r
  have c := q.2.2
  have z : s+1≤54*2^(h+1) ∧
      (s+1≤6*2^(h+1) ∨ (s+1)%27=7 ∨ (s+1)%27=14) := by
    unfold codigo at a
    split at a <;> omega
  rw [x] at z
  have j := escala (j:=0) (h:=h) (by omega) z.1
  have p := tabla (v:=v) g u (by omega) k (by omega)
  unfold prueba at p
  dsimp only at p
  rw [decide_eq_true_eq] at p
  have w : s≠1 := by
    rw [Nat.pow_add,Nat.mul_comm (2^d),Nat.mul_assoc] at x
    omega
  have i := ((clase q.1).mp q.2.1).resolve_left w
  have := p m o (by omega) (by omega) z.1 z.2
  omega

theorem comprimir (q : Indice s l) (r : Reloj s n d) (p : Fuente n s)
    (a : codigo l/2<2^(h+1)) (g : 13≤h) (b : 6*h/5≤H)
    (w : Primero l (3*n+2) i) :
    Hojas H (9*l+2) t ↔ t=s ∨ Hojas (H-i) (27*n+20) t := by
  by_cases v : 20≤h
  · exact RegresoQuinto.comprimir q r p a v b w
  have y := Nat.le_trans (techo q r a) (Nat.le_trans ((MaximoFuente.plazo h).mpr (by omega)) b)
  refine RegresoQuinto.regla q r p y ?_ (fun z => (borde q r a g (by omega) b z).2) w
  intro c
  by_cases d1 : H<d+3
  · have := (borde q r a g (by omega) b d1).1;omega
  omega

theorem doce : Indice 131071 21845 ∧ Fuente 3587226 131071 ∧
    Reloj 131071 3587226 15 ∧ codigo 21845/2<2^13 ∧
    Primero 21845 10761680 18 ∧
    Hojas (14-18) 96855122 36320671 ∧ ¬Hojas 14 196607 36320671 := by
  have r : Reloj 131071 3587226 15 := ⟨1,by decide,by decide,by decide⟩
  have e : FinImpar 131071 (36*3587226+27) := ⟨17,1,by decide,by decide,by decide⟩
  have q : Indice 131071 21845 :=
    ⟨by decide,(clase (by decide)).mpr (Or.inr ⟨by decide,_,e,by decide⟩),by decide⟩
  obtain ⟨n,y⟩ := corresponde q.1 q.2.1 (by decide)
  have := TerminalesHuella.unico (FuenteTerminal.valor y).1 e
  rw [show n=3587226 by omega] at y
  have p : Primero 21845 10761680 18 :=
    ((fechas q r).resolve_left (fun h => by have := h.1;omega)).2
  refine ⟨q,y,r,by decide,p,⟨0,Nat.zero_le _,?_⟩,?_⟩
  · have a : Baja 96855122 64570081 := Or.inr (Or.inr (Or.inl ⟨by decide,by decide⟩))
    have b : Baja 64570081 48427561 := Or.inr (Or.inl ⟨by decide,by decide,by decide⟩)
    have c : Baja 48427561 36320671 := Or.inr (Or.inl ⟨by decide,by decide,by decide⟩)
    have f : FinImpar 36320671 275810103 := ⟨5,1135021,by decide,by decide,by decide⟩
    exact ⟨unir (uno a) (unir (uno b) (uno c)),
      (clase (by decide)).mpr (Or.inr ⟨by decide,_,f,by decide⟩)⟩
  intro a
  have t := (HojasFuente.prefijo (H:=14) (t:=36320671) q y r (by decide)).mp a
  omega

#print axioms doce
#print axioms tabla
#print axioms borde
#print axioms comprimir
end RegresoTrece
