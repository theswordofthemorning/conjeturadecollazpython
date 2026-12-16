/- El regreso más largo a x_j tarda 6+ν₃(4j+1) pasos.
   En un apoyo perdido la cota es trece. -/
import DosMenoresRegreso
import AntecedenteOmitido
namespace TiempoRegreso
open RegresoTotal RetornoElegido TramoGeneral FibraRegreso ComunRegreso OrdenRegreso
open CuentaRegreso ApoyoOmitido TechoFuente

variable {j e v l t : Nat}

theorem maximo (g : Valor j e v) (z : Primero l j t) : t≤e+6 := by
  obtain ⟨r,b,w⟩ := caracterizacion.mp ⟨t,z⟩
  have h := (FibraRegreso.limite w g).2
  obtain ⟨a,p,i,u⟩ := w
  have y := (univoco z (fecha i u)).1
  have m := i.1
  by_cases q : r≤e
  · omega
  have c : r=e+1 := by omega
  have d : b=0 := by omega
  subst r b
  have f := (extremos g).2
  obtain ⟨_,_,x,h,_,n⟩ := u
  obtain ⟨_,_,y1,k,_,o⟩ := f
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3) (n:=e+1+0)) (n.symm.trans o)
  subst y1
  have a1 : a=2*centro e v+1 := by omega
  have a2 := i.2.2
  have r := residuos g
  by_cases w : p=2
  · subst p;omega
  omega

theorem alcanza (g : Valor j e v) : ∃ l, Primero l j (e+6) := by
  obtain ⟨l,a,p,i,u⟩ := construir (r:=e) (b:=0) g (by omega) (by omega)
  have t := fecha i u
  obtain ⟨_,_,x,h,_,n⟩ := u
  have y : 36*j+9=3^(e+0)*(9*v) := by
    have := g.1
    change 36*j+9=3^e*(9*v)
    rw [Nat.mul_left_comm]
    omega
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3) (n:=e+0)) (n.symm.trans y)
  rw [eq,Nat.mul_left_comm] at h
  obtain ⟨m,_,f⟩ := i
  have s : p=2 := by
    rcases (show p=0 ∨ p=1 ∨ p=2 by omega) with rfl|rfl|rfl <;> omega
  rw [show 2*p+(e+2)=e+6 by omega] at t
  exact ⟨l,t⟩

theorem perdido {m h H k : Nat} (a : Perdido k m (2^(h+1)) H)
    (b : TechoFuente.maximo h≤H) :
    ∃ e, e≤5 ∧ Cuenta (9*m+2) (7+2*e) ∧ (∃ l, Primero l (9*m+2) (e+8)) ∧
      ∀ l t, Primero l (9*m+2) t → t≤e+8 ∧ t≤13 := by
  obtain ⟨e,v,w,_⟩ := CuentaRegreso.todos m
  have u : e≤5 := by
    by_cases f : e≤5
    · exact f
    have y := AntecedenteOmitido.limite a b
    have z := w.1
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6≤e)
    rw [Nat.pow_add,Nat.mul_assoc] at z
    omega
  have z : Valor (9*m+2) (e+2) v := by
    refine ⟨?_,w.2⟩
    rw [Nat.pow_add,Nat.mul_comm (3^e),Nat.mul_assoc]
    have := w.1
    omega
  refine ⟨e,u,CuentaRegreso.derecha w,alcanza z,?_⟩
  intro l t p
  have := maximo z p
  omega

theorem exterior {m h H k u w : Nat} (a : Perdido k m (2^(h+1)) H)
    (b : TechoFuente.maximo h≤H) (g : 2^(h+1)≤k)
    (p : DosMenoresRegreso.Par (9*m+2) u w) :
    2^(h+1)≤w ∧ ∀ l t, Primero l (9*m+2) t → l<2^(h+1) → l=u := by
  obtain ⟨r,_,_,x,_,d,q⟩ := p
  have y := BiyeccionRetorno.derecha.mp
    (show BiyeccionRetorno.Vuelta u (9*m+2) from ⟨x,r⟩)
  have f := AntecedenteOmitido.orden a b y
  have z : k≤2*u := by unfold InduccionImpares.codigo at f;split at f <;> omega
  refine ⟨by omega,?_⟩
  intro l t c e
  have := q l t c
  omega

#print axioms exterior
#print axioms maximo
#print axioms alcanza
#print axioms perdido
end TiempoRegreso
