/- Regresos entre apoyos de índice menor, en la misma componente. -/
import UnicoApoyoY
namespace InternoY
open Salidas AntecedentesY FibraRegreso InduccionImpares ApoyoOmitido
open TechoFuente RedHuellas TerminalesHuella RetornoElegido ComunRegreso

variable {m n w e v h H : Nat}

theorem cota (a : Perdido w m (2^(h+1)) H) (b : maximo h≤H) (g : Valor m e v) :
    ∃ l, w≤codigo l ∧ (9*l+3=3*(2^(e+2)*v) ∨ 9*l+3=6*(2^(e+2)*v)) := by
  obtain ⟨l,_,⟨⟨t,u⟩,_,_,p,_⟩⟩ := DosMenoresRegreso.dos (9*m+2)
  have y := BiyeccionRetorno.derecha.mp
    (show BiyeccionRetorno.Vuelta l (9*m+2) from ⟨p,t,u⟩)
  refine ⟨l,AntecedenteOmitido.orden a b y,?_⟩
  obtain ⟨r,f,z⟩ := RegresoTotal.caracterizacion.mp ⟨t,u⟩
  have x := OrdenRegreso.forma (UnicoApoyoY.derecho g) z
  unfold OrdenRegreso.Perfil OrdenRegreso.Segundo centro at x
  rw [Nat.mul_left_comm (2^(e+2))] at x
  have k := Nat.mul_le_mul_right v (Nat.two_pow_pos (e+2))
  have := g.2
  omega

theorem ramas (a : Perdido w m (2^(h+1)) H) (b : maximo h≤H) (g : Valor m e v)
    (p : Anterior (9*m+2) n) (x : n<w/2) :
    (27*n+8=4*(2^(e+2)*v) ∧ w≤9*n+2) ∨
    (27*n+8=8*(2^(e+2)*v) ∧ 4*w≤9*n) := by
  obtain ⟨l,u,y⟩ := cota a b g
  have z := necesaria (UnicoApoyoY.derecho g) p
  unfold Familias at z
  unfold codigo at u
  split at u <;> omega

theorem ocho (a : Perdido w m (2^(h+1)) H) (b : maximo h≤H)
    (p : Anterior (9*m+2) n) (x : n<w/2) : n%16=8 := by
  obtain ⟨e,v,g,_⟩ := CuentaRegreso.todos m
  have t := ramas a b g p x
  rw [Nat.pow_add,Nat.mul_comm (2^e),Nat.mul_assoc] at t
  omega

theorem hereda (a : Perdido w m (2^(h+1)) H) (b : maximo h≤H) (c : 13≤H)
    (p : Anterior (9*m+2) n) (x : n<w/2) : Perdido w n (2^(h+1)) H := by
  obtain ⟨t,r⟩ := p
  obtain ⟨_,_,_,_,u⟩ := TiempoRegreso.perdido a b
  have d := (u _ _ r).2
  obtain ⟨g,k,y,z⟩ := a
  obtain ⟨s,f⟩ := hay (a:=81*m+20) (by omega)
  have w1 : Red (2^(h+1)) H (81*m+20) s :=
    .hoja (l:=m) (by omega) (Or.inr rfl) ⟨0,by omega,f⟩
  have e : iterar t (81*n+20)=81*m+20 := by
    have i := r.2.1
    rw [show 9*(9*n+2)+2=81*n+20 by omega] at i
    omega
  have w2 : Red (2^(h+1)) H (81*n+20) s :=
    .hoja (l:=n) (by omega) (Or.inr rfl) ⟨t,by omega,by rw [e];exact f⟩
  exact ⟨g,x,y,z.unir (w1.unir w2.vuelta)⟩

#print axioms cota
#print axioms ramas
#print axioms ocho
#print axioms hereda
end InternoY
