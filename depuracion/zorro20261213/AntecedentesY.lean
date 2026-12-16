/- Seis fórmulas lineales para determinar cuáles de los antecedentes
   de x_j tienen presentación y_k. -/
import TiempoRegreso
namespace AntecedentesY
open RegresoTotal TramoGeneral RetornoElegido FibraRegreso ComunRegreso OrdenRegreso

def Anterior (j k : Nat) := ∃ t, Primero (9*k+2) j t
def Familias (e q k : Nat) :=
  81*k+21=3*q ∨ 81*k+21=6*q ∨ 81*k+24=12*q ∨ 81*k+24=24*q ∨
  (0<e ∧ 81*k+36=72*q) ∨ 81*k+36=144*q

variable {j k l e v r b p a : Nat}

theorem quitar (h : Inicio (9*k+2) a p) (u : a+1=2^r*(3^(b+1)*v))
    (g : v%3≠0) : (p≤1 ∧ b=0) ∨ (p=2 ∧ b=1) := by
  obtain ⟨m,_,z⟩ := h
  have t : (2^r*v)%3≠0 := fun f => g (TerminalesHuella.tres f)
  rcases (show p=0 ∨ p=1 ∨ p=2 by omega) with rfl|rfl|rfl
  · cases b with
    | zero => omega
    | succ i =>
      rw [Nat.pow_add 3 i 2,Nat.mul_comm (3^i),Nat.mul_assoc,Nat.mul_left_comm] at u
      omega
  · cases b with
    | zero => omega
    | succ i =>
      rw [Nat.pow_add 3 i 2,Nat.mul_comm (3^i),Nat.mul_assoc,Nat.mul_left_comm] at u
      omega
  match b with
  | 0 =>
    change a+1=2^r*(3*v) at u
    rw [Nat.mul_left_comm] at u;omega
  | 1 => omega
  | i+2 =>
    rw [Nat.pow_add 3 i 3,Nat.mul_comm (3^i),Nat.mul_assoc,Nat.mul_left_comm] at u
    omega

theorem necesaria (w : Valor j e v) (z : Anterior j k) : Familias e (2^e*v) k := by
  obtain ⟨r,b,h⟩ := caracterizacion.mp z
  obtain ⟨i,g⟩ := Nat.exists_eq_add_of_le (FibraRegreso.limite h w).2
  obtain ⟨a,p,t,_,o,u,h,_,f⟩ := h
  have n : 36*j+9=3^(r+b)*(3^(i+1)*v) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,show r+b+(i+1)=e+2 by omega,
        Nat.pow_add,Nat.mul_comm (3^e),Nat.mul_assoc]
    have := w.1
    omega
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3) (n:=r+b)) (f.symm.trans n)
  rw [eq] at h
  have y := t.2.2
  unfold Familias
  rcases quitar t h w.2 with ⟨q,rfl⟩|⟨rfl,rfl⟩
  · change a+1=2^r*(3*v) at h
    rw [Nat.mul_left_comm] at h
    rcases (show r=e ∨ r=e+1 by omega) with x|x
    · rw [x] at h
      rcases (show p=0 ∨ p=1 by omega) with rfl|rfl <;> omega
    rw [x,Nat.pow_succ',Nat.mul_assoc] at h
    rcases (show p=0 ∨ p=1 by omega) with rfl|rfl <;> omega
  change a+1=2^r*(9*v) at h
  rw [Nat.mul_left_comm] at h
  rcases (show e=r ∨ e=r+1 by omega) with x|x
  · rw [x];omega
  rw [x,Nat.pow_succ',Nat.mul_assoc]
  omega

theorem forma (w : Valor j e v) (h : r+b=e) (o : b≤1) :
    Bloque (9*(2^r*v)-1) j r b := by
  have u : 0<v := by have := w.2;omega
  have t := Nat.mul_le_mul_right v (Nat.two_pow_pos r)
  have z : v%2=1 := by
    have m := congrArg (· % 2) w.1
    rw [Nat.mul_mod (3^e),show 3^e%2=1 by rw [Nat.pow_mod];simp] at m
    omega
  refine ⟨by omega,o,9*v,?_,by omega,?_⟩
  · rw [Nat.mul_left_comm (2^r) 9];omega
  rw [h,Nat.mul_left_comm]
  have := w.1
  omega

theorem suficiente (w : Valor j e v) (h : Familias e (2^e*v) k) : Anterior j k := by
  obtain ⟨a,g⟩ := extremos w
  have y : centro e v+1=3*(2^e*v) := by
    have u := w.2
    have t := Nat.mul_le_mul_right v (Nat.two_pow_pos e)
    unfold centro
    rw [Nat.mul_left_comm];omega
  have u := a.1
  have t := g.1
  rcases h with h|h|h|h|⟨x,h⟩|h
  · exact ⟨_,fecha (p:=0) ⟨by omega,u,by omega⟩ a⟩
  · exact ⟨_,fecha (p:=0) ⟨by omega,t,by omega⟩ g⟩
  · exact ⟨_,fecha (p:=1) ⟨by omega,u,by omega⟩ a⟩
  · exact ⟨_,fecha (p:=1) ⟨by omega,t,by omega⟩ g⟩
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    have f := forma (r:=i) (b:=1) w rfl (by omega)
    exact ⟨_,fecha (p:=2) ⟨by omega,f.1,by omega⟩ f⟩
  have f := forma (r:=e) (b:=0) w rfl (by omega)
  exact ⟨_,fecha (p:=2) ⟨by omega,f.1,by omega⟩ f⟩

theorem clasificacion (w : Valor j e v) : Anterior j k ↔ Familias e (2^e*v) k :=
  ⟨necesaria w,suficiente w⟩

theorem dos (p : Anterior j k) (q : Anterior j l) (u : k<l) :
    l=48*k+12 ∧ ∀ e v, Valor j e v → 27*k+7=2^e*v := by
  have y (e v : Nat) (w : Valor j e v) : l=48*k+12 ∧ 27*k+7=2^e*v := by
    have a := necesaria w p
    have b := necesaria w q
    unfold Familias at a b
    omega
  obtain ⟨e,v,w,_⟩ := CuentaRegreso.todos j
  exact ⟨(y e v w).1,fun f z a => (y f z a).2⟩

#print axioms quitar
#print axioms necesaria
#print axioms suficiente
#print axioms clasificacion
#print axioms dos
end AntecedentesY
