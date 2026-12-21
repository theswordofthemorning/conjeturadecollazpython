import RelojDoble
import VueltaVecina
import Mathlib.Tactic.Ring

/- Codex B. En el tramo final de m+2 impares, la última llegada
   en m pasos se lee como una trayectoria del mapa 3M-1.
   El complemento recorre k pasos pares e impone un resto pequeño. -/
namespace CodexBReflejo
open Salidas Reinicios ReflejoUnos UnSigno

theorem vuelta {m k x v : Nat} (p : peso m x=m)
    (e : peso m v+k=m) (f : iterar m v=iterar m x) :
    ∃ M, vuelve m k M ∧ v+M=3^k*(x+1) := by
  induction m generalizing k x v with
  | zero =>
    simp only [peso,iterar] at *
    subst v
    have : k=0 := by omega
    exact ⟨1,by simp [vuelve,UltimoImpar.seguir, UltimoImpar.imp,this],by simp [this]⟩
  | succ m ih =>
    rw [peso] at p e
    have t:=UltimoImpar.tope m (T x)
    have l:=UltimoImpar.tope m (T v)
    have hx : x%2=1 := by omega
    let r:=m-peso m (T v)
    obtain ⟨N,b,d⟩:=ih (k:=r) (x:=T x) (v:=T v) (by omega) (by unfold r; omega) f
    obtain ⟨i,j,_⟩:=rango b
    have g:=BandasLibres.retrocede (h:=r) (U:=v) hx ⟨N,i,j,d⟩
    rw [show r+1-v%2=k by unfold r; omega] at g
    obtain ⟨M,_,_,a⟩:=g
    obtain ⟨u,q⟩:=avance hx a
    have z : r+1=k+M%2 := by unfold r; omega
    have s : UltimoImpar.F M=N := Nat.add_left_cancel ((q r z).trans d.symm)
    exact ⟨M,(ReflejoUnos.paso m k M).mpr ⟨r,z,by rw [s];exact b⟩,a⟩

theorem dentro {m k x v M : Nat} (p : peso m x=m)
    (r : vuelve m k M) (e : v+M=3^k*(x+1)) :
    iterar m v=iterar m x ∧ peso m v+k=m := by
  induction m generalizing k x v M with
  | zero =>
    simp only [vuelve,UltimoImpar.seguir,UltimoImpar.imp,List.length_nil] at r
    simp [r.1,show k=0 by omega] at e
    simp [peso,iterar,e,show k=0 by omega]
  | succ m ih =>
    rw [peso] at p
    have := UltimoImpar.tope m (T x)
    obtain ⟨g,t,a⟩:=(ReflejoUnos.paso m k M).mp r
    obtain ⟨i,l⟩:=avance (Z:=x) (by omega) e
    obtain ⟨u,w⟩:=ih (x:=T x) (v:=T v) (by omega) a (l g t)
    exact ⟨u,by rw [peso];omega⟩

theorem bajo (j v : Nat) : 3^peso j v*(v+1) ≤ 2^j*(iterar j v+1) := by
  induction j generalizing v with
  | zero => simp [peso,iterar]
  | succ j ih =>
    have h : 3^(v%2)*(v+1) ≤ 2*(T v+1) := by
      rcases Nat.mod_two_eq_zero_or_one v with a|a <;> simp [T,a] <;> omega
    rw [peso,iterar,Nat.pow_add,Nat.pow_succ,Nat.mul_comm (3^(v%2)),Nat.mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ h) ?_
    have b:=Nat.mul_le_mul_left 2 (ih (T v))
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using b

theorem resto {m q a z u : Nat} (p : peso m (a+9*z)=m)
    (f : iterar (q+m) u=iterar m (a+9*z))
    (h : peso (q+m) u=m+2) (i : u%2=1) :
    ∃ b k M, u=b+2^q*z ∧ b%2=1 ∧ 9*(b+1)≤2^q*(a+1) ∧
      peso q b=2+k ∧ vuelve m k M ∧ iterar q b+M=3^k*(a+1) := by
  have e:=bajo (q+m) u
  rw [f,h,Nat.pow_add 2] at e
  rw [Nat.mul_assoc (2^q)] at e
  have d:=Nat.le_trans e (Nat.mul_le_mul_left (2^q) (FranjaPalabras.ultimo (a+9*z) m))
  rw [Nat.pow_add 3,Nat.mul_assoc,Nat.mul_left_comm (2^q)] at d
  have du : 9*(u+1) ≤ 2^q*(a+9*z+1) := Nat.le_of_mul_le_mul_left d (Nat.pow_pos (by decide : 0<3))
  rw [IntervaloVisita.suma] at h
  rw [sumar] at f
  have hq:=UltimoImpar.tope q u
  have hm:=UltimoImpar.tope m (iterar q u)
  let k:=peso q u-2
  have eq : peso q u=2+k := by unfold k; omega
  obtain ⟨M,b,c⟩:=vuelta (k:=k) p (by omega) f
  have hi : M ≤ 3^k := Nat.le_trans (rango b).2.1 (Nat.pow_le_pow_left (by decide) k)
  have inf : 2^q*z ≤ u := by
    by_contra! hbad
    have small:=FranjaPalabras.estricta q u z hbad
    rw [eq,Nat.pow_add] at small
    rw [show 3^k*(a+9*z+1)=3^k*a+3^2*3^k*z+3^k by ring] at c
    omega
  let v:=u-2^q*z
  have eu : u=v+2^q*z := by unfold v; omega
  have ev : v%2=1 := by
    obtain ⟨j,r⟩:=Nat.exists_eq_succ_of_ne_zero (show q≠0 by omega)
    rw [r,Nat.pow_succ',Nat.mul_assoc] at eu
    omega
  rw [eu,(alzar q v z).2] at eq
  rw [eu,(alzar q v z).1,eq,Nat.pow_add] at c
  rw [show 3^k*(a+9*z+1)=3^k*(a+1)+3^2*3^k*z by ring] at c
  rw [eu,show 2^q*(a+9*z+1)=2^q*(a+1)+9*(2^q*z) by ring] at du
  exact ⟨v,k,M,eu,ev,by omega,eq,b,by omega⟩

theorem exacta {x m u : Nat} (e : x+1=2^m*u) (h : 2≤m)
    (g : peso m x=m) (p : iterar m x%4=0) :
    visita x (iterar (m+2) x) ∧ (visita x (iterar (m+1) x) ↔ visita x (iterar m x)) := by
  have d:=VueltaVecina.escalon e (h:=0) (Nat.zero_le _)
  have c:=VueltaVecina.escalon e (h:=1) (by omega)
  simp only [Nat.pow_zero,Nat.add_sub_cancel,Nat.sub_zero] at d
  rw [show x+1-2^1=x-1 by omega] at c
  rw [show 3^m=3*3^(m-1) by
         conv => lhs; rw [show m=m-1+1 by omega,Nat.pow_succ']] at d
  rw [Nat.mul_assoc] at d
  have b:= (RelojDoble.crece g).2 h
  have z : 1<x := by
    have t : 4≤2^m := Nat.pow_le_pow_right (by decide : 0<2) h
    have n : 1≤u := by by_contra! hn;rw [show u=0 by omega,Nat.mul_zero] at e;omega
    have :=Nat.mul_le_mul_left (2^m) n
    rw [Nat.mul_one] at this
    omega
  constructor
  · refine ⟨x-1,by omega,by omega,m+2,?_⟩
    rw [sumar,sumar (n:=x)]
    exact (VueltaVecina.dos p (by omega)).symm
  · rw [sumar]
    exact RelojDoble.par (by omega) (by omega) b

#print axioms vuelta
#print axioms dentro
#print axioms bajo
#print axioms resto
#print axioms exacta
end CodexBReflejo
