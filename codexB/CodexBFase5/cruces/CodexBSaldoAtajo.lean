import CodexBClaseReloj
import CodexBUveReal

/- Codex B · Lectura de la casilla en cualquier encuentro concreto,
   tanto en el mapa clásico como en el atajo. -/
namespace CodexBSaldoAtajo
open Hienas CodexBSaldoRelativo CodexBDensidadGao
open Salidas Reinicios
variable {k l x y z m c i r d : ℕ}

theorem cualquier (p : Coherente z c m) (u : Casilla z c m r i x)
    (v : C^[k] x=C^[l] z) : En z c m r i x k l := by
  obtain ⟨a,b,h⟩ := u
  obtain ⟨e,t⟩ := sigue h k
  rw [Nat.add_comm a k] at e t
  have g : C^[k+a] x=C^[l+a] z := by
    rw [Nat.add_comm k,Nat.add_comm l,Function.iterate_add_apply,Function.iterate_add_apply,v]
  have s := t.trans ((p (b+k) (l+a) (e.symm.trans g)).add_left r)
  rw [CodexBDensidadGao.suma,CodexBDensidadGao.suma,v,←add_assoc,←add_assoc] at s
  exact ⟨v,Nat.ModEq.add_right_cancel' _ s⟩

theorem par (d x : ℕ) (p : x%2=0) :
    saldo c (d+1) x=1+saldo c d (T x) := by
  rw [CodexBDensidadGao.uno,cobra,ite_eq_left p,C_par p,T,ite_eq_left p]

theorem impar (d x : ℕ) (p : x%2=1) :
    saldo c (d+2) x=c+(1+saldo c d (T x)) := by
  have t : x%2≠0 := by omega
  rw [CodexBDensidadGao.uno,cobra,ite_eq_right t,C_impar p,
    CodexBDensidadGao.uno,cobra,ite_eq_left (by omega),C_par (by omega),T,ite_eq_right t]

theorem cuenta (c d x : ℕ) : saldo c (d+peso d x) x=d+c*peso d x := by
  induction d generalizing x with
  | zero => simp [peso,cero]
  | succ d ih =>
    rw [peso]
    rcases Nat.mod_two_eq_zero_or_one x with e|e
    · rw [e,zero_add,show d+1+peso d (T x)=d+peso d (T x)+1 by omega,par _ _ e,ih]
      omega
    rw [e,show d+1+(1+peso d (T x))=d+peso d (T x)+2 by omega,impar _ _ e,ih]
    ring

theorem mapa (d x : ℕ) : C^[d+peso d x] x=iterar d x := by
  rw [←avance,CodexBUveReal.atajo]

theorem atajo (p : Coherente z c m) (e : iterar k x=iterar l z) :
    Casilla z c m r i x ↔ i+(k+c*peso k x) ≡ r+(l+c*peso l z) [MOD m] := by
  have v : C^[k+peso k x] x=C^[l+peso l z] z := by rw [mapa,mapa,e]
  rw [←cuenta,←cuenta]
  exact ⟨fun t=>(cualquier p t v).2,fun t=>⟨_,_,v,t⟩⟩

theorem mismo (e : iterar d x=iterar d z) (w : peso d x=peso d z) (c m : ℕ) :
    Casilla z c m 0 0 x :=
  ⟨d+peso d x,d+peso d z,by rw [mapa,mapa,e],by rw [cuenta,cuenta,w]⟩

end CodexBSaldoAtajo
#print axioms CodexBSaldoAtajo.cualquier
#print axioms CodexBSaldoAtajo.cuenta
#print axioms CodexBSaldoAtajo.atajo
#print axioms CodexBSaldoAtajo.mismo
