/- La misma diferencia después de cualquier prefijo inicial compartido.
   Se fija cuántos bits extra bastan para una progresión de reducciones. -/
import DosPorCifra
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 1800000
attribute [local irreducible] iterar peso T

theorem elegirCifra (a b c L : Nat) (u : c%2=1) :
    ∃ w, w<2^L ∧ ∀ z, (a+c*(w+2^L*z))%2^L=b%2^L := by
  obtain ⟨t,v,e⟩ := ajustar a b c L u
  refine ⟨t%2^L,Nat.mod_lt _ (Nat.two_pow_pos L),?_⟩
  intro z
  rw [Nat.mul_add,Nat.mul_left_comm c (2^L),←Nat.add_assoc,Nat.add_mul_mod_self_left,
      Nat.add_mod,Nat.mul_mod_mod,←Nat.add_mod,e,Nat.add_mul_mod_self_left]

theorem enPrefijo (m h q k : Nat) (u : q%2=1) (p : 0<k) (l : 3^peso h m≤2^k) :
    ∃ w, w<2^(2*k+2) ∧ ∀ z,
      let b := m+2^h*(q*(w+2^(2*k+2)*z))
      ReuneIgual (h+(2*k+2)) b (b+2^h) := by
  let D := 3^peso h m
  have o : D%2=1 := imparTres _
  obtain ⟨x,_,v⟩ := dosPorCifra k D p l
  obtain ⟨w,e,f⟩ := elegirCifra (iterar h m) x (D*q) (2*k+2)
    (by rw [Nat.mul_mod,o,u])
  refine ⟨w,e,?_⟩
  intro z
  let a := q*(w+2^(2*k+2)*z)
  have c : (iterar h m+D*a)%2^(2*k+2)=x%2^(2*k+2) := by
    unfold a
    rw [←Nat.mul_assoc]
    exact f z
  have r := mismaDiferencia (Y:=iterar h m+D*a+D) v (by omega) c
  change ReuneIgual _ (m+2^h*a) (m+2^h*a+2^h)
  unfold ReuneIgual
  rw [show m+2^h*a+2^h=m+2^h*(a+1) by rw [Nat.mul_succ,Nat.add_assoc],
      Salidas.sumar,Salidas.sumar h _ (m+2^h*(a+1)),sumaPesos,sumaPesos h _ (m+2^h*(a+1)),
      (alzar h m a).1,(alzar h m a).2,(alzar h m (a+1)).1,(alzar h m (a+1)).2,
      Nat.mul_succ,←Nat.add_assoc]
  exact ⟨r.1,congrArg (peso h m+·) r.2⟩

theorem cadaPrefijo (r h k : Nat) (p : 0<k) (l : 3^peso h r≤2^k) :
    ∃ i, 1≤i ∧ i≤2^(2*k+2) ∧ Directa (r+9*2^h*i) (h+(2*k+2)) := by
  let m := r+2^h*8
  obtain ⟨w,e,f⟩ := enPrefijo m h 9 k (by decide) p (by
    unfold m
    rw [(alzar h r 8).2]
    exact l)
  refine ⟨w+1,by omega,by omega,m+2^h*(9*w),9*2^(h+(2*k+2)),h+(2*k+2),?_,?_⟩
  · intro t
    have := Nat.two_pow_pos h
    unfold m
    rw [Nat.mul_succ (9*2^h) w,Nat.mul_left_comm (2^h) 9,Nat.mul_assoc 9 (2^h) w] <;> omega
  intro t
  have a := (f t).1
  rw [Nat.mul_add, Nat.mul_add (2^h),←Nat.add_assoc m,
      show 2^h*(9*(2^(2*k+2)*t))=9*2^(h+(2*k+2))*t by rw [Nat.pow_add 2 h]; ac_rfl] at a
  rw [Nat.add_right_comm _ _ (2^h),show m+2^h*(9*w)+2^h=r+9*2^h*(w+1) by
    unfold m; rw [Nat.mul_succ (9*2^h) w,Nat.mul_left_comm (2^h) 9,Nat.mul_assoc 9 (2^h) w]; omega] at a
  exact a

#print axioms enPrefijo
#print axioms cadaPrefijo
end RamaImpar
