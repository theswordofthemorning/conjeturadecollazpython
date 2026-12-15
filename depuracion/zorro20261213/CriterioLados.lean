/- Se retrocede un paso adicional desde la salida para tratar los tres
   objetivos con un mismo exponente natural, incluso con peso cero. -/
import BarreraFinal
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3500000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

def VisitaNivel (n s q h u y : Nat) : Prop :=
  ∃ k, 1≤k ∧ u+k≤h+1 ∧ (8≤k ∨ admite28 n (12-k)) ∧
    iterar h (3^(s-k)*q-1)=y ∧ peso h (3^(s-k)*q-1)+1=u+k

theorem criterioLado {n s q h u y : Nat}
    (p : n%589824 ∈ QuinceMenos.pendientes)
    (r : iterar 16 n+1=2^s*q) (o : q%2=1)
    (hs : 4*(h+1-u)+18≤s)
    (c : 3^(s-1+u)*q≤2^h*(y+1) ∧ 2^h*(y+1)≤3^(s-1+u)*q+3^h) :
    Listo n (16+s+h) (peso 16 n+2+(s-1)+u) y ↔ VisitaNivel n s q h u y := by
  have hp := pesoPendiente p
  have lo : 11≤peso 16 n := by omega
  have hq : 0<q := by omega
  have d : 2^12 ∣ iterar 16 n+1 := by
    rw [r]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega : 12≤s)) _
  have a := Altos.siete (List.all_eq_true.mp Altos.completas _ p) p d
  constructor
  · rintro ⟨m,J,mp,ml,al⟩
    have l : 4*(h+1-u)+17≤s-1 := by omega
    rw [show 16+s+h=16+(s-1)+(h+1) by omega] at al
    obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le (relojMinimo hp l al.2.2)
    rw [Nat.add_comm] at eq
    subst J
    have f : 3^(s-1+u)*(2*q)≤2^(h+1)*(y+1) ∧
        2^(h+1)*(y+1)≤3^(s-1+u)*(2*q)+3^(h+1) := by
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm _ 2,Nat.pow_succ 3]
      have := Nat.pow_pos (n:=h) (by decide : 0<3)
      omega
    let v := peso (h+1) (iterar j m)
    let L := s-1+u-v
    have t : v≤h+1 := cantidad _ _
    have hl : 1≤L ∧ L+v=s-1+u := by unfold L; omega
    obtain ⟨z,b⟩ := objetivo hp l f (rfl : peso (h+1) (iterar j m)=v) al
    change iterar j m+1=3^L*(2*q) at z
    rw [Nat.mul_left_comm] at z
    have w : iterar j m%2=1 := by omega
    have g : T (iterar j m)+1=3^(L+1)*q := by
      rw [Nat.pow_succ',Nat.mul_assoc]
      unfold T
      split <;> omega
    have g1 : iterar (j+1) m=3^(L+1)*q-1 := by rw [(AlturaVecinas.ultimo j m).1]; omega
    have b1 : Listo n (16+(s-1)) (peso 16 n+2+L) (iterar j m) := by
      refine ⟨m,j,mp,ml,?_⟩
      rw [show iterar j m=3^L*(2*q)-1 by rw [Nat.mul_left_comm]; omega]
      exact b
    have b2 := sigueListo b1 1
    rw [show peso 1 (iterar j m)=1 by rw [peso,peso,w],iterar,iterar,
        show T (iterar j m)=3^(L+1)*q-1 by omega,
        show 16+(s-1)+1=16+s by omega,Nat.add_assoc (peso 16 n+2)] at b2
    have z2 := (comprime lo r hq (by omega) (by omega : 1≤L+1)).mp b2
    have l2 := largoExponente b
    have lt : L+1<s := Nat.lt_of_not_ge (fun no => a _ (by omega) (by omega) z2)
    refine ⟨s-(L+1),by omega,by omega,Or.inr ?_,?_,?_⟩
    · rw [show 12-(s-(L+1))=L+1-(s-12) by omega]; exact z2
    · rw [show s-(s-(L+1))=L+1 by omega,←g1,←Salidas.sumar,
          show j+1+h=j+(h+1) by omega,al.1]
    · have vv : v=1+peso h (3^(L+1)*q-1) := by
        unfold v
        rw [peso,w,show T (iterar j m)=3^(L+1)*q-1 by omega]
      rw [show s-(s-(L+1))=L+1 by omega]
      omega
  · rintro ⟨k,kl,kh,t,f,w⟩
    have z : admite28 n (s-k-(s-12)) := by
      rw [show s-k-(s-12)=12-k by omega]
      rcases t with a|a
      · intro g; omega
      · exact a
    have b := (comprime lo r hq (by omega) (by omega : 1≤s-k)).mpr z
    have v := sigueListo b h
    rwa [f,show peso 16 n+2+(s-k)+peso h (3^(s-k)*q-1)=peso 16 n+2+(s-1)+u by omega] at v

#print axioms criterioLado
end RamaImpar
