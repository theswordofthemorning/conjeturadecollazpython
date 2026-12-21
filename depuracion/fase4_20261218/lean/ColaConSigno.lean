import ClaseRachas

namespace ColaConSigno
open Salidas Reinicios GiroMinimo DosRachasSigno

theorem puente (n d j w z : Nat) (a : Bool)
    (alto : 4961*(j+n)+7863<7863*w)
    (fin : 4961*(j+n+d)+7863<7863*(w+peso n z)) :
    criba (n+d) j w a false z=true := by
  induction n generalizing j w z a with
  | zero =>
    simp only [Nat.add_zero,peso,Nat.zero_add] at fin ⊢
    exact libres d j w z a fin
  | succ n ih =>
    have e : ¬w≤4961*j/7863+1 := by omega
    have f : ¬w<4961*(j+1)/7863+1 := by omega
    rw [peso] at fin
    rw [Nat.succ_add]
    simp only [criba,e,f,decide_false,Bool.or_self,Bool.and_false,
      Bool.not_false,Bool.true_and]
    exact ih _ _ _ _ (by omega) (by omega)

theorem despues {k n d z a w : Nat} (h : z+1=2^k*a) (hk : 0<k)
    (par : iterar k z%2=0) (impar : T (iterar k z)%2=1) (s p : Bool)
    (alto : 4961*(16+k+(n+2))+7863<7863*(w+k))
    (fin : 4961*(16+(k+(n+2)+d))+7863<7863*(w+k+peso (n+2) (iterar k z))) :
    criba (k+(n+2)+d) 16 w s p z=true := by
  obtain ⟨v,e,_⟩:=racha h (n+d+2) 16 w s p
  have g : ¬w+k<4961*(16+k+1)/7863+1 := by omega
  rw [show k+(n+2)+d=k+(n+d+2) by omega,e,ite_eq_right (by omega : k≠0)]
  rw [peso,peso,par,impar] at fin
  simp only [criba,par,impar,g,decide_false,beq_self_eq_true,
    Bool.false_and,Bool.and_false,Bool.not_false,Bool.true_and,Bool.or_self,
    Nat.add_zero,Bool.not_true,Bool.and_true]
  apply puente
  · omega
  · omega

theorem padre {k n r a t K : Nat} (h : iterar 16 r+3^(peso 16 r+2)*t+1=2^k*a)
    (hk : 4*(n+2)≤k) (hK : k+(n+2)≤K) (hw : 11≤peso 16 r)
    (par : (3^k*a-1)%2=0) (impar : T (3^k*a-1)%2=1)
    (fin : 4961*(16+K)+7863 < 7863*(peso 16 r+k+peso (n+2) (3^k*a-1))) :
    viva r K t=true := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hK
  have f:=repetir vuelta1 k _ _ h
  rw [Nat.one_mul] at f
  rw [←f,Nat.add_sub_cancel] at par impar fin
  unfold viva
  rw [(entrada _ _).1]
  exact despues h (by omega) par impar _ _ (by omega) fin

#print axioms puente
#print axioms despues
#print axioms padre
end ColaConSigno
