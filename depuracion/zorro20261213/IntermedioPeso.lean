/- Tritonas. Sustituir el par (9y+8,y) por un par de razón tres. -/
import DirectasPeso
namespace Tritonas.Pesos
open TresMarcas.Ultimo TresMarcas.Ultimo.Potencias Salidas Reinicios

theorem multiplo (b : Nat) :
    iterar 2 (3*(4*b)+2)=iterar 2 (9*(4*b)+8) ∧
      peso 2 (3*(4*b)+2)=peso 2 (9*(4*b)+8)+1 := by
  have u := alzar 2 2 (3*b)
  have v := alzar 2 8 (9*b)
  change iterar 2 (2+2^2*(3*b))=2+3*(3*b) ∧ peso 2 (2+2^2*(3*b))=1 at u
  change iterar 2 (8+2^2*(9*b))=2+1*(9*b) ∧ peso 2 (8+2^2*(9*b))=0 at v
  rw [show 3*(4*b)+2=2+2^2*(3*b) by omega,show 9*(4*b)+8=8+2^2*(9*b) by omega]
  omega

theorem restoDos (b : Nat) :
    iterar 2 (3*(4*b+2)+2)=iterar 2 (4*b+2) ∧
      peso 2 (3*(4*b+2)+2)+1=peso 2 (4*b+2) := by
  have u := alzar 2 8 (3*b)
  have v := alzar 2 2 b
  change iterar 2 (8+2^2*(3*b))=2+1*(3*b) ∧ peso 2 (8+2^2*(3*b))=0 at u
  change iterar 2 (2+2^2*b)=2+3*b ∧ peso 2 (2+2^2*b)=1 at v
  rw [show 3*(4*b+2)+2=8+2^2*(3*b) by omega,show 4*b+2=2+2^2*b by omega]
  omega

theorem intermedio {y n : Nat} (a : iterar n (9*y+8)=1) :
    (iterar n (3*y+2)=1 ∧ peso n (3*y+2)=peso n (9*y+8)+1) ∨
    (iterar n (3*y+2)=iterar n y ∧ peso n (3*y+2)+1=peso n y) := by
  induction n using Nat.strongRecOn generalizing y with
  | ind n ih =>
    have f := piso a
    have hn : 2≤n := by
      apply Nat.le_of_not_gt
      intro h
      have := Nat.pow_le_pow_right (by decide : 0<2) (show n≤1 by omega)
      omega
    rcases Nat.mod_two_eq_zero_or_one y with e|e
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
      rcases (show y=4*(y/4) ∨ y=4*(y/4)+2 by omega) with d|d
      · obtain ⟨v,p⟩ := multiplo (y/4)
        rw [←d] at v p
        rw [sumar] at a
        left; rw [sumar,sumaPeso,sumaPeso,v,p,a]; omega
      obtain ⟨v,p⟩ := restoDos (y/4)
      rw [←d] at v p
      right; rw [sumar,sumar,sumaPeso,sumaPeso,v]; omega
    cases n with
    | zero => omega
    | succ n =>
      have g : T (9*y+8)=9*T y+8 ∧ T (3*y+2)=3*T y+2 := by
        unfold T
        rw [if_neg (show (9*y+8)%2 ≠ 0 by omega),if_neg (show y%2 ≠ 0 by omega),
          if_neg (show (3*y+2)%2 ≠ 0 by omega)]
        omega
      rw [iterar,g.1] at a
      have h := ih n (by omega) a
      simp only [iterar,peso,g.1,g.2]
      omega

theorem sustituye {y n : Nat} (hy : 0<y) (dy : 3 ∣ y+1)
    (a : iterar n (9*y+8)=1) :
    ∃ x, (x=y ∨ x=3*y+2) ∧ 0<x ∧ 3 ∣ x+1 ∧
      iterar n x=iterar n y ∧ iterar n (3*x+2)=1 := by
  rcases intermedio a with h|h
  · exact ⟨y,Or.inl rfl,hy,dy,rfl,h.1⟩
  exact ⟨3*y+2,Or.inr rfl,by omega,by omega,h.1,by rwa [show 3*(3*y+2)+2=9*y+8 by omega]⟩

#print axioms intermedio
#print axioms sustituye

def Tramo (l z y : Nat) :=
  0<l ∧ 0<z ∧ 3 ∣ z+1 ∧ y%4=0 ∧
  iterar l z=9*y+8 ∧ peso l z=6 ∧ iterar l (3*z+2)=y ∧ peso l (3*z+2)=3

theorem once (b : Nat) : Tramo 11 (12944+24576*b) (512+972*b) := by
  have u := alzar 11 12944 (12*b)
  have v := alzar 11 38834 (36*b)
  change iterar 11 (12944+2^11*(12*b))=4616+729*(12*b) ∧
    peso 11 (12944+2^11*(12*b))=6 at u
  change iterar 11 (38834+2^11*(36*b))=512+27*(36*b) ∧
    peso 11 (38834+2^11*(36*b))=3 at v
  rw [show 12944+2^11*(12*b)=12944+24576*b by omega] at u
  rw [show 38834+2^11*(36*b)=3*(12944+24576*b)+2 by omega] at v
  unfold Tramo; omega

theorem doce (b : Nat) : Tramo 12 (42272+49152*b) (836+972*b) := by
  have u := alzar 12 42272 (12*b)
  have v := alzar 12 126818 (36*b)
  change iterar 12 (42272+2^12*(12*b))=7532+729*(12*b) ∧
    peso 12 (42272+2^12*(12*b))=6 at u
  change iterar 12 (126818+2^12*(36*b))=836+27*(36*b) ∧
    peso 12 (126818+2^12*(36*b))=3 at v
  rw [show 42272+2^12*(12*b)=42272+49152*b by omega] at u
  rw [show 126818+2^12*(36*b)=3*(42272+49152*b)+2 by omega] at v
  unfold Tramo; omega

theorem antepone {k y j g d l z : Nat} (p : Cruzado k y j g d)
    (f : Tramo l z y) (h : l+j≤2*k+1) (hj : 2≤j) :
    Directo k z (l+j) (g+4) d := by
  obtain ⟨hl,hz,dz,v,a,b,c,r⟩ := f
  obtain ⟨⟨⟨_,_,_,s⟩,t⟩,u⟩ := p
  have pos := Nat.pow_pos (by decide : 0<3) (n:=k+1)
  rcases s with s|⟨_,m,pu,pv⟩
  · omega
  rcases t with t|⟨_,i,ij,e,im,pc⟩
  · omega
  have aux : iterar j (9*y+8)=1 ∧ peso j (3*y+2)=peso j (9*y+8)+1 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨x,q⟩ := multiplo (y/4)
    rw [show 4*(y/4)=y by omega] at x q
    rw [sumar,x] at u
    rw [sumar,sumaPeso,sumaPeso,x,q]; omega
  have fin : iterar (l+j) z=1 := by rw [sumar,a,aux.1]
  have cant : peso (l+j) z=g+4 := by rw [sumaPeso,a,b]; omega
  have plazo : l+j<2*k+1 ∨ l+j=2*k+1 ∧ z<2^(2*k+1) := by
    have q := Vigentes.pendiente (l+j) z
    rw [fin,Nat.mul_one] at q
    have q' := Nat.mul_le_mul_right z
      (Nat.pow_le_pow_right (by decide : 0<3) (show 1≤peso (l+j) z by omega))
    by_cases e : l+j=2*k+1
    · right; rw [e] at q q'; omega
    left; omega
  refine ⟨⟨⟨hz,dz,plazo,Or.inl ⟨fin,?_,cant,?_⟩⟩,
    Or.inl ⟨fin,l+i,by omega,by omega,?_,?_⟩⟩,fin⟩
  · rwa [sumar,c]
  · rw [sumaPeso,c,r]; omega
  · rwa [sumar,c]
  rw [Nat.add_assoc,sumaPeso,c,r]; omega

#print axioms once
#print axioms doce
#print axioms antepone
end Tritonas.Pesos
