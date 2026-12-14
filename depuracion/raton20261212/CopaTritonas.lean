/- Una unión de Conejas en la tabla de Tritonas. En todo el archivo
   usamos el atajo de Salidas y la relación de Copa. -/
import Copa
namespace Tritonas
open Salidas Copa

theorem vecinas {r w q : Nat} (h : w+1=2^(r+1)*q) (hh : 3^r*q%4=3) :
    iterar (r+1+2) (w-1) = iterar (r+1+2) w := by
  rw [Nat.pow_succ',Nat.mul_assoc] at h
  have ht : T (w-1)+1=2^r*q := by unfold T; split <;> omega
  rw [←Nat.mul_assoc,←Nat.pow_succ'] at h
  exact (reunion1 r w (T (w-1)) q h ht hh).symm

theorem dos_escaleras {k z r q : Nat} (hz : 0<z)
    (h : 3^k*z+1=2^(r+1)*q) (hh : 3^r*q%4=3) :
    iterar (k+(r+1+2)) (2^k*z-1) = iterar (r+1+2) (3^k*z) := by
  have hp : 0<2^k*z := Nat.mul_pos (Nat.pow_pos (by decide)) hz
  have ht := repetir vuelta1 k (2^k*z-1) z (by omega)
  rw [Nat.one_mul] at ht
  rw [sumar,show iterar k (2^k*z-1)=3^k*z-1 by omega]
  exact vecinas h hh

def Caso (n z : Nat) : Prop :=
  ((n+1=32*z ∨ n+1=48*z) ∧ z%8=5) ∨
  ((n+1=64*z ∨ n+1=96*z) ∧ (z%16=11 ∨ z%32=15 ∨ z%64=39))

theorem tramo_seis {z : Nat} (hz : 0<z) (h : z%8=5 ∨ z%16=11 ∨ z%32=15 ∨ z%64=39) :
    ∃ j, 3≤j ∧ j≤6 ∧ iterar (6+j) (64*z-1)=iterar j (729*z) := by
  rcases h with h|h|h|h
  · exact ⟨3, by decide, by decide, dos_escaleras (k:=6) (r:=0) (q:=(729*z+1)/2)
      hz (by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] <;> omega)
         (by simp only [Nat.pow_zero,Nat.one_mul] <;> omega)⟩
  · exact ⟨4, by decide, by decide, dos_escaleras (k:=6) (r:=1) (q:=(729*z+1)/4)
      hz (by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] <;> omega)
         (by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] <;> omega)⟩
  · exact ⟨5, by decide, by decide, dos_escaleras (k:=6) (r:=2) (q:=(729*z+1)/8)
      hz (by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] <;> omega)
         (by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] <;> omega)⟩
  · exact ⟨6, by decide, by decide, dos_escaleras (k:=6) (r:=3) (q:=(729*z+1)/16)
      hz (by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] <;> omega)
         (by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] <;> omega)⟩

theorem encuentro {n z : Nat} (h : Caso n z) :
    z<n ∧ n<729*z ∧ ∃ i j, i≤12 ∧ j≤6 ∧ iterar i n = iterar j (729*z) := by
  unfold Caso at h
  have hz : 0<z := by omega
  obtain ⟨j,hj,hb,he⟩ := tramo_seis hz (by omega)
  refine ⟨by omega,by omega,?_⟩
  rcases h with ⟨ha,hz'⟩|⟨ha,_⟩
  · have hq := reunion1 5 (64*z-1) (32*z-1) z (by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] <;> omega)
      (by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] <;> omega)
         (by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] <;> omega)
    have h0 : iterar (5+j) (32*z-1)=iterar j (729*z) := by
      rw [show 6+j=5+1+2+(j-2) by omega,sumar,hq] at he
      rwa [show 5+j=5+2+(j-2) by omega,sumar]
    rcases ha with ha|ha
    · exact ⟨5+j,j,by omega,hb,by rwa [show n=32*z-1 by omega]⟩
    · refine ⟨4+j,j,by omega,hb,?_⟩
      rw [show 5+j=4+j+1 by omega,abrir, paso n (by omega)] at h0
      exact h0
  · rcases ha with ha|ha
    · exact ⟨6+j,j,by omega,hb,by rwa [show n=64*z-1 by omega]⟩
    · refine ⟨5+j,j,by omega,hb,?_⟩
      rw [show 6+j=5+j+1 by omega,abrir, paso n (by omega)] at he
      exact he

theorem misma_pregunta {n z : Nat} (h : Caso n z) :
    Junta n z ↔ Junta z (729*z) := by
  obtain ⟨_,_,i,j,_,_,he⟩ := encuentro h
  constructor
  · rintro ⟨p,q,hp⟩
    refine ⟨q+i,j+p,?_⟩
    rw [sumar,←hp,←sumar,Nat.add_comm p i,sumar,he,sumar j]
  · rintro ⟨p,q,hp⟩
    refine ⟨i+q,p+j,?_⟩
    rw [sumar,he,sumar p,hp,←sumar,←sumar,Nat.add_comm j q]

theorem visita_uno {n : Nat} (h : 1<n) (hu : n%3=2) :
    ∃ m, 0<m ∧ m<n ∧ iterar 1 m=n := by
  exact ⟨(2*n-1)/3,by omega,by omega,paso n (by omega)⟩

theorem visita_tres {n : Nat} (h : 1<n) (hu : n%9=4) :
    ∃ m, 0<m ∧ m<n ∧ iterar 3 m=n := by
  refine ⟨(8*n-5)/9,by omega,by omega,?_⟩
  rw [iterar, paso ((4*n-1)/3) (by omega), iterar, paso (2*n) (by omega),
      iterar, paso n (by omega),iterar]

def Once (v n z : Nat) : Prop :=
    (n=1152*v+239 ∧ z=24*v+5) ∨
    (n=2304*v+1951 ∧ z=72*v+61) ∨
    (n=2304*v+415 ∧ z=72*v+13) ∨
    (n=2304*v+1183 ∧ z=72*v+37) ∨
    (n=4608*v+4127 ∧ z=48*v+43) ∨
    (n=9216*v+6847 ∧ z=144*v+107) ∨
    (n=9216*v+703 ∧ z=144*v+11) ∨
    (n=9216*v+7583 ∧ z=96*v+79) ∨
    (n=9216*v+3775 ∧ z=144*v+59) ∨
    (n=18432*v+15295 ∧ z=288*v+239) ∨
    (n=36864*v+22975 ∧ z=576*v+359)

theorem las_once {v n z : Nat} (h : Once v n z) : Caso n z := by
  unfold Once at h
  unfold Caso
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  · exact .inl ⟨.inr (by omega),by omega⟩
  · exact .inl ⟨.inl (by omega),by omega⟩
  · exact .inl ⟨.inl (by omega),by omega⟩
  · exact .inl ⟨.inl (by omega),by omega⟩
  · exact .inr ⟨.inr (by omega),.inl (by omega)⟩
  · exact .inr ⟨.inl (by omega),.inl (by omega)⟩
  · exact .inr ⟨.inl (by omega),.inl (by omega)⟩
  · exact .inr ⟨.inr (by omega),.inr (.inl (by omega))⟩
  · exact .inr ⟨.inl (by omega),.inl (by omega)⟩
  · exact .inr ⟨.inl (by omega),.inr (.inl (by omega))⟩
  · exact .inr ⟨.inl (by omega),.inr (.inr (by omega))⟩

theorem las_seis {v n : Nat}
    (h : n=1152*v+239 ∨ n=2304*v+1183 ∨ n=4608*v+4127 ∨
         n=9216*v+7583 ∨ n=9216*v+3775 ∨ n=18432*v+15295) :
    ∃ m j, 0<m ∧ m<n ∧ j≤3 ∧ iterar j m=n := by
  have hp : 1<n := by omega
  rcases (show n%3=2 ∨ n%9=4 by omega) with h1|h3
  · obtain ⟨m,hm,hn,he⟩ := visita_uno hp h1
    exact ⟨m,1,hm,hn,by decide,he⟩
  · obtain ⟨m,hm,hn,he⟩ := visita_tres hp h3
    exact ⟨m,3,hm,hn,by decide,he⟩

#print axioms las_once
#print axioms las_seis
#print axioms vecinas
#print axioms dos_escaleras
#print axioms tramo_seis
#print axioms encuentro
#print axioms misma_pregunta
#print axioms visita_uno
#print axioms visita_tres
end Tritonas
