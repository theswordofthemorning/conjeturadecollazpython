/- Tritonas. El intercambio inicial de seis pasos reduce en dos el
   peso efectivo y conserva el defecto del corte. -/
import CertificaPeso
namespace Tritonas.Pesos
open TresMarcas.Ultimo TresMarcas.Ultimo.Potencias Salidas Reinicios

def Directo (k z j g d : Nat) := Patron k z j g d ∧ iterar j z=1
def Cruzado (k z j g d : Nat) := Patron k z j g d ∧ iterar j (3*z+2)=1

theorem intercambio (b : Nat) :
    iterar 6 (56+192*b)=3*(8+27*b)+2 ∧ peso 6 (56+192*b)=3 ∧
    iterar 6 (3*(56+192*b)+2)=8+27*b ∧ peso 6 (3*(56+192*b)+2)=1 := by
  have a := alzar 6 56 (3*b)
  have c := alzar 6 170 (9*b)
  rw [←Nat.mul_assoc (2^6)] at a c
  change iterar 6 (56+192*b)=26+27*(3*b) ∧ peso 6 (56+192*b)=3 at a
  change iterar 6 (170+576*b)=8+3*(9*b) ∧ peso 6 (170+576*b)=1 at c
  rw [show 3*(56+192*b)+2=170+576*b by omega]
  omega

theorem corteSeis {k b j g d : Nat} (hg : 6≤g) :
    UltimoImpar k (6+j) (3*(56+192*b)+2) 1 (g+2) d ↔
      UltimoImpar k j (8+27*b) 0 g d := by
  obtain ⟨_,_,e,r⟩ := intercambio b
  constructor
  · rintro ⟨i,u,v,h,p⟩
    have limite (i x : Nat) : peso i x≤i := by
      induction i generalizing x with
      | zero => exact Nat.le_refl _
      | succ i ih => rw [peso]; have := ih (T x); omega
    have := limite (i+1) (3*(56+192*b)+2)
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 6≤i by omega)
    rw [sumar,e] at h
    rw [Nat.add_assoc,sumaPeso,r,e] at p
    exact ⟨l,by omega,by omega,h,by omega⟩
  rintro ⟨i,u,v,h,p⟩
  refine ⟨6+i,by omega,by omega,?_,?_⟩
  · rwa [sumar,e]
  rw [Nat.add_assoc,sumaPeso,e,r]; omega

theorem seis {k b j g d : Nat} (hg : 6≤g) :
    Directo k (56+192*b) (6+j) (g+2) d ↔
      Cruzado k (8+27*b) j g d ∧ 6+j≤2*k+1 := by
  obtain ⟨e,p,f,q⟩ := intercambio b
  have pos := Nat.pow_pos (by decide : 0<3) (n:=k+1)
  constructor
  · rintro ⟨⟨⟨_,_,lt,s⟩,u⟩,a⟩
    have h : UltimoImpar k (6+j) (3*(56+192*b)+2) 1 (g+2) d := by
      rcases u with l|l
      · exact l.2
      rcases s with s|s <;> omega
    rcases s with s|s
    · obtain ⟨y,z,m,n⟩ := s
      rw [sumar,e] at y
      rw [sumar,f] at z
      rw [sumaPeso,e,p] at m
      rw [sumaPeso,f,q] at n
      exact ⟨⟨⟨⟨by omega,by omega,Or.inl (by omega),Or.inr ⟨y,z,by omega,by omega⟩⟩,
        Or.inr ⟨y,(corteSeis hg).mp h⟩⟩,y⟩,by omega⟩
    omega
  rintro ⟨⟨⟨⟨_,_,_,s⟩,u⟩,a⟩,lt⟩
  have h : UltimoImpar k j (8+27*b) 0 g d := by
    rcases u with l|l
    · rcases s with s|s <;> omega
    exact l.2
  have tam := piso a
  have l : 6+j<2*k+1 ∨ (6+j=2*k+1 ∧ 56+192*b<2^(2*k+1)) := by
    by_cases t : 6+j=2*k+1
    · refine Or.inr ⟨t,?_⟩
      rw [←t,Nat.pow_add]; omega
    left; omega
  have r : iterar (6+j) (56+192*b)=1 := by rwa [sumar,e]
  rcases s with s|s
  · omega
  obtain ⟨_,z,m,n⟩ := s
  refine ⟨⟨⟨by omega,by omega,l,Or.inl ⟨r,?_,?_,?_⟩⟩,Or.inl ⟨r,(corteSeis hg).mpr h⟩⟩,r⟩
  · rwa [sumar,f]
  · rw [sumaPeso,e,p]; omega
  rw [sumaPeso,f,q]; omega

def validaSeis (f : Fila) (i : Nat) : Bool :=
  valida f && decide (6≤f.g ∧ f.j+6≤2*f.k+1 ∧ f.j-f.L<2^64 ∧
    residuoEn (3^(f.g+2+1)) 64 (f.j-f.L)=iterar f.L (3*f.z+2)+3^f.g*(3*i) ∧
    (f.z+2^f.L*(3*i))%27=8)

theorem directoBase {f : Fila} {i : Nat} (v : validaSeis f i=true) :
    ∃ b, Directo f.k (56+192*b) (6+f.j) (f.g+2) f.d := by
  simp only [validaSeis,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨vf,hg,hj,l,m,r⟩ := v
  obtain ⟨a,e,p,u⟩ := baseDetallada vf
  obtain ⟨c,w⟩ := residuo l m
  rw [e,Nat.pow_add 3 f.g,Nat.add_assoc,Nat.mul_assoc (3^f.g),←Nat.mul_add] at w
  have h := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3))
    (Nat.add_left_cancel w)
  obtain ⟨b,y⟩ : ∃ b, f.z+2^f.L*(3*a)=8+27*b := by
    have x : 2^f.L*(3*a)=2^f.L*(3*i)+27*(2^f.L*c) := by
      rw [show 3*a=3*i+27*c by omega,Nat.mul_add,Nat.mul_left_comm (2^_) 27]
    rw [x,←Nat.add_assoc]
    exact ⟨(f.z+2^f.L*(3*i))/27+2^f.L*c,by omega⟩
  rw [y] at p u
  exact ⟨b,(seis hg).mpr ⟨⟨p,u⟩,by omega⟩⟩

theorem directoSerie {f : Fila} {i : Nat} (v : validaSeis f i=true) (n : Nat) :
    ∃ z, Directo (f.k+3^(f.g+2)*n) z (6+f.j+2*(3^(f.g+2)*n)) (f.g+2) f.d := by
  obtain ⟨b,p,u⟩ := directoBase v
  obtain ⟨a,e⟩ := periodo (f.g+2) n
  refine ⟨_,propaga p e,?_⟩
  have pos := Nat.pow_pos (by decide : 0<3) (n:=f.k+1)
  have g : peso (6+f.j) (56+192*b)+0=f.g+2 := by
    rcases p.1.2.2.2 with h|h <;> omega
  simpa using (alza e u g).1

#print axioms seis
#print axioms directoBase
#print axioms directoSerie
end Tritonas.Pesos
