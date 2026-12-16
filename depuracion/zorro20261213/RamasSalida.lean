/- Separación entre j=0 y los dos tipos de entrada con j positivo. -/
import TablasSalida
import ProgresionesVisitante
namespace RamasSalida
open Salidas RachaDerecha DosTrasRacha PredecesorSalida BaseSalida TablasSalida
open ProgresionesVisitante

theorem tres_racha {k s F : Nat} (e : Rama k s F) :
    k%32=19 ↔ s=3 ∧ F%4=1 := by
  obtain ⟨v,h,o,rfl⟩ := e
  constructor
  · intro t
    have a : s<4 := by
      apply Nat.lt_of_not_ge
      intro u
      obtain ⟨l,f⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 4≤s by omega))
        (show 2^s ∣ 81*k+21 from ⟨v,h⟩)
      omega
    rcases (show s=0 ∨ s=1 ∨ s=2 ∨ s=3 by omega) with rfl|rfl|rfl|rfl <;> omega
  rintro ⟨rfl,u⟩
  omega

theorem directo_iff {k s F A : Nat} (g : 0<k) (e : Rama k s F) :
    Otro k A s 0 ↔ k%32=19 ∧ A=81*(27*(k/32)+16)+20 := by
  constructor
  · intro p
    exact (directo g e p).2.2
  rintro ⟨h,rfl⟩
  obtain ⟨rfl,_⟩ := (tres_racha e).mp h
  refine ⟨Or.inr ⟨27*(k/32)+16,by omega,rfl⟩,?_,fun u => by omega⟩
  have t := traslacion 81 20 5 19 (k/32)
  change iterar 5 (81*(32*(k/32)+19)+20)=2187*(k/32)+1316 at t
  rw [show 32*(k/32)+19=k by omega] at t
  change 81*(27*(k/32)+16)+20=iterar 5 (81*k+20)
  omega

theorem base_baja {k s F : Nat} (e : Rama k s F) (h : 0<s) :
    ∃ t i v, k=2*t+1 ∧ s=i+1 ∧ 81*t+51=2^i*v ∧ F=3*(3^i*v) ∧ v%3=0 := by
  obtain ⟨v,a,_,rfl⟩ := e
  have z := tres a
  cases s with
  | zero => omega
  | succ i =>
    rw [Nat.pow_succ',Nat.mul_assoc] at a
    exact ⟨k/2,i,v,by omega,rfl,by omega,by rw [Nat.pow_succ',Nat.mul_assoc],z⟩

theorem base_alta {k s F : Nat} (e : Rama k s F) :
    ∃ v, 162*k+42=2^(s+1)*v ∧ 3*F=3^(s+1)*v ∧ v%3=0 := by
  obtain ⟨v,a,_,rfl⟩ := e
  exact ⟨v,by rw [Nat.pow_succ',Nat.mul_assoc]; omega,
    by rw [Nat.pow_succ',Nat.mul_assoc],tres a⟩

def Baja (k A s j : Nat) :=
    ∃ t i v d w m, k=2*t+1 ∧ s=i+1 ∧ j=d+i+2 ∧ 81*t+51=2^i*v ∧
    iterar i (iterar d A)+1=3^i*v ∧ Datos (2*t+1) A d w m (81*t+51)
def Alta (k A s j : Nat) :=
    ∃ d w m, j=d+(s+1)+2 ∧ Datos k A d w m (162*k+42)

theorem separar {k A s F j : Nat} (g : 0<k) (e : Rama k s F) (p : Otro k A s j) (h : 0<j) :
    (F%4=1 ∧ Baja k A s j) ∨ (F%4=3 ∧ Alta k A s j) := by
  have a := p.1
  obtain ⟨n,rfl,⟨b,r,t⟩|⟨b,t⟩⟩ := dos e p h
  · obtain ⟨l,i,v,rfl,rfl,y,f,u⟩ := base_baja e r
    have x : iterar n A+1=3^i*v := by omega
    obtain ⟨d,w,m,rfl,q,z,c⟩ := origen g a (by omega) y u x
    rw [sumar] at x
    exact Or.inl ⟨b,l,i,v,d,w,m,rfl,rfl,rfl,y,x,g,a,q,z,c⟩
  obtain ⟨v,y,f,u⟩ := base_alta e
  rw [f] at t
  obtain ⟨d,w,m,rfl,q,z,c⟩ := origen g a (by omega) y u t
  exact Or.inr ⟨b,d,w,m,rfl,g,a,q,z,c⟩

#print axioms directo_iff
#print axioms separar
end RamasSalida
