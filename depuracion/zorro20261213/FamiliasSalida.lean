/- Igualdad en los umbrales de llegada por la otra rama. -/
import MetasSalida
import FamiliasDesvio
namespace FamiliasSalida
open Salidas RachaDerecha DosTrasRacha ArbolSalida TablasSalida RamasSalida
open ProgresionesVisitante MetasSalida

def Once (k A : Nat) := ∃ u, k=849+4374*u ∧ A=81*(795+4096*u)+20
def Diecisiete (k A : Nat) := ∃ u, k=153786+177147*u ∧ A=81*(113787+131072*u)+20

theorem primera {t A : Nat} (a : Sitio (2*t+1) A) (h : Vale t A corto) :
    Once (2*t+1) A := by
  change 331776*t+204800=2187*A+2219 at h
  rcases a with ⟨l,x,rfl⟩|⟨l,x,rfl⟩
  · omega
  have f : 4096*t+2187*795=2187*l+4096*424 := by omega
  obtain ⟨u,p,q⟩ := FamiliasDesvio.linea (by decide) (by decide) f
  exact ⟨u,by omega,by rw [q]⟩

theorem segunda {k A : Nat} (a : Sitio k A) (h : Vale k A largo) :
    Diecisiete k A := by
  change 10616832*k+2686976=177147*A+189179 at h
  rcases a with ⟨l,x,rfl⟩|⟨l,x,rfl⟩
  · omega
  have f : 131072*k+177147*113787=177147*l+131072*153786 := by omega
  obtain ⟨u,p,q⟩ := FamiliasDesvio.linea (by decide) (by decide) f
  exact ⟨u,p,by rw [q]⟩

theorem umbrales {k s F A j : Nat} (g : 0<k) (e : Rama k s F) (p : Otro k A s j)
    (r : 0<j) :
    (F%4=1 ∧ 0<s ∧ (s+13<j ∨ (s+13=j ∧ Once k A))) ∨
    (F%4=3 ∧ (s+19<j ∨ (s+19=j ∧ Diecisiete k A))) := by
  rcases separar g e p r with ⟨b,t,i,v,d,w,m,rfl,rfl,tj,_,_,z⟩|⟨b,d,w,m,tj,z⟩
  · refine Or.inl ⟨b,by omega,?_⟩
    by_cases q : 12<d
    · exact Or.inl (by omega)
    rcases bajos z (by omega) with ⟨_,_,h|⟨h,u⟩⟩|⟨_,_,h⟩|⟨_,_,h⟩
    · omega
    · exact Or.inr ⟨by omega,primera p.1 u⟩
    · omega
    · omega
  refine Or.inr ⟨b,?_⟩
  by_cases q : 16<d
  · exact Or.inl (by omega)
  rcases altos z (by omega) with ⟨_,_,h|⟨h,u⟩⟩|⟨_,_,h⟩
  · omega
  · exact Or.inr ⟨by omega,segunda p.1 u⟩
  · omega

theorem once {k s F A : Nat} (g : 0<k) (e : Rama k s F) (b : F%4=1) :
    Otro k A s (s+13) ↔ Once k A := by
  constructor
  · intro p
    rcases umbrales g e p (by omega) with ⟨_,_,l|⟨_,l⟩⟩|⟨l,_⟩
    · omega
    · exact l
    · omega
  rintro ⟨u,rfl,rfl⟩
  have y : 0<s := by
    obtain ⟨v,h,o,_⟩ := e
    cases s with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at h; omega
    | succ s => omega
  apply vuelve e
  refine ⟨Or.inr ⟨795+4096*u,by omega,rfl⟩,Or.inl ⟨b,424+2187*u,s-1,12,by omega,
    by omega,by omega,Or.inl ⟨by decide,?_⟩⟩⟩
  have t := traslacion 81 20 12 795 u
  change iterar 12 (81*(4096*u+795)+20)=177147*u+34394 at t
  rw [Nat.add_comm (4096*u) 795] at t
  omega

theorem diecisiete {k s F A : Nat} (g : 0<k) (e : Rama k s F) (b : F%4=3) :
    Otro k A s (s+19) ↔ Diecisiete k A := by
  constructor
  · intro p
    rcases umbrales g e p (by omega) with ⟨l,_⟩|⟨_,l|⟨_,l⟩⟩
    · omega
    · omega
    · exact l
  rintro ⟨u,rfl,rfl⟩
  apply vuelve e
  refine ⟨Or.inr ⟨113787+131072*u,by omega,rfl⟩,
    Or.inr ⟨b,16,by omega,Or.inl ⟨by decide,?_⟩⟩⟩
  have t := traslacion 81 20 16 113787 (2*u)
  change iterar 16 (81*(65536*(2*u)+113787)+20)=14348907*(2*u)+24913373 at t
  rw [show 65536*(2*u)+113787=113787+131072*u by omega] at t
  omega

#print axioms umbrales
#print axioms once
#print axioms diecisiete
end FamiliasSalida
