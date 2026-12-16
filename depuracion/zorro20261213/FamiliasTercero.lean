/- Lista exacta de entradas con predecesor distinto en el paso s+3. -/
import TablaTercero
namespace FamiliasTercero
open Salidas RachaDerecha DosTrasRacha CuatroPares UmbralTercero ArbolSalida
open FilaTercero TablaTercero

def Lista (k A j : Nat) :=
    (∃ t, k=8*t+0 ∧ Clase t A j cinco) ∨
    (∃ t, k=8*t+2 ∧ Clase t A j siete) ∨
    (∃ t, k=32*t+15 ∧ Clase t A j dos)

set_option maxHeartbeats 1600000

theorem ir {k A s F j : Nat} (g : 0<k) (e : Rama k s F)
    (p : Nueva k A s j) (l : j≤24) : Lista k A j := by
  have a := p.1
  have u := (cotas g e p).2.2.1 l
  obtain ⟨q,n,b,rfl,z⟩ := cuatro e p
  obtain ⟨v,h,o,rfl⟩ := e
  unfold Caso at b
  rcases u with ⟨rfl,x|x⟩|⟨rfl,x⟩
  · have c : q=1 := by omega
    subst q
    obtain ⟨t,rfl⟩ : ∃ t, k=8*t+0 := ⟨k/8,by omega⟩
    refine Or.inl ⟨t,rfl,(alcance g (by exact rfl) cert_cinco).mp ⟨a,n,by omega,rfl,?_⟩⟩
    change 3888*t+128=1*iterar n A+0
    omega
  · have c : q=3 := by omega
    subst q
    obtain ⟨t,rfl⟩ : ∃ t, k=8*t+2 := ⟨k/8,by omega⟩
    refine Or.inr (Or.inl ⟨t,rfl,(alcance g (by exact rfl) cert_siete).mp ⟨a,n,by omega,rfl,?_⟩⟩)
    change 11664*t+3296=1*iterar n A+0
    omega
  have c : q=1 := by omega
  subst q
  obtain ⟨t,rfl⟩ : ∃ t, k=32*t+15 := ⟨k/32,by omega⟩
  refine Or.inr (Or.inr ⟨t,rfl,(alcance g (by exact rfl) cert_dos).mp ⟨a,n,by omega,rfl,?_⟩⟩)
  change 34992*t+16688=1*iterar n A+0
  omega

theorem cuatro_pasos {a b G : Nat} (x : 4*b+1=G)
    (u : G%8=5) (z : a=6*G+2) : iterar 4 a=T b ∧ iterar 3 a≠b := by
  have p : b%2≠0 := by omega
  have q : iterar 3 a=2*T b := by
    change T (T (T a))=2*T b
    unfold T
    split <;> split <;> split <;> omega
  rw [sumar 3 1,q]
  change T (2*T b)=T b ∧ 2*T b≠b
  unfold T
  split <;> split <;> omega

theorem regreso {k A s F q n : Nat} (e : Rama k s F) (a : Sitio k A)
    (b : Caso F q) (z : iterar n A=6*(q*F)+2) : Nueva k A s (n+4) := by
  have u := umbral e
  obtain ⟨x,y⟩ : 4*iterar (s+2) (81*k+20)+1=q*F ∧ q*F%8=5 := by
    rcases b with ⟨l,rfl⟩|⟨l,rfl⟩ <;> omega
  have v := cuatro_pasos x y z
  refine ⟨a,?_,fun _ => ?_⟩
  · rw [sumar n 4,show s+3=s+2+1 by omega,sumar (s+2) 1]
    exact v.1
  rw [show n+4-1=n+3 by omega,sumar n 3]
  exact v.2

theorem corta {k s F : Nat} (e : Rama k s F) (p : k%8=0 ∨ k%8=2 ∨ k%32=15) : s≤2 := by
  obtain ⟨v,h,_,_⟩ := e
  apply Nat.le_of_not_lt
  intro t
  obtain ⟨m,x⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 3≤s by omega))
    (show 2^s ∣ 81*k+21 from ⟨v,h⟩)
  omega

theorem volver {k A s F j : Nat} (g : 0<k) (e : Rama k s F) (p : Lista k A j) :
    Nueva k A s j ∧ j≤24 := by
  rcases p with ⟨t,rfl,p⟩|⟨t,rfl,p⟩|⟨t,rfl,p⟩
  · obtain ⟨a,n,b,rfl,z⟩ := (alcance g (by exact rfl) cert_cinco).mpr p
    change 3888*t+128=1*iterar n A+0 at z
    refine ⟨regreso (q:=1) e a ?_ ?_,by omega⟩
    all_goals
      have l := corta e (by omega)
      obtain ⟨v,h,o,rfl⟩ := e
      try unfold Caso
      rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;> omega
  · obtain ⟨a,n,b,rfl,z⟩ := (alcance g (by exact rfl) cert_siete).mpr p
    change 11664*t+3296=1*iterar n A+0 at z
    refine ⟨regreso (q:=3) e a ?_ ?_,by omega⟩
    all_goals
      have l := corta e (by omega)
      obtain ⟨v,h,o,rfl⟩ := e
      try unfold Caso
      rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;> omega
  obtain ⟨a,n,b,rfl,z⟩ := (alcance g (by exact rfl) cert_dos).mpr p
  change 34992*t+16688=1*iterar n A+0 at z
  refine ⟨regreso (q:=1) e a ?_ ?_,by omega⟩
  all_goals
    have l := corta e (by omega)
    obtain ⟨v,h,o,rfl⟩ := e
    try unfold Caso
    rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;> omega

theorem exacta {k A s F j : Nat} (g : 0<k) (e : Rama k s F) :
    Nueva k A s j ∧ j≤24 ↔ Lista k A j :=
  ⟨fun p => ir g e p.1 p.2,volver g e⟩

#print axioms exacta
end FamiliasTercero
