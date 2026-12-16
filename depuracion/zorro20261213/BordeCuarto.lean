/- Primer reloj del visitante y residuos de las entradas hasta 24. -/
import UmbralCuarto
namespace BordeCuarto
open Salidas RachaDerecha DosTrasRacha CuartoRacha MetasCuarto TablaCuarto

theorem limites {k s F G A j : Nat} (g : 0<k) (e : Rama k s F)
    (b : Escala F G) (p : Entrada k A s j) :
    5≤j ∧ (G%16=1 ∧ s=0 ∧ k%16=12 ∨
      G%16=9 ∧ s+13≤j ∧ (j≤24 → s≤2) ∨ G%16=13 ∧ max 25 (s+23)≤j) := by
  obtain ⟨q,t,y⟩ : ∃ q, (q=1 ∨ q=3) ∧ G=q*F := by
    rcases b with ⟨_,a⟩|⟨_,a⟩
    · exact ⟨1,Or.inl rfl,by omega⟩
    exact ⟨3,Or.inr rfl,a⟩
  obtain ⟨_,w⟩ := UmbralCuarto.casos g e t y b p
  rcases w with a|⟨a,r⟩|a
  · exact ⟨by omega,Or.inl (by omega)⟩
  · unfold pisoNueve at r
    repeat' first | omega | split at r
  omega

theorem cinco {k s F A : Nat} (g : 0<k) (e : Rama k s F) :
    Entrada k A s 5 ↔ s=0 ∧ k%144=28 ∧ A=18*k+2 := by
  obtain ⟨G,b,_,_⟩ := valor e
  constructor
  · intro p
    have u := (limites g e b p).2
    obtain ⟨_,a,t,f,y,d,r,x⟩|l|l := necesarias e b p
    · rw [show d=0 by omega] at x
      change A=18*k+2 ∨ A=54*k+8 at x
      rcases p.1 with ⟨l,_,_⟩|⟨l,_,_⟩ <;> omega
    · obtain ⟨_,_⟩ := l; omega
    obtain ⟨_,_⟩ := l; omega
  rintro ⟨rfl,y,rfl⟩
  have f : F=81*k+21 := by obtain ⟨v,l,_,d⟩ := e; omega
  have t : G=F := by unfold Escala at b; omega
  apply VueltaCuarto.suficientes e b
  · exact Or.inr ⟨(2*k-2)/9,by omega,by omega⟩
  exact Or.inl ⟨by omega,rfl,t,f,by omega,0,rfl,Or.inl rfl⟩

def Residuo (k s G : Nat) :=
    (s=0 ∧ (k%16=4 ∨ k%16=14)) ∨ (s=1 ∧ (k%32=1 ∨ k%32=29)) ∨
    (s=2 ∧ (k%64=39 ∨ (k%64=63 ∧ 4*G=9*(81*k+21))))

theorem resto {k d x y r : Nat} (l : r<d) (h : k+d*y=r+d*x) : k%d=r := by
  rw [← Nat.add_mul_mod_self_left k d y,h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]

set_option maxHeartbeats 350000 in
theorem seis {k s F G A j : Nat} (g : 0<k) (e : Rama k s F)
    (b : Escala F G) (p : Entrada k A s j) (u : j≤24) (z : k%16≠12) :
    G%16=9 ∧ Residuo k s G := by
  have w := (limites g e b p).2
  obtain ⟨m,lim⟩ : G%16=9 ∧ s≤2 := by
    rcases w with ⟨_,_,a⟩|⟨a,_,d⟩|⟨_,d⟩
    · contradiction
    · exact ⟨a,d u⟩
    omega
  refine ⟨m,?_⟩
  obtain ⟨t,m1⟩ : ∃ t, G=16*t+9 := ⟨G/16,by rw [← m,Nat.add_comm,Nat.mod_add_div]⟩
  clear w g p u z m
  obtain ⟨v,h,l,f⟩ := e
  clear l
  have n : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases n with rfl|rfl|rfl <;> rcases b with ⟨_,r⟩|⟨_,r⟩
  · have x : k%16=4 := resto (x:=1*t) (y:=5*k+1) (by decide) (by grind)
    exact Or.inl ⟨rfl,Or.inl x⟩
  · have x : k%16=14 := resto (x:=11*t) (y:=167*k+38) (by decide) (by grind)
    exact Or.inl ⟨rfl,Or.inr x⟩
  · have x : k%32=1 := resto (x:=27*t) (y:=205*k+38) (by decide) (by grind)
    exact Or.inr (Or.inl ⟨rfl,Or.inl x⟩)
  · have x : k%32=29 := resto (x:=9*t) (y:=205*k+49) (by decide) (by grind)
    exact Or.inr (Or.inl ⟨rfl,Or.inr x⟩)
  · have x : k%64=63 := resto (x:=41*t) (y:=467*k+99) (by decide) (by grind)
    exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨x,by grind⟩⟩)
  · have x : k%64=39 := resto (x:=35*t) (y:=1196*k+291) (by decide) (by grind)
    exact Or.inr (Or.inr ⟨rfl,Or.inl x⟩)

#print axioms limites
#print axioms cinco
#print axioms seis
end BordeCuarto
