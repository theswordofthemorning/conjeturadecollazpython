import CodexBAvocetasCotaParaDosParejas

/- Codex B · R773 · Avocetas. Se escribe x=r+16X y C=c+16(X+Z) con r<c≤r+16. Las dos incógnitas X y Z son naturales. Cada encuentro de los cuatro últimos pasos da una recta. -/
namespace CodexBAvocetasRectasDeCuatroRelojes
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (factor)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

structure Recta where
  a : ℤ
  b : ℤ
  e : ℤ

def Recta.pasa (f : Recta) (X Z : ℕ) := f.a*X+f.b*Z+f.e=0

def linea (r c p q i j : ℕ) : Recta :=
  let A := (factor i (peso i (r+c*p)):ℤ)
  let B := (factor j (peso j (r+c*q)):ℤ)
  ⟨A*(p+1)-B*(q+1),A*p-B*q,(iterar i (r+c*p):ℤ)-iterar j (r+c*q)⟩

variable {x C i j : ℕ}

theorem descompone (l : x<C) :
    ∃ r<16, ∃ z<16, ∃ X Z, x=r+16*X ∧ C=r+z+1+16*(X+Z) := by
  exact ⟨x%16,by omega,(C-x-1)%16,by omega,x/16,(C-x-1)/16,by omega,by omega⟩

theorem valor (l : i≤4) (r c p X Z : ℕ) :
    iterar i (r+16*X+(c+16*(X+Z))*p)=iterar i (r+c*p)+
      factor i (peso i (r+c*p))*(X+(X+Z)*p) := by
  have t : 2^i*2^(4-i)=16 := by rw [←pow_add,Nat.add_sub_of_le l];rfl
  have u : r+16*X+(c+16*(X+Z))*p=r+c*p+2^i*(2^(4-i)*(X+(X+Z)*p)) := by
    rw [←mul_assoc,t]
    ring
  rw [u,(alzar ..).1,factor]
  ring

theorem cumple (l : i≤4) (h : j≤4) (r c p q X Z : ℕ)
    (e : iterar i (r+16*X+(c+16*(X+Z))*p)=iterar j (r+16*X+(c+16*(X+Z))*q)) :
    (linea r c p q i j).pasa X Z := by
  rw [valor l,valor h] at e
  zify at e
  unfold Recta.pasa linea
  dsimp only
  linear_combination e

end CodexBAvocetasRectasDeCuatroRelojes
#print axioms CodexBAvocetasRectasDeCuatroRelojes.descompone
#print axioms CodexBAvocetasRectasDeCuatroRelojes.valor
#print axioms CodexBAvocetasRectasDeCuatroRelojes.cumple
