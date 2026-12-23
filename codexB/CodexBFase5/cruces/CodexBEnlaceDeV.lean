import CodexBUltimoBrazo

/- Codex B · En una mano el último visitante de una lista. En la
   otra, el viajero de cualquier padre que produce la V en un paso. -/
namespace CodexBEnlaceDeV
open Salidas Reinicios IgualdadIdentitaria CodexBArranque CodexBPadresAltos
open CodexBUltimoBrazo CodexBAjusteEnlace CodexBAjusteDeSalida CodexBTramosAltos
attribute [local irreducible] T iterar peso camino QuinceMenos.pendientes
variable {r s : ℕ}

def baja (s : ℕ) :=
  if s%9=0 then 9 else if s%9=1 then 7 else if s%9=3 then 3 else
  if s%9=6 then 15 else 13

def bitsV (s : ℕ) := 16+64+baja s
def tritosV (r : ℕ) := 63+peso 16 r

theorem giro (q : Padre s) : 0<baja s ∧ baja s≤15 ∧ 3^3∣2^baja s*V s+1 := by
  have a := (rasgo (todas q)).2.1
  rcases a with d|d|d|d|d <;> norm_num [baja,d,V] <;> omega

theorem rasgos (q : Padre s) (t : ℕ) : P s t%2=1 ∧ V (P s t)%9≠7 := by
  obtain ⟨a,b,_⟩ := rasgo (todas q)
  rw [V,P]
  omega

theorem positivo (p : Padre r) (t : ℕ) : 0<P r t := by
  have a := (CodexBTachaPadres.padres.2 _ p).1
  rw [P];omega

theorem enlace (p : Padre r) (q : Padre s) :
    Enlace r s (bitsV s) (tritosV r) (Cierre (bitsV s+tritosV r)) := by
  obtain ⟨i,l,d⟩ := giro q
  have h : V s<2^16*3^3 := by
    have v := (CodexBTachaPadres.padres.2 _ q).2
    rw [V];omega
  obtain ⟨u,a,v,b,e⟩ := fija (a:=64) p (by decide) h d
  have j : 64-3+(2+peso 16 r)=tritosV r := by rw [tritosV];omega
  rw [j] at b e
  refine ⟨u,a,v,b,fun n=>?_⟩
  obtain ⟨g,t,c⟩ := principio p (u+2^(bitsV s)*n)
  obtain ⟨z,z'⟩ := rasgos q (v+3^(tritosV r)*n)
  rw [show bitsV s+tritosV r=16+peso 16 r+128+baja s-1 by rw [bitsV,tritosV];omega]
  refine arma g t c (positivo p _) z z' i l ?_
  rw [CodexBRachaDeEnlace.Racha,show V (P s (v+3^tritosV r*n))=
    V s+2^16*3^3*(v+3^tritosV r*n) by rw [V,V,P];ring]
  exact e n

end CodexBEnlaceDeV
#print axioms CodexBEnlaceDeV.giro
#print axioms CodexBEnlaceDeV.enlace
