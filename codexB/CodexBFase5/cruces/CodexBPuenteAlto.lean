import CodexBRachaDeEnlace
import CodexBAjusteDeSalida

/- Codex B · De cualquier padre a cualquier padre coprimo con 3.
   El viajero permanece estrictamente sobre su inicio desde el
   primer paso. El precio de cada enlace se conoce por los restos. -/
namespace CodexBPuenteAlto
open Salidas Reinicios IgualdadIdentitaria CodexBArranque CodexBPadresAltos
open CodexBAjusteEnlace CodexBAjusteDeSalida CodexBTramosAltos CodexBRachaDeEnlace
attribute [local irreducible] T iterar peso camino QuinceMenos.pendientes
variable {r s x y z m n a b l : ℕ}

def Paso (d x y : ℕ) := x<y ∧ Alto x y d ∧ Tope x d (131072*y)

theorem trans (p : Paso m x y) (q : Paso n y z) : Paso (m+n) x z :=
  ⟨p.1.trans q.1,une p.2.1 q.2.1,junta_tope p.2.1.1
    (aumenta p.2.2 (Nat.mul_le_mul_left _ q.1.le)) q.2.2⟩

theorem cola (p : Alto x (2^l*y) n) (h : x<y) : Alto x y (n+l) := by
  have e := divisiones y l
  refine ⟨by rw [camino_suma,p.1,e.1],?_⟩
  intro i g f
  by_cases v : i≤n
  · exact p.2 _ g v
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
  rw [camino_suma,p.1]
  exact lt_of_lt_of_le h (e.2.2 k (by omega))

theorem cruza (p : Alto x z m) (q : Tope x m (131072*x)) (c : 2*x<z)
    (h : l≤5) (e : Racha 8 z (2^l*y)) : Paso (m+2*8+l) x y := by
  have b : 2^l*y≤32*y := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
  have v : x<y := by rw [Racha] at e;omega
  obtain ⟨f,g,_⟩ := CodexBRachaDeEnlace.avanza e
  have t := une p f
  refine ⟨v,cola t v,junta_tope t.1 ?_ ?_⟩
  · exact junta_tope p.1 (aumenta q (by omega)) (aumenta g (by omega))
  exact aumenta (divisiones y l).2.1 (by omega)

def bajadas (s : ℕ) := if s%9=1 then 3 else 5
def bits (s : ℕ) := 16+8+bajadas s
def tritos (r : ℕ) := 8+peso 16 r

theorem giro (f : s∈unidades) : bajadas s≤5 ∧ 3^2∣2^bajadas s*s+1 := by
  obtain ⟨p,h⟩ := filtro.mp f
  have u := (rasgo (todas p)).2.1
  rw [bajadas]
  split <;> norm_num <;> omega

theorem enlace (p : Padre r) (q : s∈unidades) :
    Enlace r s (bits s) (tritos r) (Paso (bits s+tritos r)) := by
  obtain ⟨l,d⟩ := giro q
  have h : s<2^16*3^2 := (CodexBTachaPadres.padres.2 _ (filtro.mp q).1).2
  obtain ⟨u,a,v,b,e⟩ := fija (a:=8) p (by decide) h d
  have j : 8-2+(2+peso 16 r)=tritos r := by rw [tritos];omega
  rw [j] at b e
  refine ⟨u,a,v,b,fun n=>?_⟩
  obtain ⟨i,t,c⟩ := principio p (u+2^(bits s)*n)
  rw [show bits s+tritos r=16+peso 16 r+2*8+bajadas s by rw [bits,tritos];omega]
  exact cruza i t c l (e n)

end CodexBPuenteAlto
#print axioms CodexBPuenteAlto.cruza
#print axioms CodexBPuenteAlto.trans
#print axioms CodexBPuenteAlto.enlace
