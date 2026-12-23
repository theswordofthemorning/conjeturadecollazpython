import CodexBEnlaceDeV
import CodexBPadresCadena

/- Codex B · La igualdad que une dos V se puede leer en ambos
   sentidos. Fijando un viajero se conocen su vecino y el padre
   de ese vecino, si existe, dentro de esta regla. -/
namespace CodexBNudoDeV
open Salidas Reinicios IgualdadIdentitaria CodexBArranque CodexBPadresAltos
open CodexBUltimoBrazo CodexBAjusteEnlace CodexBAjusteDeSalida CodexBEnlaceDeV
open CodexBRachaDeEnlace CodexBPadresCadena
attribute [local irreducible] T iterar peso camino QuinceMenos.pendientes
variable {x y z t r s f a b k : ℕ}

def En (r x : ℕ) := Padre r ∧ x%589824=r

def Nudo (r s x y : ℕ) :=
  En r x ∧ En s y ∧ Racha 64 (iterar 16 x) (2^baja s*V y)

theorem dentro (p : Padre r) (n : ℕ) : En r (P r n) :=
  ⟨p,by rw [P,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (CodexBTachaPadres.padres.2 _ p).2]⟩

theorem origen (p : En r x) : x=P r (x/589824) := by
  rw [P,←p.2,Nat.mod_add_div]

theorem sale (p : Padre r) (q : Padre s) :
    Enlace r s (bitsV s) (tritosV r) (Nudo r s) := by
  have h : V s<2^16*3^3 := by
    have v := (CodexBTachaPadres.padres.2 _ q).2
    rw [V];omega
  obtain ⟨u,a,v,b,e⟩ := fija (a:=64) p (by decide) h (giro q).2.2
  have j : 64-3+(2+peso 16 r)=tritosV r := by rw [tritosV];omega
  rw [j] at b e
  refine ⟨u,a,v,b,fun n=>⟨dentro p _,dentro q _,?_⟩⟩
  rw [Racha,show V (P s (v+3^tritosV r*n))=
    V s+2^16*3^3*(v+3^tritosV r*n) by rw [V,V,P];ring]
  exact e n

theorem cuatro (p : En r x) : x%4=3 := by
  obtain ⟨a,_,l,_⟩ := rasgo (todas p.1)
  have b := l 2 (by decide) (by decide)
  have u : r%4=3 := by
    by_contra! f
    have q : T r%2=0 := by rw [T,ite_eq_right (by omega)];omega
    rw [peso,a,peso,q,peso] at b
    exact absurd b (by decide)
  have v := p.2
  omega

theorem una_potencia (u : V x%4=2) (v : V y%4=2) (h : a<b) : 2^a*V x≠2^b*V y := by
  obtain ⟨d,c⟩ := Nat.exists_eq_add_of_le h.le
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
  rw [c,pow_add,mul_assoc]
  intro e
  have g := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^a) e
  rw [pow_succ',mul_assoc] at g
  obtain ⟨t,l⟩ : 2∣V y := by omega
  rw [l,←mul_assoc (2^j),mul_comm (2^j) 2,mul_assoc 2 (2^j)] at g
  omega

theorem adelante (p : Nudo r s x y) (q : Nudo t f x z) : s=f ∧ y=z := by
  have h := p.2.2
  have k := q.2.2
  rw [Racha] at h k
  have e := Nat.eq_of_mul_eq_mul_left (by decide : 0<2^64) (h.symm.trans k)
  have u := Nat.add_right_cancel e
  clear h k e
  have a : V y%4=2 := by have := cuatro p.2.1;rw [V];omega
  have b : V z%4=2 := by have := cuatro q.2.1;rw [V];omega
  have v : baja s=baja f := le_antisymm
    (le_of_not_gt fun l=>una_potencia b a l u.symm)
    (le_of_not_gt fun l=>una_potencia a b l u)
  rw [v] at u
  have d := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^baja f) u
  have j : y=z := by rw [V,V] at d;omega
  exact ⟨by rw [←p.2.1.2,←q.2.1.2,j],j⟩

theorem no_menor (p : En r x) (q : En s y) (e : iterar 16 y=iterar 16 x) : x≤y := by
  have m : x%589824∈QuinceMenos.pendientes := p.2.symm ▸ p.1
  by_contra! l
  have u := (regla m le_rfl rfl).rango
  have a : 0<y := by rw [origen q];exact positivo q.1 _
  have v := ((universal m le_rfl rfl).1 y 16 ⟨a,l,e⟩).2.2
  omega

theorem inyectiva (p : En r x) (q : En s y) (e : iterar 16 y=iterar 16 x) : x=y :=
  le_antisymm (no_menor p q e) (no_menor q p e.symm)

theorem atras (p : Nudo r s x z) (q : Nudo t f y z) : r=t ∧ x=y := by
  have f0 : s=f := p.2.1.2.symm.trans q.2.1.2
  have h := p.2.2
  rw [f0,Racha] at h
  have g := Nat.eq_of_mul_eq_mul_left (by decide : 0<3^64) (Eq.trans q.2.2 h.symm)
  have d := inyectiva p.1 q.1 (Nat.add_right_cancel g)
  exact ⟨by rw [←p.1.2,←q.1.2,d],d⟩

end CodexBNudoDeV
#print axioms CodexBNudoDeV.sale
#print axioms CodexBNudoDeV.cuatro
#print axioms CodexBNudoDeV.inyectiva
#print axioms CodexBNudoDeV.adelante
#print axioms CodexBNudoDeV.atras
