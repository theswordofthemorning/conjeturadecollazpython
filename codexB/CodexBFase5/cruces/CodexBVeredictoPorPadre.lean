import CodexBDosPruebasParaTodos
import CodexBMinimoDePatrones

/- Codex B · Calcula la posición de T^16 r con respecto a u1
   en el círculo de las unidades de 15 o 16 tritos. El valor
   obtenido se vuelve a comprobar antes de clasificar el padre. -/
namespace CodexBVeredictoPorPadre
open Salidas (iterar T)
open Reinicios (peso)
open CodexBArranque (Padre)
open CodexBDosDestinosObligados (acepta u1 d1 tramo)
open CodexBArco (eleva correcto)
open CodexBCicloTernario (posicion)
open CodexBVentanaTernaria (largo)
open CodexBDosPruebasParaTodos (basta criterio)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r a b i j n k : ℕ}

def digito (g : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,e => e
  | t+1,m,q,u,e =>
    let p := q^3%43046721
    let v := (q*u)%43046721
    let w := (q*v)%43046721
    if g%m=u%m then digito g t (3*m) p u e
    else if g%m=v%m then digito g t (3*m) p v (e+2*(m/9))
    else digito g t (3*m) p w (e+4*(m/9))

def indice (k g : ℕ) :=
  if g%3=u1%3 then digito g k 9 4 (u1%43046721) 0
  else digito g k 9 4 ((2*u1)%43046721) 1
def bien (k g i : ℕ) := decide (i<largo k) &&
  (eleva (3^(k+1)) 5 2 i*u1)%(3^(k+1)) == g%(3^(k+1))
def verifica (r : ℕ) :=
  let p := peso 16 r
  if p=13 ∨ p=14 then bien (p+1) (iterar 16 r) (indice (p+1) (iterar 16 r))
  else true

def uno (r : ℕ) :=
  let p := peso 16 r
  if p=13 then decide (indice 14 (iterar 16 r)<d1)
  else if p=14 then decide (indice 15 (iterar 16 r)<3467545)
  else decide (p≤12)

theorem arco (p : bien k (iterar 16 r) i=true) (l : n≤largo k) :
    tramo r (k+1) n ↔ i<n := by
  rw [bien,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,correcto,Nat.mod_mul_mod] at p
  constructor
  · rintro ⟨j,h,v⟩
    have u : Nat.Coprime (3^(k+1)) u1 := (show Nat.Coprime 3 u1 by decide).pow_left _
    have e : 2^i*u1 ≡ iterar 16 r [MOD 3^(k+1)] := p.2
    have t := posicion (Nat.ModEq.cancel_right_of_coprime u (e.trans v.symm)) p.1
    rwa [t,Nat.mod_eq_of_lt (h.trans_le l)]
  exact fun h=>⟨i,h,p.2⟩

theorem lectura (p : verifica r=true) : acepta r ↔ uno r=true := by
  by_cases l : peso 16 r=13
  · have b : bien 14 (iterar 16 r) (indice 14 (iterar 16 r))=true := by
      simpa only [verifica,l,or_true,true_or,ite_true] using p
    simpa [acepta,uno,l] using arco b (by decide : d1≤largo 14)
  by_cases h : peso 16 r=14
  · have b : bien 15 (iterar 16 r) (indice 15 (iterar 16 r))=true := by
      simpa only [verifica,h,or_true,true_or,ite_true] using p
    simpa [acepta,uno,h] using arco b (by decide : 3467545≤largo 15)
  simp [acepta,uno,l,h]

theorem decide_uno (p : Padre r) (h : verifica r=true) : basta r 1 ↔ uno r=true :=
  (criterio p).2.1.trans (lectura h)

end CodexBVeredictoPorPadre
#print axioms CodexBVeredictoPorPadre.arco
#print axioms CodexBVeredictoPorPadre.decide_uno
