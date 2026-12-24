import CodexBElMenorYLasDosCabeceras

/- Codex B · R532. Se comparan 1 y 10 como prefijos con la misma continuación. Un fallo dirigido se conserva al añadir ceros por la derecha y su primera continuación es impar. -/
namespace CodexBAgregarUnCeroTrasElPrimerUno
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBMenorContraejemplo (Menor)
open CodexBTodaClaseTieneUnaUveDelOcho (dobla)
open CodexBIdentidad (shortcut)
open CodexBElMenorYLasDosCabeceras (Banda menor llegada avanza paso_uno duplica anteriores grande impar banda indice)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Falla (d i : ℕ) := 0 < i ∧ i<2^d ∧ LlegaA1 (2^d+i) ∧ ¬LlegaA1 (2*2^d+i)
def Marca (d : ℕ) := ∃ i, Falla d i
def Primera (d : ℕ) := Marca d ∧ ∀ j<d, ¬Marca j
def Paso (d : ℕ) :=
  ∀ i, 0 < i → i<2^d → LlegaA1 (2^d+i) → LlegaA1 (2*2^d+i)

theorem par (d : ℕ) : Paso d ↔ ¬Marca d := by
  constructor
  · rintro p ⟨i,v,h,e,t⟩
    exact t (p i v h e)
  intro p i v h e
  by_contra t
  exact p ⟨i,v,h,e,t⟩

theorem doble (i : ℕ) : LlegaA1 (2*i) ↔ LlegaA1 i := (duplica i 1).symm

theorem agrega (d i : ℕ) : Falla (d+1) (2*i) ↔ Falla d i := by
  unfold Falla
  rw [pow_succ,show 2^d*2+2*i=2*(2^d+i) by ring,
    show 2*(2^d*2)+2*i=2*(2*2^d+i) by ring,doble,doble]
  rw [show (0<2*i) ↔ 0 < i by omega,show (2*i<2^d*2) ↔ i<2^d by omega]

theorem persiste (h : Marca d) (g : d≤k) : Marca k := by
  induction k, g using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    obtain ⟨j,t⟩ := ih
    exact ⟨_,(agrega k j).mpr t⟩

theorem impar_sufijo (v : Primera d) (g : Falla d i) : i%2=1 := by
  cases d with
  | zero => obtain ⟨h,l,_⟩ := g;rw [pow_zero] at l;omega
  | succ d =>
    by_contra h
    have w : Falla (d+1) (2*(i/2)) := by rwa [show 2*(i/2) = i by omega]
    exact v.2 d (by omega) ⟨_,(agrega d _).mp w⟩

theorem antes (t : Menor n) (h : Marca d) : n<3*2^d := by
  obtain ⟨i,_,u,_,f⟩ := h
  have v := t.2.2 _ (by positivity : 0<2*2^d+i) f
  omega

theorem primero (t : Menor n) (h : Marca d) (g : 3*2^d≤2*n) : Primera d := by
  refine ⟨h,fun j l b=>?_⟩
  have a := antes t b
  have c := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤d from l)
  rw [pow_succ] at c
  omega

theorem debajo (p : Paso d) (h : k≤d) : Paso k :=
  (par k).mpr fun b=>(par d).mp p (persiste b h)

end CodexBAgregarUnCeroTrasElPrimerUno
#print axioms CodexBAgregarUnCeroTrasElPrimerUno.par
#print axioms CodexBAgregarUnCeroTrasElPrimerUno.doble
#print axioms CodexBAgregarUnCeroTrasElPrimerUno.agrega
#print axioms CodexBAgregarUnCeroTrasElPrimerUno.persiste
#print axioms CodexBAgregarUnCeroTrasElPrimerUno.impar_sufijo
#print axioms CodexBAgregarUnCeroTrasElPrimerUno.antes
#print axioms CodexBAgregarUnCeroTrasElPrimerUno.primero
#print axioms CodexBAgregarUnCeroTrasElPrimerUno.debajo
