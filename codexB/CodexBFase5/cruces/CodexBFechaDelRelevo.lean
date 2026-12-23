import CodexBNadieAntesDe16
import CodexBDistanciaDeLaRed

/- Codex B · Certificado por búsqueda inversa. Si el valor no puede
   ser el origen de un padre o es múltiplo de tres, se ahorra una
   consulta de tabla o una expansión respectivamente. -/
namespace CodexBFechaDelRelevo
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero en)
open CodexBAlcanceDeUnRelevo (fecha radio opcion antes)
open CodexBSemillaLigera (tabla tabla_ok)
open CodexBNadieAntesDe16 (presente)
open CodexBRedDePlazo (evita sin)
attribute [local irreducible] T iterar tabla QuinceMenos.pendientes
variable {x y z w D d i j e a b k : ℕ}

def descarta (z : ℕ) := z%4 != 3 || !tabla.testBit (z%589824)
def revisa : ℕ → ℕ → Bool
| 0,z => descarta z
| d+1,z => descarta z && (z%3==0 ||
    (revisa d (2*z) && (z%3 != 2 || revisa d ((2*z-1)/3))))

theorem distinto (u : revisa d z=true) (p : viajero z) : False := by
  have v := CodexBNudoDeV.cuatro (en p)
  have b : tabla.testBit (z%589824)=true := by rw [tabla_ok];exact presente p
  cases d <;> simp [revisa,descarta,v,b] at u

theorem ausente (u : revisa d z=true) (p : viajero w) (l : i≤d) (h : iterar i w=z) :
    False := by
  induction d generalizing i z with
  | zero =>
    rw [show i=0 by omega,iterar] at h
    exact distinto u (h ▸ p)
  | succ d ih =>
    cases i with
    | zero =>
      rw [iterar] at h
      exact distinto u (h ▸ p)
    | succ i =>
      have c : z%3≠0 := h ▸ CodexBUmbralDeVentanas.despues p (by omega : 0< i+1)
      rw [revisa,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at u
      have t := u.2.resolve_left c
      rw [Bool.and_eq_true] at t
      rw [sumar,iterar,iterar,T] at h
      split at h
      · exact ih t.1 (by omega : i≤d) (by omega)
      have f := t.2
      rw [show z%3=2 by omega] at f
      exact ih (z:=(2*z-1)/3) f (by omega : i≤d) (by omega)

theorem primera (p : viajero w) (l : j+1≤D) (g : iterar (j+1) w=z)
    (c : revisa j z=true) : fecha D z=j+1 := by
  apply le_antisymm (antes p l g)
  by_contra! a
  obtain ⟨_,v,t,h⟩ := (opcion D z).resolve_left (by omega)
  exact ausente c t (by omega) h

theorem proximo (h : radio D x k=a) (t : iterar a x=z) (f : fecha D z=b) :
    radio D x (k+1)=a+(D-b) := by rw [radio,h,t,f]

def distintas : ℕ → ℕ → ℕ → ℕ → Bool
| 0,e,x,y => evita e y x
| d+1,e,x,y => evita e y x && distintas d e (T x) y

theorem separa (c : distintas d e x y=true) (a : i≤d) (b : j≤e) :
    iterar i x≠iterar j y := by
  induction d generalizing x i with
  | zero =>
    rw [show i=0 by omega,iterar]
    exact (sin c b).symm
  | succ d ih =>
    rw [distintas,Bool.and_eq_true] at c
    cases i with
    | zero => rw [iterar];exact (sin c.1 b).symm
    | succ i => rw [iterar];exact ih c.2 (by omega)

end CodexBFechaDelRelevo
#print axioms CodexBFechaDelRelevo.primera
#print axioms CodexBFechaDelRelevo.proximo
#print axioms CodexBFechaDelRelevo.separa
