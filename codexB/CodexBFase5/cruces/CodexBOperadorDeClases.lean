import CodexBExcesoDeTexto

/- Codex B · Dado el peso de las continuaciones en cada clase,
   el total de todas las primeras piezas es independiente de la
   clase de origen. Se permite cualquier conjunto de destinos. -/
namespace CodexBOperadorDeClases
open CodexBTextoDeUves CodexBInventarioDePesos CodexBAbanicoDePiezas
open CodexBPalabrasDeRed CodexBExcesoDeTexto CodexBPesoFormal
open CodexBCincoCopias (Valida)
open Pieza
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
  padres tipo extra palabras
variable {R : Type*} [CommSemiring R] {i j : ℕ}
variable (X : R) (a : ℕ → Bool)

def breve (V : ℕ → R) (j : ℕ) := if j=8 then 0 else V j
def doble (V : ℕ → R) (j : ℕ) := V 0+V 6+(if j=8 then V 1+V 3+V 7 else 0)

theorem suma14 (n r : ℕ) :
    ((cortas r).map (porPadre X a n)).sum=breve (porClase X a n) (tipo r) := by
  rw [cortas,breve];split <;> rfl

theorem suma28 (n r : ℕ) :
    ((largas r).map (porPadre X a n)).sum=doble (porClase X a n) (tipo r) := by
  rw [largas,doble,resto]
  split <;> simp only [List.map_append,List.sum_append,porClase,List.map_nil,List.sum_nil]

theorem uno (r : ℕ) :
    porPadre X a 1 r=X^extra r*breve (porClase X a 0) (tipo r) := by
  rw [porPadre,palabras,agrega_suma X _ _ (r:=r) (fun _=>rfl),suma14]

theorem mas (n r : ℕ) : porPadre X a (n+2) r=X^extra r*
    (breve (porClase X a (n+1)) (tipo r)+doble (porClase X a n) (tipo r)) := by
  rw [porPadre,palabras,junta,agrega_suma X _ _ (r:=r) (fun _=>rfl),
    agrega_suma X _ _ (r:=r) (fun _=>rfl),suma14,suma28,mul_add]

theorem primera (p : Valida i) : porClase X a 1 i=forma X (breve (porClase X a 0)) := by
  rw [porClase,funext (uno X a)]
  exact suma _ _ p

theorem siguiente (p : Valida i) (n : ℕ) : porClase X a (n+2) i=
    forma X (fun j=>breve (porClase X a (n+1)) j+doble (porClase X a n) j) := by
  rw [porClase,funext (mas X a n)]
  exact suma X (fun j=>breve (porClase X a (n+1)) j+doble (porClase X a n) j) p

theorem igual (p : Valida i) (q : Valida j) (n : ℕ) :
    porClase X a (n+1) i=porClase X a (n+1) j := by
  cases n with
  | zero => rw [primera X a p,primera X a q]
  | succ n => rw [siguiente X a p,siguiente X a q]

end CodexBOperadorDeClases
#print axioms CodexBOperadorDeClases.mas
#print axioms CodexBOperadorDeClases.primera
#print axioms CodexBOperadorDeClases.siguiente
#print axioms CodexBOperadorDeClases.igual
