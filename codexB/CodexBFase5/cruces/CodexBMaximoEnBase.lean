import CodexBCortesCriticos

/- Codex B · Control exhaustivo de las preimágenes en la fecha
   exacta 44, sin descartar las llegadas a fechas anteriores. -/
namespace CodexBMaximoEnBase
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero unica)
open CodexBFiltroDeOrigenes (posible necesaria)
open CodexBTestigosDeDieciocho (es)
open CodexBRestriccionDeColor (origen)
open CodexBTarjetas45 (Ficha finales)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes posible finales

structure Base where
  g : ℕ
  h : ℕ
  v : ℕ
  xs : List ℕ

def arbol (xs : List ℕ) : ℕ → ℕ → Bool
| 0,z => !posible z || xs.any (fun w=>es w && iterar 16 w==z)
| d+1,z => z%3==0 || (arbol xs d (2*z) &&
    (z%3 != 2 || arbol xs d ((2*z-1)/3)))

def valida (b : Base) :=
  b.xs.all (fun x=> decide (x≤b.v ∧ b.h≤2+peso 44 x)) && arbol b.xs 28 b.g
def enlaza (bs : List Base) :=
  finales.all fun a=>bs.any fun b=>b.g==a.g && b.h==a.h && b.v==a.w 0

variable {w z d : ℕ} {xs : List ℕ} {bs : List Base} {a : Ficha}

theorem contiene (p : viajero w) (e : iterar (16+d) w=z)
    (u : arbol xs d z=true) : w∈xs := by
  induction d generalizing z with
  | zero =>
    rw [add_zero] at e
    rw [arbol,←e,necesaria p,Bool.not_true,Bool.false_or,List.any_eq_true] at u
    obtain ⟨v,l,h⟩ := u
    rw [Bool.and_eq_true,beq_iff_eq] at h
    exact (unica (origen h.1) p h.2) ▸ l
  | succ d ih =>
    have g : z%3≠0 := e ▸ CodexBUmbralDeVentanas.despues p (by omega : 0<16+(d+1))
    rw [arbol,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at u
    have b := u.resolve_left g
    rw [←Nat.add_assoc,sumar,iterar,iterar,T] at e
    split at e
    · exact ih (by omega : iterar (16+d) w=2*z) b.1
    have h := b.2
    rw [show z%3=2 by omega] at h
    exact ih (by omega : iterar (16+d) w=(2*z-1)/3) h

theorem base (f : enlaza bs=true) (t : bs.all valida=true) (s : a∈finales)
    (p : viajero w) (e : iterar 44 w=a.g) : w≤a.w 0 ∧ a.h≤2+peso 44 w := by
  obtain ⟨b,g,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp f _ s)
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  have u := List.all_eq_true.mp t _ g
  rw [valida,Bool.and_eq_true] at u
  rw [←h.1.1] at e
  have l := contiene (d:=28) p e u.2
  rw [←h.2,←h.1.2]
  exact of_decide_eq_true (List.all_eq_true.mp u.1 _ l)

end CodexBMaximoEnBase
#print axioms CodexBMaximoEnBase.contiene
#print axioms CodexBMaximoEnBase.base
