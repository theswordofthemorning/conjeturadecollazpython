import CodexBCorteCatorce

/- Codex B · Si una construcción proporciona todas las filas
   de una casilla normalizada de la misma resolución dentro
   de otra, ambas relaciones coinciden. -/
namespace CodexBAgotaSubfamilia
open Salidas Reinicios CodexBArranque CodexBNudoDeV CodexBUnionCorta
open CodexBAjusteEnlace CodexBFichaCorta CodexBBalanzaV CodexBUltimoBrazo
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s m x y z d : ℕ} {f : Ficha} {R : ℕ → ℕ → Prop}

theorem agota (p : Cadena r s f) (q : Enlace r s f.bits f.tritos R)
    (sub : ∀ {u v}, R u v → f.relacion u v) : f.relacion x y ↔ R x y := by
  refine ⟨?_,fun a=>sub a⟩
  intro a
  obtain ⟨u,t,v,_,h⟩ := q
  have b : f.relacion (P r u) (P s v) :=
    sub (by simpa only [mul_zero,add_zero] using h 0)
  obtain ⟨g,k⟩ := p.padres a
  rw [origen g,origen k] at a ⊢
  obtain ⟨n,e,w⟩ := CodexBFilaExactaV.serie t (quita (p.saldo b a))
  rw [e,w]
  exact h _

theorem relevo (q : En m y) (e : 0<d) : iterar d (V y)=iterar d y := by
  have h : T (V y)=T y := by
    have := cuatro q
    rw [T,V,ite_eq_left (by omega),T,ite_eq_right (by omega)]
  cases d with
  | zero => omega
  | succ d => simp only [iterar,h]

theorem hereda (q : En m y) (e : iterar 14 x=V y) (l : 0<d) :
    iterar (14+d) x=iterar d y := by rw [sumar,e,relevo q l]

end CodexBAgotaSubfamilia
#print axioms CodexBAgotaSubfamilia.agota
#print axioms CodexBAgotaSubfamilia.relevo
#print axioms CodexBAgotaSubfamilia.hereda
