import CodexBDesde327679

/- Codex B · Todos los padres exigen el trito 23, incluso
   conservando 99 bits. El mismo padre 327679 da el testigo
   para cualquiera de los 6800 destinos. -/
namespace CodexBTritoUniversal
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBUltimoBrazo CodexBDesde327679
open CodexBNudoCorto CodexBTextoDeUves CodexBDosExcepciones
open CodexBRedDeOmar CodexBCortesPorPadre CodexBPeriodoPorPadre
open CodexBFilasDeLectura CodexBPrevioDeV
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s x y z b v : ℕ}

theorem falta14 (p : Nudo 327679 s x y) (a : Cita r s 14 z (y+589824*salto)) : False := by
  let d := Pieza.una r s
  have i : total [d]≤22 := by
    rw [total,total,add_zero]
    have := CodexBBandaDeCatorce.precioMax (d:=d) (x:=z) (y:=y+589824*salto) a
    rw [show paso d=1 from rfl] at this
    omega
  have m : CodexBRectasDeRed.fin [d] ∣ 589824*salto := by
    rw [CodexBRectasDeRed.fin,salto]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ i) _)
  have j : y+589824*salto ≡ y [MOD 589824*salto] := Nat.add_mod_right _ _
  have h : lee [d] z (y+589824*salto) := (simple _ _ _).mpr a
  obtain ⟨w,g⟩ := CodexBRectasDeRed.atras h (j.of_dvd m)
  exact falta p ((simple _ _ _).mp g)

theorem aislado (p : Nudo 327679 s x y) : ¬previo (y+589824*salto) := by
  rintro ⟨d,z,h⟩
  cases d with
  | una r t =>
    rw [enlace] at h
    have u := h.2.1.2
    rw [Nat.add_mul_mod_self_left,p.2.1.2] at u
    subst t
    exact falta14 p h
  | dos r t =>
    rw [enlace] at h
    have u := h.2.1.2
    rw [Nat.add_mul_mod_self_left,p.2.1.2] at u
    subst t
    exact falta28 p h

theorem sale (p : Nudo r s x y) : ¬Minima y := by
  intro f
  have q : enlace (Pieza.dos r s) x y := p
  exact (CodexBSufijoDeCinco.orden q).not_ge
    (f x ⟨y,_,_,CodexBRutaAbierta.quieta _,CodexBRutaAbierta.una q⟩)

theorem queda (p : Nudo 327679 s x y) (h : iterar 16 y%4=0) :
    Minima (y+589824*salto) := by
  apply CodexBCertificaMinimo.simple _ (CodexBCertificaMinimo.base _ (aislado p))
  apply CodexBDetenidaPorCuatro.termina
  rw [show 589824*salto=2^18*(9*2^97*3^22) from by decide]
  exact CodexBDetenidaPorCuatro.conserva h _

theorem cambia (p : Padre s) : ¬Periodo s (2^99*3^22) := by
  obtain ⟨_,_,a,h⟩ := existe p
  exact testigo a.2.1 (sale a) (queda a h)

theorem trito (p : Padre s) (e : cifras s=23) : ¬Periodo s (periodo s/3) := by
  intro h
  apply cambia p
  apply multiplo h
  rw [periodo,e,show (23:ℕ)=22+1 from rfl,pow_succ,←mul_assoc,
    Nat.mul_div_cancel _ (by decide : 0<3)]
  exact Nat.mul_dvd_mul_right
    (Nat.pow_dvd_pow 2 (by have := (limites s).1;omega : 14*unidades s≤99)) _

end CodexBTritoUniversal
#print axioms CodexBTritoUniversal.falta14
#print axioms CodexBTritoUniversal.aislado
#print axioms CodexBTritoUniversal.queda
#print axioms CodexBTritoUniversal.cambia
#print axioms CodexBTritoUniversal.trito
