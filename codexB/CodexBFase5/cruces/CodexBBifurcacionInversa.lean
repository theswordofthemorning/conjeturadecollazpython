import CodexBPrevioDeV
import CodexBTresResiduos

/- Codex B · En la lectura abierta no se pueden prolongar
   las dos alternativas hacia atrás. Si solo se prolonga la corta,
   su primer antecesor necesariamente usa el paso largo. -/
namespace CodexBBifurcacionInversa
open Salidas Reinicios CodexBArranque CodexBRestosDeEntrada CodexBPrevioDeV
open CodexBDosExcepciones CodexBNudoCorto CodexBUltimoBrazo CodexBTextoDeUves
open CodexBLecturaUnica Pieza CodexBCincoPuertas
open CodexBNudoDeV (En)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s m x y z w t v : ℕ} {d : Pieza}

theorem puerta_unica (a : Nudo t m w y) (h : V y%6561=3178) :
    ∃ j, iterar 16 w=1983+4096*j ∧ V y=3178+6561*j := by
  obtain ⟨j,k,e⟩ := clave a
  rw [e,Nat.add_mul_mod_self_left] at h
  have q : puerta m=1983 := by
    rw [puerta] at h ⊢
    split_ifs at h ⊢ <;> first | rfl | exact absurd h (by decide +kernel)
  rw [q,show iterar 12 1983=3178 by decide +kernel] at e
  exact ⟨j,by rwa [q] at k,e⟩

theorem tres_ecuaciones (p : En r x) (h : 4*iterar 16 x=9*V y+14) (a : Nudo t m w y) :
    4*iterar 16 w=9*V x+26 ∨ 4*iterar 16 w=27*V x+50 ∨ 4*iterar 16 w=9*V x+22 := by
  obtain ⟨b,u⟩ := tres p h a
  obtain ⟨j,k,e⟩ := puerta_unica a b
  rw [V]
  have q := (alzar 16 (x%65536) (x/65536)).1
  rw [show 2^16=65536 by decide,Nat.mod_add_div] at q
  rcases u with u|u|u
  · rw [u,show iterar 16 5147=125252 by decide +kernel,
      show peso 16 5147=13 by decide +kernel] at q
    left;omega
  · rw [u,show iterar 16 28415=2073869 by decide +kernel,
      show peso 16 28415=14 by decide +kernel] at q
    right;left;omega
  rw [u,show iterar 16 31847=774791 by decide +kernel,
    show peso 16 31847=13 by decide +kernel] at q
  right;right;omega

theorem sin_previo (p : En r x) (h : 4*iterar 16 x=9*V y+14) (a : Nudo t m w y) :
    ¬previo x := by
  have f := CodexBTresResiduos.fuera_si a.1 (tres_ecuaciones p h a)
  intro g
  exact (resto g).elim f.1 f.2

theorem separa (p : Nudo r s x z) (e : entera (dos r s)) (a : Cita m s 14 y z)
    (g : enlace d w y) : paso d=2 ∧ ¬previo x := by
  have h := segunda p e a ⟨d,w,g⟩
  cases d with
  | una t u => exact (corta_imposible p.1 h g).elim
  | dos t u => exact ⟨rfl,sin_previo p.1 h g⟩

end CodexBBifurcacionInversa
#print axioms CodexBBifurcacionInversa.puerta_unica
#print axioms CodexBBifurcacionInversa.tres_ecuaciones
#print axioms CodexBBifurcacionInversa.separa
