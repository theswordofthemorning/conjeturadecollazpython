import CodexBPeriodoPorPadre

/- Codex B · Si en el paso 16 se ve un múltiplo de cuatro no
   arranca ninguna pieza de la red. Un destino corto necesitaría
   el resto 3 módulo 16, que baja al cuarto paso. -/
namespace CodexBDetenidaPorCuatro
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBPadresAltos CodexBUltimoBrazo
open CodexBNudoDeV (En origen)
open CodexBNudoCorto CodexBCincoPuertas CodexBCertificaMinimo
open CodexBTextoDeUves CodexBRutaAbierta CodexBDosExcepciones
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s x y z n : ℕ}

theorem cuatro (p : En r x) : x%16≠3 := by
  intro h
  have g := (rasgo (todas p.1)).2.2.1 4 (by decide) (by decide)
  have w := (alzar 4 3 (x/16)).2
  rw [show 3+2^4*(x/16)=x by omega,origen p,traslada _ (by decide : 4≤16),
      show peso 4 3=2 by decide +kernel] at w
  rw [w] at g
  exact absurd g (by decide)

theorem excluye (p : iterar 16 x%4=0) (a : Cita r s 14 x y) : False := by
  have g := CodexBAgotaSubfamilia.hereda a.2.1 a.2.2 (by decide : 0<2)
  have q := CodexBDosLecturas.dos_pasos (CodexBNudoDeV.cuatro a.2.1)
  rw [V] at q
  change iterar 16 x=iterar 2 y at g
  exact cuatro a.2.1 (by omega)

theorem termina (p : iterar 16 x%4=0) : Termina x := by
  intro y n h
  rcases primera h with u|⟨d,w,k,_,e,_⟩
  · exact u.2
  cases d with
  | una r s => exact (excluye p e).elim
  | dos r s =>
    rw [enlace] at e
    obtain ⟨j,f⟩ := e.2.2.1
    rw [puerta] at f;split_ifs at f <;> omega

theorem conserva (p : iterar 16 x%4=0) (n : ℕ) :
    iterar 16 (x+2^18*n)%4=0 := by
  rw [show 2^18*n=2^16*(4*n) by ring,(alzar _ _ _).1,
    mul_left_comm (3^_) 4,Nat.add_mul_mod_self_left,p]

end CodexBDetenidaPorCuatro
#print axioms CodexBDetenidaPorCuatro.cuatro
#print axioms CodexBDetenidaPorCuatro.termina
#print axioms CodexBDetenidaPorCuatro.conserva
