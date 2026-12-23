import CodexBPesoDeBifurcacion

/- Codex B · El cociente mínimo por cada 14 pasos es 19683/16384.
   Cinco unidades bastan para rebasar la distancia que separa
   las dos entradas de cualquier bifurcación abierta. -/
namespace CodexBCincoUnidades
open Salidas Reinicios CodexBArranque CodexBUltimoBrazo CodexBRestosDeEntrada
open CodexBNudoDeV (En origen)
open CodexBTextoDeUves CodexBCincoPuertas CodexBNudoCorto CodexBDosExcepciones
open CodexBPrevioDeV CodexBBifurcacionInversa Pieza
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s m x y z w t : ℕ} {d : Pieza}

def cerca (a b : ℕ) := 16384^5*(a+1)<19683^5*(b+1)

theorem once (p : En r x) : 177147*(x+1)≤65536*(iterar 16 x+1) := by
  have e := CodexBDesfaseDiez.inferior 16 x
  have a : 11≤peso 16 x := by rw [origen p,traslada _ le_rfl];exact (ancho p).1
  exact (Nat.mul_le_mul_right (x+1) (Nat.pow_le_pow_right (by decide) a)).trans e

theorem simple (h : Nudo r s x z) (a : Cita m s 14 y z) : cerca x y := by
  have e := once h.1
  unfold cerca
  rcases CodexBDosLecturas.dos h a with u|u <;> rw [V] at u <;> omega

theorem doble (p : En r x) (h : 4*iterar 16 x=9*V y+14) (a : Nudo t m w y) :
    cerca w x := by
  have e := once a.1
  have b : 5147≤x := by have := (tres p h a).2;omega
  unfold cerca
  rcases tres_ecuaciones p h a with f|f|f
  · rw [V] at f;omega
  · have d := CodexBPesoDeBifurcacion.doce a.1 f
    have g : 531441*(w+1)≤65536*(iterar 16 w+1) :=
      (Nat.mul_le_mul_right (w+1) (Nat.pow_le_pow_right (by decide) d)).trans
        (CodexBDesfaseDiez.inferior 16 w)
    rw [V] at f;omega
  rw [V] at f;omega

theorem ganancia (p : enlace d x y) :
    19683^paso d*(x+1)<16384^paso d*(y+1) := by
  cases d with
  | una r s =>
    rw [enlace] at p
    have g := (CodexBIntermedioNecesario.necesario p).1
    have u := CodexBDesfaseDiez.inferior 14 x
    rw [p.2.2,V] at u
    have b : 10≤peso 14 x := by rw [origen p.1,traslada _ (by decide : 14≤16)];exact g
    have a := (Nat.mul_le_mul_right (x+1)
      (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) b)).trans u
    rw [CodexBTextoDeUves.paso];omega
  | dos r s =>
    rw [enlace] at p
    have g := (CodexBPasoVeintiocho.pasos (cinco p.2.1.1) p).1
    have b : 19≤peso 28 x := by have := (ancho p.1).1;omega
    have u := CodexBDesfaseDiez.inferior 28 x
    rw [p.2.2.2,V] at u
    have a := (Nat.mul_le_mul_right (x+1)
      (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) b)).trans u
    rw [CodexBTextoDeUves.paso];omega

end CodexBCincoUnidades
#print axioms CodexBCincoUnidades.simple
#print axioms CodexBCincoUnidades.doble
#print axioms CodexBCincoUnidades.ganancia
