import CodexBReservaConImpulso

/- Codex B · Para cualquier longitud exacta de uno a diez, la
   primera bajada puede tardar más que cualquier plazo dado. -/
namespace CodexBDiezSinPlazo
open Salidas (T iterar)
open Reinicios (peso)
open CodexBArranque (P traslada)
open CodexBNudoDeV (En origen)
open CodexBCadenasDeVeintisiete (pasa PadreW ultimo)
open CodexBListaProtegida (protegida lee)
open CodexBListasDeCincoNiveles (realiza)
open CodexBOnceCruces (suelo)
open CodexBMargenDeDiez (alta arriba propaga sigue)
open CodexBExactamenteDoscientosNoventaYOcho (repite alto datos)
open CodexBImpulsoDelUltimo (lanza margen)
open CodexBReservaConImpulso (todas)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 512
variable {x y n k : ℕ}

def fila (n : ℕ) := alto :: List.replicate n alto

theorem final (r : PadreW) (n : ℕ) : ultimo r (fila n)=alto := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => exact ih alto

theorem demora (p : pasa (fila n) y x) (f : lanza k x) (l : n≤9) :
    arriba (27*(n+1)+(19+k)) y := by
  obtain ⟨z,e,c,t⟩ := p
  have a : alta n (27*n+(19+k)) z := by
    apply propaga n (L:=[]) (x:=x) datos.1 e (by simpa using t)
    intro v h b
    rw [pasa] at b
    exact margen (by rwa [b]) (by rw [origen h,traslada _ le_rfl,datos.1])
  intro i g b
  rcases le_or_gt i 27 with h|h
  · exact c.sigue_alto i g (by omega)
  obtain ⟨j,d⟩ := Nat.exists_eq_add_of_le h.le
  have v := a j (by omega) (by omega)
  have w := suelo c
  rw [d,sigue c (by omega)]
  interval_cases n <;> omega

theorem cualquiera (r : PadreW) (n k : ℕ) (l : n≤9) (h : 8≤k) :
    ∃ i<2^(27*(n+1)+(k+3))*27, ∃ j<3^(17*(n+1)+3)*2^(k+3), ∀ a,
      let y := P r.val (i+2^(27*(n+1)+(k+3))*27*a)
      let x := P alto.val (j+3^(17*(n+1)+3)*2^(k+3)*a)
      protegida (fila n) y x ∧ arriba (27*(n+1)+(19+k)) y := by
  have p := repite r n (K:=[]) True.intro
  rw [List.append_nil] at p
  have w := todas (L:=fila n) (realiza p) h
  unfold CodexBReservaConImpulso.completa at w
  rw [show (fila n).length=n+1 by simp [fila],final] at w
  obtain ⟨i,a,j,b,f⟩ := w
  exact ⟨i,a,j,b,fun v=>⟨(f v).1,demora (lee (f v).1).1.1 (f v).2 l⟩⟩

theorem diez (r : PadreW) (d : ℕ) :
    ∃ i<2^(281+d)*27, ∃ j<3^173*2^(11+d), ∀ a,
      let y := P r.val (i+2^(281+d)*27*a)
      let x := P alto.val (j+3^173*2^(11+d)*a)
      protegida (fila 9) y x ∧ arriba (297+d) y := by
  have w := cualquiera r 9 (8+d) (by decide) (by omega)
  rw [show 27*(9+1)+(8+d+3)=281+d by omega,show 8+d+3=11+d by omega,
      show 27*(9+1)+(19+(8+d))=297+d by omega] at w
  exact w

end CodexBDiezSinPlazo
#print axioms CodexBDiezSinPlazo.final
#print axioms CodexBDiezSinPlazo.demora
#print axioms CodexBDiezSinPlazo.cualquiera
#print axioms CodexBDiezSinPlazo.diez
