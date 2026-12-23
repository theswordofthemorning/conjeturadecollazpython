import CodexBTreintaYCuatroPorIdentidad

/- Codex B · R246. Un dibujo de n enlaces se hace exacto
   al guardar las n primeras letras y sólo el tipo final.
   El dato reducido determina las filas y los dos relojes.
   La congruencia no necesita los tres bits de margen. -/
namespace CodexBUltimoTipoSuficiente
open Salidas (iterar)
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo impares)
open CodexBCincoLetras (lee fila tipo pos de_sitio)
open CodexBPalabrasDeCincoLetras (tiempo cuenta pasos mantiene avanza)
open CodexBRetornoDeLetras (pareja sitio datos)
open CodexBComparaDosSitios (reduce reduce_una)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {x y n i : ℕ}
set_option maxHeartbeats 1450000

def Filas (x y n : ℕ) :=
  (∀ i<n, lee (U^[i] x)=lee (U^[i] y)) ∧ U^[n] x%9=U^[n] y%9

theorem inicial (p : Sitio x) (q : Sitio y) (h : Filas x y n) : x%9=y%9 := by
  cases n with
  | zero => exact h.2
  | succ n => rw [←de_sitio p,←de_sitio q,show lee x=lee y from h.1 0 (by omega)]

theorem corta : Filas x y (n+1) ↔ lee x=lee y ∧ Filas (U x) (U y) n := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a 0 (by omega),fun i l=>?_,?_⟩
    · simpa only [Function.iterate_succ_apply] using a (i+1) (by omega)
    simpa only [Function.iterate_succ_apply] using b
  rintro ⟨g,⟨a,b⟩⟩
  refine ⟨?_,by simpa only [Function.iterate_succ_apply] using b⟩
  rintro (_|i) l
  · exact g
  simpa only [Function.iterate_succ_apply] using a i (by omega)

theorem primera (p : Sitio x) (q : Sitio y) (h : Filas x y (n+1)) :
    fila x=fila y := by
  obtain ⟨a,b⟩ := corta.mp h
  apply pareja p q (congrArg pos a)
  rw [de_sitio (sitio p),de_sitio (sitio q)]
  exact inicial (sitio p) (sitio q) b

theorem exacta (p : Sitio x) (q : Sitio y) :
    Filas x y n ↔ x ≡ y [MOD 9*2^tiempo x n] := by
  induction n generalizing x y with
  | zero =>
    rw [tiempo,pow_zero,mul_one]
    exact ⟨fun h=>h.2,fun h=>⟨fun _ l=>False.elim (by omega),h⟩⟩
  | succ n ih =>
    rw [tiempo]
    constructor
    · intro h
      exact (reduce p q (primera p q h) _).mpr
        ((ih (sitio p) (sitio q)).mp (corta.mp h).2)
    intro h
    obtain ⟨_,_,a,b⟩ := reduce_una p h
    exact corta.mpr ⟨a,(ih (sitio p) (sitio q)).mpr b⟩

theorem relojes (p : Sitio x) (q : Sitio y) (h : Filas x y n) :
    tiempo x n=tiempo y n ∧ cuenta x n=cuenta y n := by
  induction n generalizing x y with
  | zero => simp [tiempo,cuenta,Reinicios.peso]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (sitio p) (sitio q) (corta.mp h).2
    rw [tiempo,tiempo,pasos p,pasos q,a,b,largo,largo,impares,impares,primera p q h]
    exact ⟨rfl,rfl⟩

theorem afin (p : Sitio x) (q : Sitio y) (h : Filas x y n) :
    2^tiempo x n*U^[n] y+3^cuenta x n*x=2^tiempo x n*U^[n] x+3^cuenta x n*y := by
  have g := CodexBConstanteDeLaVuelta.paridad (Nat.ModEq.of_mul_left _ ((exacta p q).mp h))
  have a := CodexBRepartoDirecto.entera (tiempo x n) x
  have b := CodexBRepartoDirecto.entera (tiempo y n) y
  rw [avanza,←show cuenta x n = Reinicios.peso (tiempo x n) x from rfl] at a
  rw [avanza,←show cuenta y n = Reinicios.peso (tiempo y n) y from rfl,
    ←(relojes p q h).1,←(relojes p q h).2,←g] at b
  rw [a,b];ring

end CodexBUltimoTipoSuficiente
#print axioms CodexBUltimoTipoSuficiente.corta
#print axioms CodexBUltimoTipoSuficiente.primera
#print axioms CodexBUltimoTipoSuficiente.exacta
#print axioms CodexBUltimoTipoSuficiente.relojes
#print axioms CodexBUltimoTipoSuficiente.afin

