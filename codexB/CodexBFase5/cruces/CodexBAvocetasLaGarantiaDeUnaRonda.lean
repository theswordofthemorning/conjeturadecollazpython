import CodexBAvocetasTresMarcasArrastranLaCuarta

/- Codex B · R1166 · Avocetas. Una ronda entera sólo gasta el coste de una aplicación, pues todas las filas consultan las posiciones anteriores a la ronda. -/
namespace CodexBAvocetasLaGarantiaDeUnaRonda
open Salidas (T iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero exacto)
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnaReglaParaCuatroEntradas (Regla Estable Columna Nivel doble divide baja pisos resto)
variable {R : Regla}
open CodexBAvocetasElCosteDeUnaPreimagen (posible paso)
open CodexBAvocetasQuincePasosPosibles (Fila lista cabe toma)
variable {F₀ : Fila}
open CodexBAvocetasCopiarLasMascaras (banda par alcance primero lee)
open CodexBAvocetasDieciseisRondasParaLosRestos (aplica vuelta repite final)
open CodexBAvocetasLaPosicionDeCadaNumero (ancho lugar origen compara sube residuos avanza vuelve)
open CodexBAvocetasTresMarcasArrastranLaCuarta (Prueba Crece Tres Fiel marca ambas pareja)
variable {P : Prueba}

theorem abre (p : ℕ × ℕ) (l : (aplica b p).testBit i=true) :
    (b.testBit i=true ∨ (i ≥ 2*p.1 ∧ (ambas b p).testBit (i-2*p.1)=true ∧
      b.testBit (3*p.1+(i-2*p.1))=true)) ∨
    (i ≥ 3*p.1 ∧ (ambas b p).testBit (i-3*p.1)=true ∧
      b.testBit (2*p.1+(i-3*p.1))=true) := by
  change (b ||| ((ambas b p &&& (b >>> (3*p.1))) <<< (2*p.1)) |||
    ((ambas b p &&& (b >>> (2*p.1))) <<< (3*p.1))).testBit i=true at l
  simpa only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
    Nat.testBit_and,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight] using l

theorem una (g : Estable R) (f : Nivel R (128*2^d)) (z : F₀∈lista)
    (p : 0<x) (u : x<2^d) (c : Tres R P q) (a : Crece P) (r : Fiel P (2^d) x b t) :
    Fiel P (2^d) x (aplica b (par (ancho (2^d)) F₀)) (t+q) := by
  intro k l
  have v := abre _ l
  simp only [primero] at v
  rcases v with (w|⟨y,o,h⟩)|⟨y,o,h⟩
  · exact a (by omega) (r k w)
  · obtain ⟨j,rfl,v⟩ := vuelve y
    rw [v] at o h
    rw [(avanza ..).2]
    exact (pareja g f z p u c r o).1 (marca r h)
  obtain ⟨j,rfl,v⟩ := vuelve y
  rw [v] at o h
  rw [(avanza ..).2]
  exact (pareja g f z p u c r o).2 (marca r h)

theorem acumula {L₀ : List (ℕ × ℕ)} (r : Fiel P E x v t)
    (f : ∀p∈L₀, Fiel P E x (aplica b p) t) :
    Fiel P E x (L₀.foldl (fun u p=>u ||| aplica b p) v) t := by
  induction L₀ generalizing v with
  | nil => exact r
  | cons h l ih =>
    apply ih _ (fun p a=>f p (by simp [a]))
    intro k j
    rw [Nat.testBit_or,Bool.or_eq_true] at j
    exact j.elim (r k) (f h (by simp) k)

theorem ronda (g : Estable R) (f : Nivel R (128*2^d))
    (p : 0<x) (u : x<2^d) (c : Tres R P q) (a : Crece P) (r : Fiel P (2^d) x b t) :
    Fiel P (2^d) x (vuelta (ancho (2^d)) b) (t+q) := by
  apply acumula (fun k l=>a (by omega) (r k l))
  intro y h
  obtain ⟨f₀,z,rfl⟩ := List.mem_map.mp h
  exact una g f z p u c a r

end CodexBAvocetasLaGarantiaDeUnaRonda
#print axioms CodexBAvocetasLaGarantiaDeUnaRonda.abre
#print axioms CodexBAvocetasLaGarantiaDeUnaRonda.una
#print axioms CodexBAvocetasLaGarantiaDeUnaRonda.acumula
#print axioms CodexBAvocetasLaGarantiaDeUnaRonda.ronda
