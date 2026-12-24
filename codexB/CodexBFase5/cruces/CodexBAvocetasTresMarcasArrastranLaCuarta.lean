import CodexBAvocetasLaPosicionDeCadaNumero

/- Codex B · R1165 · Avocetas. Con las dos entradas inferiores y una superior ya justificadas, la regla de la columna permite justificar la otra superior. Se conserva el coste de una sola aplicación. -/
namespace CodexBAvocetasTresMarcasArrastranLaCuarta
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

abbrev Prueba := ℕ → ℕ → Prop

def Crece (P : Prueba) := ∀ ⦃t u n⦄, t≤u → P t n → P u n

def Tres (R : Regla) (P : Prueba) (q : ℕ) :=
  ∀ ⦃t x y c d⦄, R x y c d → P t x → P t y →
    (P t d → P (t+q) c) ∧ (P t c → P (t+q) d)

def Fiel (P : Prueba) (E x b t : ℕ) :=
  ∀k, b.testBit (lugar E x k)=true → P t (origen E x k)

variable {P : Prueba}

theorem marca (r : Fiel P E x b t)
    (l : b.testBit (n*(ancho E*m)+lugar E x k)=true) :
    P t (origen E x k+n*(m*E)) := by
  rw [←(avanza ..).1] at l
  rw [←(avanza ..).2]
  exact r _ l

theorem columna (g : Estable R) (f : Nivel R (128*2^d)) (z : F₀∈lista)
    (p : 0<x) (u : x<2^d)
    (l : (par (ancho (2^d)) F₀).2.testBit (lugar (2^d) x k)=true) :
    Columna R (paso F₀.a F₀.t*2^d) (origen (2^d) x k) := by
  obtain ⟨v,h⟩ := lee z l
  rw [residuos (cabe z).1] at h
  exact toma g f z (by unfold origen;omega) (sube u ((compara ..).mp v)) h

def ambas (b : ℕ) (h : ℕ × ℕ) := b &&& h.2 &&& (b >>> h.1)

theorem pareja (g : Estable R) (f : Nivel R (128*2^d)) (z : F₀∈lista)
    (p : 0<x) (u : x<2^d) (c : Tres R P q) (r : Fiel P (2^d) x b t)
    (l : (ambas b (par (ancho (2^d)) F₀)).testBit (lugar (2^d) x k)=true) :
    let m := paso F₀.a F₀.t
    let i := origen (2^d) x k
    (P t (i+3*(m*2^d)) → P (t+q) (i+2*(m*2^d))) ∧
    (P t (i+2*(m*2^d)) → P (t+q) (i+3*(m*2^d))) := by
  simp only [ambas,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,primero] at l
  have y := marca (n:=1) (m:=paso F₀.a F₀.t) (k:=k) r (by rw [one_mul];exact l.2)
  rw [one_mul] at y
  exact c (columna g f z p u l.1.2) (r k l.1.1) y

end CodexBAvocetasTresMarcasArrastranLaCuarta
#print axioms CodexBAvocetasTresMarcasArrastranLaCuarta.marca
#print axioms CodexBAvocetasTresMarcasArrastranLaCuarta.columna
#print axioms CodexBAvocetasTresMarcasArrastranLaCuarta.pareja
