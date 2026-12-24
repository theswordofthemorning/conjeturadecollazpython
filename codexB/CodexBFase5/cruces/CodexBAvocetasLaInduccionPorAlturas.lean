import CodexBAvocetasSeDuplicaLaFranja

/- Codex B · R1168 · Avocetas. Una sola altura que cumple una regla estable permite justificar todas las entradas positivas por debajo del doble de su tamaño. Se explicitan la base y el coste. -/
namespace CodexBAvocetasLaInduccionPorAlturas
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
open CodexBAvocetasLaGarantiaDeUnaRonda (ronda)
open CodexBAvocetasSeDuplicaLaFranja (Tramo amplio)

def Pares (P : Prueba) (q : ℕ) := ∀ ⦃t i⦄, P t i → P (t+16*q) (2*i)

def tiempo (d q t : ℕ) := t+(d-7)*(16*q)

theorem dobla (g : Estable R) (f : Nivel R (128*2^d)) (z : 1≤d)
    (c : Tres R P q) (a : Crece P) (v : Pares P q) (h : Tramo P (128*2^d) t) :
    Tramo P (256*2^d) (t+16*q) := by
  intro i p l
  by_cases e : i%2^d=0
  · have w : 2 ∣ i := dvd_trans (pow_one 2 ▸ pow_dvd_pow 2 z) (Nat.dvd_of_mod_eq_zero e)
    obtain ⟨j,rfl⟩ := w
    exact v (h j (by omega) (by omega))
  exact amplio g f c a h e l

theorem siguiente (g : Estable R) (f : Nivel R (2^d)) (w : 8≤d)
    (c : Tres R P q) (a : Crece P) (v : Pares P q) (h : Tramo P (2^d) t) :
    Tramo P (2^(d+1)) (t+16*q) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7≤d)
  rw [pow_add] at f h
  rw [show 7+j+1=8+j by omega,pow_add]
  exact dobla g f (by omega) c a v h

theorem duplica (g : Estable R) (f : Nivel R (2^d))
    (c : Tres R P q) (a : Crece P) (v : Pares P q) (h : Tramo P 256 t) :
    Tramo P (2^(d+1)) (tiempo d q t) := by
  induction d with
  | zero =>
    rw [tiempo,show 0-7=0 by decide,zero_mul,add_zero]
    exact fun i p l=>h i p (by omega)
  | succ d ih =>
    rcases le_or_gt (d+1) 7 with l|l
    · rw [tiempo,Nat.sub_eq_zero_of_le l,zero_mul,add_zero]
      have w : 2^(d+1+1)≤256 :=
        Nat.pow_le_pow_right (by decide) (by omega : d+1+1≤8)
      exact fun i p k=>h i p (k.trans_le w)
    have u : Nivel R (2^d) := pisos g f (by omega)
    rw [tiempo,show d+1-7=d-7+1 by omega,Nat.succ_mul,←add_assoc]
    exact siguiente g f (by omega) c a v (ih u)

end CodexBAvocetasLaInduccionPorAlturas
#print axioms CodexBAvocetasLaInduccionPorAlturas.dobla
#print axioms CodexBAvocetasLaInduccionPorAlturas.siguiente
#print axioms CodexBAvocetasLaInduccionPorAlturas.duplica
