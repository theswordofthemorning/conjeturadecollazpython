import CodexBAvocetasLaGarantiaDeUnaRonda

/- Codex B · R1167 · Avocetas. Los dieciséis pasos de propagación cubren todo origen menor que el doble del corte que no sea múltiplo del módulo inferior. -/
namespace CodexBAvocetasSeDuplicaLaFranja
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

def Tramo (P : Prueba) (D t : ℕ) := ∀i, 0 < i → i<D → P t i

theorem base (u : x<2^d) (p : 0<x) (h : Tramo P (128*2^d) t) :
    Fiel P (2^d) x (banda (128*ancho (2^d))) t := by
  intro k l
  rw [alcance,mul_comm,compara] at l
  exact h _ (by unfold origen;omega) (sube u l)

theorem todas (g : Estable R) (f : Nivel R (128*2^d))
    (p : 0<x) (u : x<2^d) (c : Tres R P q) (a : Crece P) (h : Tramo P (128*2^d) t)
    (n : ℕ) : Fiel P (2^d) x (repite (ancho (2^d)) n) (t+n*q) := by
  induction n with
  | zero => simpa only [zero_mul,add_zero,repite] using base u p h
  | succ n ih =>
    rw [Nat.succ_mul,←add_assoc,repite]
    exact ronda g f p u c a ih

theorem unidad (d : ℕ) : (2^d%81)%3≠0 := by
  rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 81)]
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ,Nat.mul_mod]
    omega

theorem cubre (g : Estable R) (f : Nivel R (128*2^d))
    (p : 0<x) (u : x<2^d) (c : Tres R P q) (a : Crece P) (h : Tramo P (128*2^d) t)
    (l : k<256) : P (t+16*q) (origen (2^d) x k) := by
  apply todas g f p u c a h 16
  apply final (Nat.mod_lt _ (by decide)) (unidad d)
  rw [mul_comm]
  exact (compara ..).mpr l

theorem amplio (g : Estable R) (f : Nivel R (128*2^d))
    (c : Tres R P q) (a : Crece P) (h : Tramo P (128*2^d) t)
    (p : i%2^d≠0) (l : i<256*2^d) : P (t+16*q) i := by
  have z : 0<2^d := by positivity
  have m := cubre g f (Nat.pos_of_ne_zero p) (Nat.mod_lt _ z) c a h
    ((Nat.div_lt_iff_lt_mul z).mpr l)
  rwa [origen,Nat.mod_add_div] at m

end CodexBAvocetasSeDuplicaLaFranja
#print axioms CodexBAvocetasSeDuplicaLaFranja.base
#print axioms CodexBAvocetasSeDuplicaLaFranja.todas
#print axioms CodexBAvocetasSeDuplicaLaFranja.unidad
#print axioms CodexBAvocetasSeDuplicaLaFranja.cubre
#print axioms CodexBAvocetasSeDuplicaLaFranja.amplio
