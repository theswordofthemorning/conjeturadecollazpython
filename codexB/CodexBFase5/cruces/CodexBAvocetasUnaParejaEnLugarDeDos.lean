import CodexBAvocetasUnSoloRepartoEnLaMismaAltura

/- Codex B · R1173 · Avocetas. En cada altura son equivalentes con plazo libre el tablero binario completo, las citas de las dos ramas altas, el reparto fijo y la condición de compañía. -/
namespace CodexBAvocetasUnaParejaEnLugarDeDos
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
open CodexBAvocetasLaInduccionPorAlturas (Pares tiempo duplica)
open CodexBAvocetasOchentaPasosParaLaBase (Final creciente pares inicial a_uno contacto)
open CodexBAvocetasCadaRamaAltaTieneCompania (Altas Una cambia estable hereda debilita transfiere)
open CodexBAvocetasCertificado (Cuatro Juntas izq der)
open CodexBAvocetasCopias (amplia)
open CodexBAvocetasLaParteBajaDeUnSoloTablero (forma del_tablero todo llegada)
open CodexBAvocetasUnSoloRepartoEnLaMismaAltura (Fijo coste cita normal tablero_fijo unica)
open CodexBIdentidad (shortcut)
open IgualdadIdentitaria (Identicos Collatz)

def Superior (d : ℕ) := ∀i, 0 < i → i<2^d → Identicos (i+2*2^d) (i+3*2^d)

theorem finita (b : Superior d) (n : ℕ) (u : n<2^d) :
    ∃ q, ∀i, 0 < i → i≤n → Cita q (i+2*2^d) (i+3*2^d) := by
  induction n with
  | zero => exact ⟨0,fun _ p f=>by omega⟩
  | succ n ih =>
    obtain ⟨q,h⟩ := ih (by omega)
    obtain ⟨x,y,l⟩ := (shortcut ..).mp (b (n+1) (by omega) u)
    refine ⟨q+x+y,fun i p v=>?_⟩
    rcases Nat.eq_or_lt_of_le v with rfl|r
    · exact ⟨x,by omega,y,by omega,l⟩
    exact amplia (h i p (by omega)) (by omega)

theorem reloj (d : ℕ) : Superior d ↔ ∃q, Nivel (Una q) (2^d) := by
  constructor
  · intro h
    have p : 0<2^d := by positivity
    obtain ⟨q,a⟩ := finita h (2^d-1) (by omega)
    exact ⟨q,fun i l v=>a i l (by omega)⟩
  rintro ⟨q,f⟩ i p l
  exact CodexBAvocetasDecision.encuentro (f i p l)

theorem arriba (d : ℕ) : (∃q, tablero 0 1 0 d q=true) ↔ Superior d := by
  rw [reloj]
  constructor
  · rintro ⟨q,h⟩
    exact ⟨coste d q,unica (normal (del_tablero h))⟩
  rintro ⟨q,h⟩
  exact ⟨coste d q,tablero_fijo (normal (debilita h))⟩

theorem fijo (d : ℕ) : Superior d ↔ ∃q, Fijo d q := by
  rw [reloj]
  constructor
  · rintro ⟨q,h⟩
    exact ⟨coste d q,normal (debilita h)⟩
  rintro ⟨q,h⟩
  exact ⟨q,unica h⟩

theorem cualquiera (d : ℕ) : Superior d ↔ ∃q, Nivel (Altas q) (2^d) := by
  rw [reloj]
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q,debilita h⟩
  rintro ⟨q,h⟩
  exact ⟨coste d q,unica (normal h)⟩

theorem global : Collatz ↔ ∀H, ∃d≥H, Superior d := by
  simp only [←arriba]
  exact CodexBAvocetasCobertura.criterio (by decide) 0 0

end CodexBAvocetasUnaParejaEnLugarDeDos
#print axioms CodexBAvocetasUnaParejaEnLugarDeDos.finita
#print axioms CodexBAvocetasUnaParejaEnLugarDeDos.reloj
#print axioms CodexBAvocetasUnaParejaEnLugarDeDos.arriba
#print axioms CodexBAvocetasUnaParejaEnLugarDeDos.fijo
#print axioms CodexBAvocetasUnaParejaEnLugarDeDos.cualquiera
#print axioms CodexBAvocetasUnaParejaEnLugarDeDos.global
