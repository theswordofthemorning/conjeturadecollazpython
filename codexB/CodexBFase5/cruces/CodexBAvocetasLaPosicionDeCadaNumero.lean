import CodexBAvocetasDieciseisRondasParaLosRestos

/- Codex B · R1164 · Avocetas. La posición comprimida conserva cada resto utilizado y todas las traslaciones por múltiplos del paso. -/
namespace CodexBAvocetasLaPosicionDeCadaNumero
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

def ancho (E : ℕ) := 81+E%81

def lugar (E x k : ℕ) := x%81+ancho E*k

def origen (E x k : ℕ) := x+E*k

theorem compara (e x k n : ℕ) : lugar e x k<ancho e*n ↔ k<n := by
  have v : x%81<ancho e := by unfold ancho;omega
  unfold lugar
  constructor
  · intro b
    by_contra! u
    have z := Nat.mul_le_mul_left (ancho e) u
    omega
  intro b
  have z : ancho e*(k+1)≤ancho e*n := Nat.mul_le_mul_left _ b
  rw [Nat.mul_succ] at z
  omega

theorem sube (u : x<E) (h : k<n) : origen E x k<n*E := by
  have z : E*(k+1)≤E*n := Nat.mul_le_mul_left _ h
  rw [Nat.mul_succ,mul_comm E n] at z
  unfold origen
  omega

theorem residuos (w : m ∣ 81) (e x k : ℕ) :
    lugar e x k%m=origen e x k%m := by
  have h : lugar e x k%81=origen e x k%81 := by
    unfold lugar ancho origen
    rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.add_mod 81,
      Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_mod]
    rw [Nat.add_mod x, Nat.mul_mod e]
  exact (Nat.ModEq.of_dvd w (show lugar e x k ≡ origen e x k [MOD 81] from h))

theorem avanza (e x k n m : ℕ) :
    lugar e x (k+n*m)=n*(ancho e*m)+lugar e x k ∧
    origen e x (k+n*m)=origen e x k+n*(m*e) := by
  unfold lugar origen
  constructor <;> ring

theorem vuelve (v : lugar E x k ≥ n*(ancho E*m)) :
    ∃j, k=j+n*m ∧ lugar E x k-n*(ancho E*m)=lugar E x j := by
  have b : n*m≤k := by
    by_contra! l
    have z := (compara E x k _).mpr l
    rw [mul_left_comm] at z
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' b
  exact ⟨j,rfl,by rw [(avanza ..).1,Nat.add_sub_cancel_left]⟩

end CodexBAvocetasLaPosicionDeCadaNumero
#print axioms CodexBAvocetasLaPosicionDeCadaNumero.compara
#print axioms CodexBAvocetasLaPosicionDeCadaNumero.sube
#print axioms CodexBAvocetasLaPosicionDeCadaNumero.residuos
#print axioms CodexBAvocetasLaPosicionDeCadaNumero.avanza
#print axioms CodexBAvocetasLaPosicionDeCadaNumero.vuelve
