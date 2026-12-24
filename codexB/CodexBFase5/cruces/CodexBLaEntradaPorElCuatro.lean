import CodexBLecturaQueFuerzaElCiclo

/- Codex B · R403. Primera llegada al ciclo de 1 y 2. El último paso desde fuera viene de 4 y escribe un cero. -/
namespace CodexBLaEntradaPorElCuatro
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBCopiasEnProgresion (positivo)
open CodexBDosBloquesDeParidad (Iguales criterio)
open IgualdadIdentitaria (Identicos LlegaA1 Collatz llega_a_1_iff)
open CodexBUnDigitoEnTresFechas (tinta Lee Admite Siempre separa cero uno parte prolonga abre corta prueba unico)
open CodexBLaUnicaFraccionDeUnMapa (escala divide inicio escala_total mismo cruza resto pega)
open CodexBElIntervaloDeDoceEnteros (den Cabe rango absorbe dentro atrapa)
open CodexBCuatroEstadosTrasLaContraccion (avanza decodifica)
open CodexBPrecioInverso (primer)
open CodexBLecturaQueFuerzaElCiclo (Final Sobra reconoce alto forzado chico cabe sobra)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

def Entrada (x d : ℕ) := (iterar d x=1 ∨ iterar d x=2) ∧ ∀ i<d, 2 < iterar i x

theorem unica (e : Entrada x i) (g : Entrada x j) : i=j := by
  have := e.1
  have := g.1
  rcases lt_trichotomy i j with h|h|h
  · have := g.2 _ h
    omega
  · exact h
  have := e.2 _ h
  omega

theorem cambia (h : Final x p) :
    ∃ r, Lee x 55 p 1 r ∧ Final (T x) r := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨8,uno.mpr (by decide),Or.inr ⟨by rw [T];decide,rfl⟩⟩
  exact ⟨3,uno.mpr (by decide),Or.inl ⟨by rw [T];decide,rfl⟩⟩

theorem ciclo (h : Final x p) : Siempre x 55 p := by
  intro n
  induction n generalizing x p with
  | zero => exact ⟨_,cero.mpr rfl⟩
  | succ n ih =>
    obtain ⟨r,t,f⟩ := cambia h
    obtain ⟨s,g⟩ := ih f
    rw [add_comm n]
    exact ⟨s,prolonga t (by simpa [iterar] using g)⟩

theorem bucle (d : ℕ) : iterar d 1=1 ∨ iterar d 1=2 := by
  induction d with
  | zero => left;rw [iterar]
  | succ d ih =>
    rw [paso]
    rcases ih with h|h <;> rw [h,T] <;> decide

theorem llega (e : iterar d x=1 ∨ iterar d x=2) : LlegaA1 x := by
  rw [llega_a_1_iff,CodexBIdentidad.shortcut]
  rcases e with e|e
  · exact ⟨d,0,by rw [iterar,e]⟩
  exact ⟨d,1,by rw [e,iterar,iterar,T];decide⟩

theorem existe (z : 0<x) : LlegaA1 x ↔ ∃ d, Entrada x d := by
  refine ⟨fun t=>?_,fun ⟨_,e⟩=>llega e.1⟩
  rw [llega_a_1_iff,CodexBIdentidad.shortcut] at t
  obtain ⟨i,j,f⟩ := t
  have g : ∃ i, iterar i x=1 ∨ iterar i x=2 := ⟨i,by rw [f];exact bucle _⟩
  refine ⟨Nat.find g,Nat.find_spec g,fun n h=>?_⟩
  have u := Nat.find_min g h
  have w := positivo z n
  omega

theorem ultimo (e : Entrada x (d+1)) : iterar d x=4 ∧ iterar (d+1) x=2 := by
  have h := e.2 d (by omega)
  have t := e.1
  rw [paso,T] at t ⊢
  split at t <;> split <;> omega

theorem tinta_ultima (e : Entrada x (d+1)) : tinta (d+1) x=3*tinta d x := by
  rw [parte,(ultimo e).1]
  norm_num [tinta]

end CodexBLaEntradaPorElCuatro
#print axioms CodexBLaEntradaPorElCuatro.unica
#print axioms CodexBLaEntradaPorElCuatro.cambia
#print axioms CodexBLaEntradaPorElCuatro.ciclo
#print axioms CodexBLaEntradaPorElCuatro.bucle
#print axioms CodexBLaEntradaPorElCuatro.llega
#print axioms CodexBLaEntradaPorElCuatro.existe
#print axioms CodexBLaEntradaPorElCuatro.ultimo
#print axioms CodexBLaEntradaPorElCuatro.tinta_ultima
