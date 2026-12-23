import CodexBVueltaRealEnCadaNivel

/- Codex B · R237. En cada resolución una palabra entera,
   recurrente y expansiva basta para distinguir los escapes
   de todos los ciclos, incluido cualquier ciclo desconocido. -/
namespace CodexBEscapeEnUnSoloRecorrido
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (Dibujo tiempo avanza mantiene cotas)
open CodexBVueltaRealEnCadaNivel (Vuelta Expande cota siempre transfiere)
open CodexBMismoDibujoMasArriba (Sube distancia)
open CodexBCircuitosSinLimiteDeLetras (Escapa)
open CodexBCircuitoQueInsiste (Circuito)
open CodexBNivelQueDetieneLosCircuitos (cada_nivel misma_fuga)
open CodexBEntrada (Repite)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w b : ℕ}
set_option maxHeartbeats 1500000

def Ascenso (w b : ℕ) := ∃ i d, Sube (U^[i] w) b d
def Insiste (w b : ℕ) := ∃ d, d≤cota b ∧ ∀ N, ∃ i, N ≤ i ∧
  Sube (U^[i] w) b d ∧ Expande (U^[i] w) d

theorem insiste (p : Sitio w) (v : Vuelta w b) : Insiste w b := by
  obtain ⟨x,d,q,l,k,a,e,f⟩ := v
  refine ⟨d,k,fun N=>?_⟩
  obtain ⟨i,t,g⟩ := f N
  exact ⟨i,t,transfiere q (mantiene p i) g l a e⟩

theorem una (v : Insiste w b) : Ascenso w b := by
  obtain ⟨d,_,g⟩ := v
  obtain ⟨i,_,a,_⟩ := g 0
  exact ⟨i,d,a⟩

theorem alcanza (p : Sitio w) (v : Ascenso w b) : ∃ j, 9*2^b<U^[j] w := by
  obtain ⟨i,d,h⟩ := v
  refine ⟨d+i,?_⟩
  rw [Function.iterate_add_apply]
  have t := distancia h (mantiene p i)
  have u := CodexBInduccionEnCincoLetras.positivo (mantiene p i)
  have r := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0<2) (cotas (U^[i] w) b).1)
  omega

theorem basta (p : Sitio w) (a : ∀ n, ∃ b, n≤b ∧ Ascenso w b) : ¬Repite w := by
  intro r
  obtain ⟨M,g⟩ := CodexBPesoDeUnaOrbitaAcotada.acota r
  obtain ⟨b,l,h⟩ := a M
  obtain ⟨j,v⟩ := alcanza p h
  have e := g (tiempo w j)
  rw [avanza] at e
  have z : b<2^b := Nat.lt_pow_self (by decide)
  omega

theorem criterio (p : Sitio w) : ¬Repite w ↔ ∀ b, Vuelta w b := by
  refine ⟨fun g=>siempre p (misma_fuga.mp g),fun v=>basta p ?_⟩
  exact fun n=>⟨n,le_rfl,una (insiste p (v n))⟩

theorem una_por_nivel (p : Sitio w) : ¬Repite w ↔ ∀ b, Ascenso w b := by
  exact ⟨fun g b=>una (insiste p ((criterio p).mp g b)),
    fun v=>basta p (fun n=>⟨n,le_rfl,v n⟩)⟩

theorem sin_saltos (p : Sitio w) :
    (∀ b, Circuito w b) ↔ ∀ b, Vuelta w b := by
  rw [←cada_nivel p,criterio p]

theorem corte (p : Sitio w) : Repite w ↔ ∃ b, ¬Vuelta w b := by
  rw [←not_forall,←criterio p,not_not]

end CodexBEscapeEnUnSoloRecorrido
#print axioms CodexBEscapeEnUnSoloRecorrido.insiste
#print axioms CodexBEscapeEnUnSoloRecorrido.alcanza
#print axioms CodexBEscapeEnUnSoloRecorrido.basta
#print axioms CodexBEscapeEnUnSoloRecorrido.criterio
#print axioms CodexBEscapeEnUnSoloRecorrido.una_por_nivel
#print axioms CodexBEscapeEnUnSoloRecorrido.sin_saltos
#print axioms CodexBEscapeEnUnSoloRecorrido.corte

