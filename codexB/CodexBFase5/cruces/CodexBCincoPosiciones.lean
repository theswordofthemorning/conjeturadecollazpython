import CodexBInduccionEnCincoLetras
import CodexBOchentaYUnEnlaces
import CodexBTamanoSocio

/- Codex B · R189. Con cinco posiciones el período máximo
   certificado queda dentro del intervalo ya excluido.
   Sólo se comparan bloques del mismo viaje. -/
namespace CodexBCincoPosiciones
open Salidas (iterar T)
open IgualdadIdentitaria (Identicos Collatz identicos_trans llega_a_1_iff)
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (mantiene tiempo cuenta cotas avanza)
open CodexBCincoPorCuatro (cantidad)
open CodexBInduccionEnCincoLetras
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {x b d n : ℕ}
set_option maxHeartbeats 1500000

theorem mismo (x i : ℕ) : Identicos x (U^[i] x) :=
  (CodexBIdentidad.shortcut ..).mpr ⟨tiempo x i,0,by rw [iterar,avanza]⟩

theorem largo_real (p : Sitio x) (h : U^[d] x=x) : tiempo x d≤2*d := by
  have t := CodexBTamanoSocio.coste (tiempo x d) x
  rw [avanza,h,show 4=2^2 by decide,←pow_mul] at t
  have r := Nat.le_of_mul_le_mul_right t (positivo p)
  have e : tiempo x d≤2*cuenta x d := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp r
  have := peso p d
  omega

theorem corto (p : Sitio x) (h : Periodo x 1822) : Identicos x 1 := by
  obtain ⟨i,d,l,k,t⟩ := h
  have u := mantiene p i
  have := largo_real u t
  have := (cotas (U^[i] x) d).1
  exact identicos_trans (mismo x i) (CodexBOchentaYUnEnlaces.breve
    (h:=tiempo (U^[i] x) d) (positivo u) (by omega) (by omega) (by rw [avanza,t]))

theorem ventana (p : Sitio x) (l : b≤4) : Estable x b ↔ Identicos x 1 := by
  refine ⟨fun e=>?_,fun g=>termina p g _⟩
  obtain ⟨i,d,t,r,u⟩ := induccion p e
  have k : cantidad b≤cantidad 4 := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by decide) l)
  exact corto p ⟨i,d,t,r.trans (k.trans (by decide)),u⟩

theorem todos (l : b≤4) : Collatz ↔ ∀ x, Sitio x → Estable x b := by
  refine ⟨fun h x p=>(ventana p l).mpr ((llega_a_1_iff _).mp (h _ (positivo p))),?_⟩
  intro h x p
  obtain ⟨q,e⟩ := CodexBMismoViajeEnCincoLetras.entra p
  exact (llega_a_1_iff _).mpr (identicos_trans e ((ventana q l).mp (h _ q)))

theorem cinco : Collatz ↔ ∀ x, Sitio x → Estable x 4 := todos le_rfl
theorem una : Collatz ↔ ∀ x, Sitio x → Estable x 0 := todos (by decide)

end CodexBCincoPosiciones
#print axioms CodexBCincoPosiciones.mismo
#print axioms CodexBCincoPosiciones.largo_real
#print axioms CodexBCincoPosiciones.corto
#print axioms CodexBCincoPosiciones.ventana
#print axioms CodexBCincoPosiciones.cinco
#print axioms CodexBCincoPosiciones.una
