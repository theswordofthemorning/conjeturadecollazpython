import CodexBLecturaOptimaDeLosViajeros

/- Codex B · R338. Número mínimo de cifras a partir de 18 bits de entrada. Ejemplos de las cotas de lectura para mapas completos. -/
namespace CodexBElMinimoCadaSeis
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBCincoLetras (lee pos tabla inicio fin)
open CodexBOchoFilas (origen concreta impares)
open CodexBPalabrasDeCincoLetras (pasos avanza)
open CodexBUltimoTipoSuficiente (Filas exacta relojes)
open Salidas (iterar sumar T)
open Reinicios (peso)
open CodexBLaParidadQueFaltaba (bit tipo8 clasico congruencia recupera)
open CodexBCincoLetras (de_sitio)
open CodexBElPrimerSitioDeTiempoMinimo (minimo coef cumple primero)
open CodexBElUmbralDeUnBit (VeTodo techo altura exacto separa limites)
open CodexBAlturaSegunLasCifras (libre)
open CodexBCuantasCifrasPuedenSubir (cota)
open CodexBUnBitParaElCuadrado (Basta triangula siempre lineal)
open CodexBLaParidadQueFaltaba (precio vale resto)
open CodexBUnBitPorRama (Coincide texto compara_mapa)
open CodexBEncuentroDieciseis (viajero)
open CodexBRetornoDeLetras (comun dos)
open CodexBComparaDosSitios (quita)
open CodexBUnBitEnLosPadres (entrada ancho Mismo resuelve)
open CodexBCincoPotenciasDeSeis (extremo uno pertenece minimo_en)
open CodexBLecturaOptimaDeLosViajeros (Distingue ancho_optimo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {a b c h x y z n k i j w H r L P : ℕ}
set_option maxHeartbeats 1750000

def lectura (w : ℕ) := if w%6=5 ∨ w%6=0 then w-3 else w-2

theorem conserva (p : viajero x) (q : viajero y) (h : Mismo x y n) (l : k≤n) :
    Mismo x y k := by
  rw [resuelve p q] at h ⊢
  have g : tiempo (entrada x) k≤tiempo (entrada x) n := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [suma];omega
  exact h.of_dvd (pow_dvd_pow _ (by unfold ancho;omega))

theorem unico (l : 18≤w) : Distingue w k ↔ lectura w≤k := by
  unfold lectura
  by_cases h : 14≤k
  · rw [ancho_optimo h]
    split <;> omega
  have t : ¬Distingue w 14 := by rw [ancho_optimo (by decide)];omega
  constructor
  · intro d
    exact False.elim (t (fun x a y b p q g=>d _ a _ b p q (conserva p q g (by omega))))
  split <;> omega

set_option exponentiation.threshold 5000

theorem valores :
    Basta 21 42 42 ∧ ¬Basta 21 41 41 ∧ Basta 64 145 145 ∧ ¬Basta 64 144 144 ∧
    Basta 128 299 299 ∧ ¬Basta 128 298 298 ∧ Basta 256 609 609 ∧ ¬Basta 256 608 608 ∧
    Basta 1000 2401 2401 ∧ ¬Basta 1000 2400 2400 := by
  unfold Basta
  decide +kernel

theorem ve_desde (p : Sitio x) (q : Sitio y) (l : x<2^21) (r : y<2^21)
    (a : i≤k) (b : j≤k) (t : 42≤k) :
    Coincide (texto x) (texto y) (bit x (k+k)) (bit y (k+k)) k k i j ↔
    U^[i] x=U^[j] y :=
  compara_mapa p q l r a b (siempre valores.1 t)

end CodexBElMinimoCadaSeis
#print axioms CodexBElMinimoCadaSeis.conserva
#print axioms CodexBElMinimoCadaSeis.unico
#print axioms CodexBElMinimoCadaSeis.valores
#print axioms CodexBElMinimoCadaSeis.ve_desde
