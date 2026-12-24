import CodexBUnBitEnLosPadres
import CodexBCorteDiecisiete

/- Codex B · R336. Los cinco padres más largos vuelven cada seis exponentes. Sólo se excluye el resto cinco. -/
namespace CodexBCincoPotenciasDeSeis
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
open CodexBCorteDiecisiete (cinco padres)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {a b c h x y z n k i j w H r L P : ℕ}
set_option maxHeartbeats 1750000

def extremo (p : ℕ) := 2^p-1

theorem uno (p : ℕ) : extremo p+1=2^p := Nat.sub_add_cancel (Nat.two_pow_pos _)

theorem seis (l : 16≤n) :
    extremo (n+6)%589824=extremo n%589824 := by
  have a := uno (n+6)
  have b := uno n
  have c : 2^(n+6)=2^n+589824*(7*2^(n-16)) := by
    have r : 2^n=65536*2^(n-16) := by
      rw [show (65536:ℕ)=2^16 by decide,←pow_add,Nat.add_sub_of_le l]
    rw [pow_add,r];ring
  rw [show extremo (n+6)=extremo n+589824*(7*2^(n-16)) by omega,
    Nat.add_mul_mod_self_left]

set_option maxRecDepth 62000 in
set_option maxHeartbeats 80000000 in
theorem falta : 131071∉QuinceMenos.pendientes := by decide +kernel

theorem seis_casos (l : 16≤n) (r : n<22) :
    viajero (extremo n) ↔ n%6≠5 := by
  have t : ∀ i : Fin 6,
      (if (16+i.val)%6=5 then extremo (16+i.val)%589824=131071 else
      cinco (extremo (16+i.val)%589824)) := by
    unfold cinco extremo
    decide +kernel
  have e := t ⟨n-16,by omega⟩
  simp only [Nat.add_sub_of_le l] at e
  unfold viajero
  split at e
  · rw [e]
    exact ⟨fun h=>False.elim (falta h),fun a=>False.elim (a (by assumption))⟩
  exact ⟨fun _=>by assumption,fun _=>padres e⟩

theorem pertenece (l : 16≤n) : viajero (extremo n) ↔ n%6≠5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases r : n<22
    · exact seis_casos l r
    have u : viajero (extremo n) ↔ viajero (extremo (n-6)) := by
      have a := seis (by omega : 16≤n-6)
      rw [Nat.sub_add_cancel (by omega : 6≤n)] at a
      unfold viajero
      rw [a]
    rw [u,ih _ (by omega) (by omega)]
    omega

theorem minimo_en (p : viajero x) : ancho x k=k+2 ↔ 2^(k+2)∣x+1 := by
  have h : Sitio (entrada x) := (comun p).1
  have e : 4*(entrada x+1)=9*(x+1) := by unfold entrada;have := (dos p).1;omega
  have u := (by decide : Nat.Coprime 2 9).pow_left (k+2)
  rw [ancho,add_left_inj,minimo h,←u.dvd_mul_left,←e,pow_add,show (2:ℕ)^2=4 by decide,
    mul_comm (2^k),Nat.mul_dvd_mul_iff_left (by decide : 0<4)]

end CodexBCincoPotenciasDeSeis
#print axioms CodexBCincoPotenciasDeSeis.uno
#print axioms CodexBCincoPotenciasDeSeis.seis
#print axioms CodexBCincoPotenciasDeSeis.falta
#print axioms CodexBCincoPotenciasDeSeis.seis_casos
#print axioms CodexBCincoPotenciasDeSeis.pertenece
#print axioms CodexBCincoPotenciasDeSeis.minimo_en
