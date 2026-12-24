import CodexBAvocetasElPeriodoMinimoParaLaFechaPropiaCero

/- Codex B · R1867 · Avocetas. En cualquier par de presupuestos hay un período común eventual. Una base sin rival hasta el plazo del socio certifica toda su parte ternaria. -/
namespace CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente Ras existe)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le monotono)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa distinta estricto)
open CodexBAvocetasElRitmoDeLasSegundasClases (uno)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza mismo_resto decide_pesos)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Gana Mejor decide_rectangulo)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa iguala)
open CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir (reloj)
open CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos (cupo ultima le_ultima activa_ultima exacta)
open CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible (vuelta todo)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (Base alterna abre entra)
open CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo (Repite Desde multiplo divide transforma necesario)
open CodexBAvocetasElPeriodoMinimoParaLaFechaPropiaCero (exacto_cero)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {F : ℕ → Prop}

def Comun (D K p : ℕ) := ∃N,∀n,N≤n → Mismas D K n (n+p)

theorem comun (t : vuelta D K∣p) : Comun D K p := by
  obtain ⟨q,rfl⟩ := t
  refine ⟨borde (max D K)+1,fun n r d u k v=>?_⟩
  have a := u.trans (le_max_left D K)
  have b := v.trans (le_max_right D K)
  have h : borde (max D K)<n := by omega
  rw [decide_rectangulo (h.trans_le (Nat.le_add_right ..)) a b,
    decide_rectangulo h a b,todo u v q]

theorem pasa (t : Comun D K p) (u : d≤D) (v : k≤K) :
    Desde (fun n=>Gana n d k) p := by
  obtain ⟨N,h⟩ := t
  refine ⟨N+borde (max D K)+1,fun n l=>?_⟩
  have a := u.trans (le_max_left D K)
  have b := v.trans (le_max_right D K)
  have r : borde (max D K)<n := by omega
  exact (decide_rectangulo (r.trans_le (Nat.le_add_right ..)) a b).symm.trans
    ((h n (by omega) d u k v).trans (decide_rectangulo r a b))

theorem posee (t : Comun D K p) (h : Base n H) (l : K≤H) :
    3^cupo K∣p := by
  obtain ⟨N,a⟩ := t
  exact (exacto_cero h l).mp ⟨N,fun m b=>a m b 0 (Nat.zero_le _) K le_rfl⟩

theorem forzoso (t : Repite F (2^(d+1))) (v : Desde F p)
    (l : x≡y [MOD 2^d]) (a : F x) (z : ¬F y) : 2^(d+1)∣p := by
  have h := divide t (transforma t (by positivity) v)
  obtain ⟨j,u,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (Nat.gcd_dvd_left (2^(d+1)) p)
  rcases u.eq_or_lt with q|q
  · have m := Nat.gcd_dvd_right (2^(d+1)) p
    rw [e,q] at m
    exact m
  rw [e] at h
  have r (n : ℕ) : F n ↔ F (n%2^j) := by
    have b := multiplo h (n/2^j) (n%2^j)
    rwa [Nat.mod_add_div] at b
  have w : x%2^j=y%2^j := l.of_dvd (pow_dvd_pow _ (by omega : j≤d))
  exact (z ((r y).mpr (w ▸ (r x).mp a))).elim

end CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores
#print axioms CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores.comun
#print axioms CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores.pasa
#print axioms CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores.posee
#print axioms CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores.forzoso
