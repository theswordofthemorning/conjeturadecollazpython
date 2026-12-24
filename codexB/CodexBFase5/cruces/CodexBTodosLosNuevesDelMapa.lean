import CodexBCuantosDestinosEnCincoN

/- Codex B · R465. En toda subfamilia, un presupuesto fijo de pasos garantiza cualquier cantidad de nueves para la proporción de primeras V distintas en todo intervalo suficientemente largo. -/
namespace CodexBTodosLosNuevesDelMapa
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBLaPrimeraUveEntreTodosLosDesfases (Comun)
open CodexBLasUvesAntesDeTodaVuelta (SinVuelta alinea)
open CodexBUnaUveMenosQueSemillas (Viajeros uves simetria)
open CodexBLaRelacionDePrimerEncuentro (Juntas previa)
open CodexBElPrecioDeUnCicloDesconocido (Periodico corte propiedades invierte)
open CodexBUnaCajaEnCualquierAltura (Caja Mucho alto bajo)
open CodexBLosPesosEnUnaSolaCoordenada (sitio sitio_menor llegan)
open CodexBLaCotaQueViajaConElIntervalo (junta_cotas traslada)
open CodexBElDeficitQueNuncaDisminuye (grupos total crece)
open CodexBContarAristasEnLugarDeParejas (bifurca enlaces finales es_bifurca)
open CodexBDeCadaAristaASuOrigen (pasos destino sale llega visita ultima frontera conserva)
open CodexBLaPrimeraUveAntesDeLaFecha (Admisibles Pronta certeza detecta exacta)
open CodexBLasUvesQueYaExistenEnLaVentana (para vistas abiertas hasta cabe seguros tiempo limite)
open CodexBNingunaPrimeraUveEsPeriodica (adelante previo libre ajeno solo_antes ninguno)
open CodexBSoloElCicloPuedeFingirUnaUve (candidatos salidas vueltas diagnostico residuo)
open CodexBCuantosDestinosEnCincoN (recta primera tempranas observadas)
open CodexBElMaximoEnUnaSolaProgresion (serie frente fila pertenece empieza aumenta largo copia)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


def tramo (a m N : ℕ) := (range N).image (serie a m)
def salto (m : ℕ) := 589824*m
def cubos (m N n : ℕ) := salto m*N/32^n + 1

theorem anterior (a m i : ℕ) : tramo a m (i+1)=frente a m i := rfl

theorem cardinal (h : 0<m) (a N : ℕ) : #(tramo a m N)=N := by
  cases N with
  | zero => simp [tramo]
  | succ N => exact largo h a N

theorem son (p : viajero a) (m N : ℕ) : Viajeros (tramo a m N) := by
  intro x h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact fila p m i

theorem bloque (a m n N : ℕ) : Caja a (cubos m N n) n (tramo a m N) := by
  intro x l
  obtain ⟨i,t,rfl⟩ := mem_image.mp l
  have u := Nat.mul_le_mul_left (salto m) (mem_range.mp t).le
  have v := Nat.mod_add_div (salto m*N) (32^n)
  have r := Nat.mod_lt (salto m*N) (by positivity : 0<32^n)
  rw [serie,←mul_assoc,←salto,cubos,Nat.mul_succ]
  omega

theorem cajas (m : ℕ) (h : 32^n≤N) :
    (cubos m N n+1)*32^n≤(salto m+2)*N := by
  have t := Nat.div_mul_le_self (salto m*N) (32^n)
  rw [cubos,Nat.succ_mul,Nat.succ_mul,add_mul]
  omega

theorem garantia (h : 32^n≤N) (g : 24*(L+d)≤n) (l : 54*(salto m+2)<10^d) :
    10^L*(54*29^n*(cubos m N n+1))<N := by
  have v : 0<32^n := by positivity
  have u : 0<N := v.trans_le h
  apply (Nat.mul_lt_mul_right v).mp
  calc
    _ = 10^L*54*29^n*((cubos m N n+1)*32^n) := by ring
    _ ≤ 10^L*54*29^n*((salto m+2)*N) := Nat.mul_le_mul_left _ (cajas m h)
    _ = N*(10^L*(54*(salto m+2))*29^n) := by ring
    _ < N*(10^L*10^d*29^n) := by gcongr
    _ ≤ _ := by rw [←pow_add]; exact Nat.mul_le_mul_left _ (CodexBNuevesCota.letras _ _ g)

theorem todas (a : ℕ) (h : 32^n≤N) (g : 24*(L+d)≤n) (l : 54*(salto m+2)<10^d) :
    10^L*#(abiertas (tramo a m N) (5*n))<N :=
  (Nat.mul_le_mul_left _ (tempranas (bloque a m n N))).trans_lt (garantia h g l)

theorem proporcion (p : viajero a) (v : 0<m) (h : 32^n≤N) (g : 24*(L+d)≤n)
    (l : 54*(salto m+2)<10^d) :
    10^L*(N-#(vistas (tramo a m N) (5*n)))<N ∧ 10^L*grupos (tramo a m N)<N := by
  have e := CodexBLasUvesQueYaExistenEnLaVentana.total (son p m N) (5*n)
  rw [cardinal v] at e
  have w := todas a h g l
  exact ⟨by rwa [show N-#(vistas (tramo a m N) (5*n))=#(abiertas (tramo a m N) (5*n)) by omega],
    (Nat.mul_le_mul_left _ (limite (son p m N) (5*n))).trans_lt w⟩

theorem padre (p : viajero a) (h : 2^(120*(L+8))≤N) :
    10^L*(N-#(vistas (tramo a 1 N) (120*(L+8))))<N := by
  have t : 32^(24*(L+8))≤N := by
    rw [←CodexBUnaCajaEnCualquierAltura.ajuste,←mul_assoc]
    exact h
  simpa only [←mul_assoc,show 5*24=120 by decide] using
    (proporcion p (by decide : 0<1) t (le_refl (24*(L+8))) (by decide +kernel)).1

end CodexBTodosLosNuevesDelMapa
#print axioms CodexBTodosLosNuevesDelMapa.anterior
#print axioms CodexBTodosLosNuevesDelMapa.cardinal
#print axioms CodexBTodosLosNuevesDelMapa.son
#print axioms CodexBTodosLosNuevesDelMapa.bloque
#print axioms CodexBTodosLosNuevesDelMapa.cajas
#print axioms CodexBTodosLosNuevesDelMapa.garantia
#print axioms CodexBTodosLosNuevesDelMapa.todas
#print axioms CodexBTodosLosNuevesDelMapa.proporcion
#print axioms CodexBTodosLosNuevesDelMapa.padre
