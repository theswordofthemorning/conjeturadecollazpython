import CodexBCuantasParejasTomaUnaSemilla
import CodexBLongitudDeUnaCopia

/- Codex B · R346. El peso de la segunda fecha acota el último ancho de cada pareja aparente. A partir de un umbral lineal toda nueva pareja ya es repetición real. -/
namespace CodexBLaUltimaAlarmaAparente
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaDistanciaEntreCambios (intervalo)
open CodexBElSiguienteSegundoIndice (orden otra salto basico crece)
open CodexBTresBloquesDobles (Doble gira)
open CodexBGirarAdelantaLaPareja (desde doble no_gira)
open CodexBFibonacciEnLasPrimerasParejas (Banda Escala tres dos)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaSolaParejaAdelanta (existe)
open CodexBElInicioDeCadaCambio (Cambio aparece cambia exactamente comienzo)
open Finset Classical
open CodexBCuantasParejasTomaUnaSemilla (posicion cuadrado lista cambios)
open CodexBLongitudDeUnaCopia (por_fecha copia)
open CodexBDosBloquesDeParidad (criterio)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k m n p q r t a b u v h g : ℕ}
set_option maxHeartbeats 2150000

set_option exponentiation.threshold 1024

def tope (h : ℕ) := (306*h-1)/127

theorem alcanza (l : x<2^h) (u : 306*h+179*m≤306*k) :
    3^m*(x+1)≤2^(m+k) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 306≠0)).mp
  rw [mul_pow,←pow_mul 3,←pow_mul]
  have a : 3^(m*306)≤2^(485*m) := by
    rw [Nat.mul_comm m,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel : 3^306≤2^485) _
  apply le_trans (Nat.mul_le_mul a (Nat.pow_le_pow_left (show x+1≤2^h from l) _))
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem peso_menor (l : i≤j) (x : ℕ) : peso i x≤peso j x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Cota.sumaPeso];omega

theorem reloj (l : x<2^h) (a : i≤j) (d : iterar i x≠iterar j x)
    (e : Coincide x i j k) : 306*k<306*h+179*peso j x := by
  by_contra! f
  exact d (copia (criterio.mpr e) (peso_menor a x) le_rfl (alcanza l f))

theorem fin (l : x<2^h) (g : Primera x k i j) (d : iterar i x≠iterar j x) :
    k≤valor x (i,j) ∧ 306*valor x (i,j)<306*h+179*peso j x ∧ valor x (i,j)≤tope h := by
  have b := (par g d).1
  have t : Coincide x i j (valor x (i,j)) :=
    (valoracion (hasta g d) g.1 le_rfl).mpr le_rfl
  have a := reloj l g.1.le d t
  have r := Cota.tope j x
  have := g.2.1
  exact ⟨b,a,by unfold tope;omega⟩

theorem ultima (l : x<2^h) (g : Primera x k i j) (u : tope h<k) :
    iterar i x = iterar j x := by
  by_contra d
  have := fin l g d
  omega

theorem limpio (l : x<2^h) (u : tope h<k) : Separa x k ↔ Distintos x k := by
  refine ⟨fun g=>CodexBPrimerAnchoSinRepetidos.distintos g le_rfl,?_⟩
  intro h
  by_contra d
  obtain ⟨i,j,g⟩ := existe d
  exact h i j g.1 g.2.1 (ultima l g u)

end CodexBLaUltimaAlarmaAparente
#print axioms CodexBLaUltimaAlarmaAparente.alcanza
#print axioms CodexBLaUltimaAlarmaAparente.peso_menor
#print axioms CodexBLaUltimaAlarmaAparente.reloj
#print axioms CodexBLaUltimaAlarmaAparente.fin
#print axioms CodexBLaUltimaAlarmaAparente.ultima
#print axioms CodexBLaUltimaAlarmaAparente.limpio
