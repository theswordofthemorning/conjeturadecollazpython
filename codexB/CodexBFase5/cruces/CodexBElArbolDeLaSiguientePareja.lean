import CodexBLaCorreccionRecuperaElPasado
import CodexBRamificacionDeUnaFecha

/- Codex B · R350. Los t bits de origen y la corrección deciden si una pareja puede ser la primera a cada ancho. Cuando se puede hay una subfamilia exacta. -/
namespace CodexBElArbolDeLaSiguientePareja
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
open CodexBLaUltimaAlarmaAparente (tope fin ultima limpio)
open CodexBCuantasParejasTomaUnaSemilla (primer)
open CodexBRepartoDirecto (exceso entera)
open CodexBDosBloquesDeParidad (pesos)
open CodexBDosRelojesConSigno (diferencia coef resto forma correccion derivada impar quita decide_par bloque elimina fija)
open CodexBLaCorreccionRecuperaElPasado (lee primera todos no_nula datos)
open CodexBRamificacionDeUnaFecha (X una conserva)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k m n p q r t a b u v h g : ℕ}
set_option maxHeartbeats 2150000

def Libre (x r t k : ℕ) :=
  ∀ i j, i<j → j<t → ¬(2:ℤ)^(j+k)∣correccion x i j r t

theorem cambia (l : r<t) (s : x ≡ y [MOD 2^t]) :
    Libre x r t k ↔ Libre y r t k := by
  unfold Libre
  exact forall_congr' fun i=>forall_congr' fun j=>forall_congr' fun a=>
    forall_congr' fun b=>by rw [fija a b.le l s]

theorem decide_en (l : r<t) (a : t≤k) (s : x ≡ y [MOD 2^t]) :
    Primera y k r t ↔ Libre x r t k ∧ Coincide y r t k := by
  rw [cambia l s]
  exact ⟨fun g=>⟨(primera g.2.2.1 l a).mp g,g.2.2.1⟩,fun ⟨g,h⟩=>(primera h l a).mpr g⟩

theorem una_sola (l : r<t) (a : t≤k) (q0 : Nat.Coprime 2 q) (x : ℕ) :
    ∃ z<2^k, ∀ u, Primera (X x t q u) k r t ↔ Libre x r t k ∧ u%2^k=z := by
  have v : Coincide x r t 0 := by unfold Coincide Nat.ModEq;rw [pow_zero];omega
  obtain ⟨z,h,g⟩ := una l q0 (show t=t+0 by omega) v k
  refine ⟨z,h,?_⟩
  intro u
  have f := g u
  rw [zero_add] at f
  rw [decide_en l a (conserva x t q u),f]

theorem siempre (l : r<t) (a : t≤k) :
    Libre x r t k ↔ Libre x r t t := by
  constructor
  · intro h
    obtain ⟨z,b,g⟩ := una_sola l a (by decide : Nat.Coprime 2 1) x
    have f := (g z).mpr ⟨h,Nat.mod_eq_of_lt b⟩
    exact ((decide_en l le_rfl (conserva x t 1 z)).mp (comienzo f)).1
  intro h i j v u e
  exact h i j v u (dvd_trans (pow_dvd_pow _ (by omega : j+t≤j+k)) e)

theorem arbol (l : r<t) (a : t≤k) (q0 : Nat.Coprime 2 q) (x : ℕ) :
    ∃ z<2^k, ∀ u, Primera (X x t q u) k r t ↔ Libre x r t t ∧ u%2^k=z := by
  obtain ⟨z,b,g⟩ := una_sola l a q0 x
  exact ⟨z,b,fun u=>(g u).trans (and_congr_left' (siempre l a))⟩

end CodexBElArbolDeLaSiguientePareja
#print axioms CodexBElArbolDeLaSiguientePareja.cambia
#print axioms CodexBElArbolDeLaSiguientePareja.decide_en
#print axioms CodexBElArbolDeLaSiguientePareja.una_sola
#print axioms CodexBElArbolDeLaSiguientePareja.siempre
#print axioms CodexBElArbolDeLaSiguientePareja.arbol
