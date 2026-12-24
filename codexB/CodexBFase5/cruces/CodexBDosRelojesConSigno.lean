import CodexBUnaListaDeTodosLosCambios
import CodexBConstanteDeLaVuelta

/- Codex B · R348. Cruce con la nota de Astra y la afirmación 318. Eliminación de la semilla entre dos diferencias de la misma rama. -/
namespace CodexBDosRelojesConSigno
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k m n p q r t a b u v h g : ℕ}
set_option maxHeartbeats 2150000

def diferencia (x i j : ℕ) : ℤ := (iterar j x:ℤ)-iterar i x
def coef (x i j : ℕ) : ℤ := 3^peso j x-2^(j-i)*3^peso i x
def resto (x i j : ℕ) : ℤ := (exceso j x:ℤ)-2^(j-i)*exceso i x
def forma (x i j : ℕ) : ℤ := coef x i j*x+resto x i j
def correccion (x i j r t : ℕ) : ℤ :=
  coef x i j*resto x r t-coef x r t*resto x i j

theorem entera_z (x i : ℕ) :
    2^i*(iterar i x:ℤ)=3^peso i x*x+exceso i x := by
  exact_mod_cast entera i x

theorem derivada (l : i≤j) :
    forma x i j=2^j*diferencia x i j := by
  unfold forma diferencia coef resto
  rw [mul_sub,entera_z,show (2:ℤ)^j*iterar i x=2^(j-i)*(2^i*(iterar i x:ℤ)) by
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel l],entera_z]
  ring

theorem impar (x : ℕ) (l : i<j) : Odd (coef x i j) := by
  have s : Even ((2:ℤ)^(j-i)) := by
    rw [show j-i=j-i-1+1 by omega,pow_succ]
    exact ⟨2^(j-i-1),by ring⟩
  exact (show Odd (3:ℤ) from ⟨1,by decide⟩).pow.sub_even (s.mul_right _)

theorem quita (x n : ℕ) (l : i<j) (d : ℤ) :
    (2:ℤ)^n∣coef x i j*d ↔ (2:ℤ)^n∣d := by
  obtain ⟨a,h⟩ := impar x l
  have u : IsCoprime (2:ℤ) (coef x i j) := ⟨-a,1,by rw [h];ring⟩
  exact ⟨u.pow_left.dvd_of_dvd_mul_left,fun r=>dvd_mul_of_dvd_right r _⟩

theorem decide_par (l : i≤j) :
    Coincide x i j k ↔ (2:ℤ)^(j+k)∣forma x i j := by
  rw [Coincide,Nat.modEq_iff_dvd,derivada l,pow_add,mul_dvd_mul_iff_left (by positivity)]
  push_cast
  rfl

theorem bloque (u : x ≡ y [MOD 2^n]) (a : i≤n) (b : j≤n) :
    coef x i j=coef y i j ∧ resto x i j=resto y i j := by
  have s := u.of_dvd (pow_dvd_pow _ a)
  have t := u.of_dvd (pow_dvd_pow _ b)
  rw [coef,coef,resto,resto,pesos s,pesos t,CodexBConstanteDeLaVuelta.paridad s,
    CodexBConstanteDeLaVuelta.paridad t]
  exact ⟨rfl,rfl⟩

theorem elimina (x i j r t : ℕ) :
    correccion x i j r t=coef x i j*forma x r t-coef x r t*forma x i j := by
  unfold correccion forma
  ring

theorem fija (l : i<j) (u : j≤t) (h : r<t) (e : x ≡ y [MOD 2^t]) :
    correccion x i j r t=correccion y i j r t := by
  obtain ⟨a,b⟩ := bloque e (l.le.trans u) u
  obtain ⟨c,d⟩ := bloque e h.le le_rfl
  rw [correccion,correccion,a,b,c,d]

end CodexBDosRelojesConSigno
#print axioms CodexBDosRelojesConSigno.entera_z
#print axioms CodexBDosRelojesConSigno.derivada
#print axioms CodexBDosRelojesConSigno.impar
#print axioms CodexBDosRelojesConSigno.quita
#print axioms CodexBDosRelojesConSigno.decide_par
#print axioms CodexBDosRelojesConSigno.bloque
#print axioms CodexBDosRelojesConSigno.elimina
#print axioms CodexBDosRelojesConSigno.fija
