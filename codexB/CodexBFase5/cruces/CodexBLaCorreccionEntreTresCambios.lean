import CodexBElArbolDeLaSiguientePareja

/- Codex B · R351. La corrección compone entre tres parejas. Con una diferencia inicial conocida se decide la siguiente, incluso si es cero. -/
namespace CodexBLaCorreccionEntreTresCambios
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
open CodexBElArbolDeLaSiguientePareja (Libre arbol)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k m n p q r t a b u v h g : ℕ}
set_option maxHeartbeats 2150000

def avance (x i j r t : ℕ) : ℤ :=
  correccion x i j r t+coef x r t*(2^j*diferencia x i j)

theorem transporte (a : i<j) (b : r<t) :
    avance x i j r t=coef x i j*(2^t*diferencia x r t) := by
  rw [avance,elimina,derivada a.le,derivada b.le,sub_add_cancel]

theorem coeficiente (x : ℕ) (a : i<j) : coef x i j≠0 := by
  have := Int.odd_iff.mp (impar x a)
  omega

theorem real (a : i<j) (b : r<t) :
    avance x i j r t=0 ↔ iterar r x = iterar t x := by
  have e := coeficiente x a
  have f : (2:ℤ)^t≠0 := by positivity
  rw [transporte a b,diferencia]
  simp only [mul_eq_zero,e,f,false_or,sub_eq_zero,Int.natCast_inj]
  exact eq_comm

theorem fecha (a : i<j) (b : r<t) (n : ℕ) :
    (2:ℤ)^(t+n)∣avance x i j r t ↔ Coincide x r t n := by
  rw [transporte a b,quita x _ a,←derivada b.le,decide_par b.le]

theorem triangulo (x i j r t u v : ℕ) :
    coef x r t*correccion x i j u v =
    coef x u v*correccion x i j r t+coef x i j*correccion x r t u v := by
  unfold correccion
  ring

theorem fija_la_otra (a : i<j) (b : r<t) (e : Primera x k u v) (l : t<v)
    (n : ℕ) :
    (2:ℤ)^(t+n)∣coef x r t*correccion x i j u v-coef x u v*correccion x i j r t ↔
      Coincide x r t n := by
  rw [triangulo,add_sub_cancel_left,quita x _ a,todos e b l n]

theorem triangulo_exacto (a : i<j) (b : r<t) (e : Primera x k u v) (l : t<v) :
    let K := coef x r t*correccion x i j u v-coef x u v*correccion x i j r t
    (2:ℤ)^(t+valor x (r,t))∣K ∧ ¬(2:ℤ)^(t+valor x (r,t)+1)∣K := by
  dsimp only
  have d := CodexBLaCorreccionRecuperaElPasado.exacta e b l
  rwa [triangulo,add_sub_cancel_left,quita x _ a,quita x _ a]

end CodexBLaCorreccionEntreTresCambios
#print axioms CodexBLaCorreccionEntreTresCambios.transporte
#print axioms CodexBLaCorreccionEntreTresCambios.coeficiente
#print axioms CodexBLaCorreccionEntreTresCambios.real
#print axioms CodexBLaCorreccionEntreTresCambios.fecha
#print axioms CodexBLaCorreccionEntreTresCambios.triangulo
#print axioms CodexBLaCorreccionEntreTresCambios.fija_la_otra
#print axioms CodexBLaCorreccionEntreTresCambios.triangulo_exacto
