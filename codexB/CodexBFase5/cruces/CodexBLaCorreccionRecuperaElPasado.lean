import CodexBDosRelojesConSigno

/- Codex B · R349. La corrección entre dos parejas da todas las fechas anteriores. Sólo se usan las t primeras paridades y el dato de la pareja en t. -/
namespace CodexBLaCorreccionRecuperaElPasado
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k m n p q r t a b u v h g : ℕ}
set_option maxHeartbeats 2150000

theorem lee (e : Coincide x r t k) (d : r<t) (l : i<j) (u : j+n≤t+k) :
    Coincide x i j n ↔ (2:ℤ)^(j+n)∣correccion x i j r t := by
  have a := dvd_trans (pow_dvd_pow (2:ℤ) u) ((decide_par d.le).mp e)
  rw [elimina,dvd_sub_right (dvd_mul_of_dvd_right a _),quita x _ d,decide_par l.le]

theorem primera (e : Coincide x r t k) (d : r<t) (b : t≤k) :
    Primera x k r t ↔
      ∀ i j, i<j → j<t → ¬(2:ℤ)^(j+k)∣correccion x i j r t := by
  refine ⟨fun g i j l u h=>g.2.2.2 i j l u
    ((lee e d l (by omega : j+k≤t+k)).mpr h),fun h=>⟨d,b,e,?_⟩⟩
  intro i j l u a
  exact h i j l u ((lee e d l (by omega : j+k≤t+k)).mp a)

theorem todos (h : Primera x k r t) (l : i<j) (u : j<t) (n : ℕ) :
    Coincide x i j n ↔ (2:ℤ)^(j+n)∣correccion x i j r t := by
  by_cases w : n≤k
  · exact lee h.2.2.1 h.1 l (by omega)
  have b := h.2.2.2 _ _ l u
  have a := (primera h.2.2.1 h.1 h.2.1).mp h i j l u
  constructor
  · exact fun e=>False.elim (b (Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega : k≤n)) e))
  exact fun e=>False.elim (a (dvd_trans (pow_dvd_pow _ (by omega : j+k≤j+n)) e))

theorem exacta (h : Primera x k r t) (l : i<j) (u : j<t) :
    (2:ℤ)^(j+valor x (i,j))∣correccion x i j r t ∧
    ¬(2:ℤ)^(j+valor x (i,j)+1)∣correccion x i j r t := by
  have d : Distintos x j := fun a b c f w=>
    h.2.2.2 a b c (by omega) (by rw [w])
  rw [add_assoc,←todos h l u,←todos h l u]
  exact ⟨(valoracion d l le_rfl).mpr le_rfl,fun e=>Nat.not_succ_le_self _
    ((valoracion d l le_rfl).mp e)⟩

theorem no_nula (h : Primera x k r t) (l : i<j) (u : j<t) :
    correccion x i j r t≠0 :=
  fun e=>(exacta h l u).2 (by rw [e];exact dvd_zero _)

theorem datos (h : Primera x k r t) (e : x ≡ y [MOD 2^t]) (l : i<j) (u : j<t) :
    Coincide x i j n ↔ (2:ℤ)^(j+n)∣correccion y i j r t := by
  rw [todos h l u,fija l u.le h.1 e]

end CodexBLaCorreccionRecuperaElPasado
#print axioms CodexBLaCorreccionRecuperaElPasado.lee
#print axioms CodexBLaCorreccionRecuperaElPasado.primera
#print axioms CodexBLaCorreccionRecuperaElPasado.todos
#print axioms CodexBLaCorreccionRecuperaElPasado.exacta
#print axioms CodexBLaCorreccionRecuperaElPasado.no_nula
#print axioms CodexBLaCorreccionRecuperaElPasado.datos
