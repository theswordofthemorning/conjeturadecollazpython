import CodexBEscaleraDeFalsasAlarmas

/- Codex B · R363. En cada clase de congruencia no trivial, n alertas a una altura en bits menor que una constante por 2^n. El orden logarítmico es necesario. -/
namespace CodexBElLogaritmoEsNecesario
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
open CodexBElInicioDeCadaCambio (unica)
open CodexBElPeriodoBreveDelCentro (Cerca Tramo copia_a diferentes paso comun empuja)
open CodexBLaFronteraIzquierda (anterior solo_una ultimo dos_juntas)
open CodexBCuatroConIndicePequeno (Cortas Buena cuatro a_lo_sumo_dos)
open CodexBElPeriodoLlegaAlSegundo (pasa quedan)
open CodexBElCuartoObligaAGirar (descarta)
open CodexBCuatroEnUnaFranjaDeCambios (franja cardinal_dos)
open CodexBLogaritmoDeLosCambios (avanza tramos dobla logaritmo)
open CodexBUnaListaDeTodosLosCambios (finReal aparentes aparente final)
open CodexBCuantasFalsasAlarmasEnTotal (limite cuenta total separacion)
open CodexBUnaCopiaYUnBit (Primitiva primera amplia)
open CodexBRamificacionDeUnaFecha (X Sale juntos conserva compara)
open CodexBUnComienzoEnCualquierSubfamilia (Alarma Rotura elige exacta prepara siguiente)
open CodexBEscaleraDeFalsasAlarmas (nivel Cadena formula crece base avanza identidad unica_rama)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b u v h g d N B : ℕ}
set_option maxHeartbeats 2150000

theorem alarma (h : 0<a) (g : Cadena x a (n+1)) (b : k<n) :
    Alarma x (nivel a (k+1)) := by
  have d := g k (by omega)
  have e := g (k+1) (by omega)
  rw [nivel] at e ⊢
  exact siguiente (h.trans_le (base a k)) d e

theorem todas (h : 0<a) (g : Cadena x a (n+1)) (l : x<2^b) :
    n≤#(aparentes x b) := by
  rw [←card_range n]
  apply card_le_card_of_injOn (fun i=>nivel a (i+1))
  · intro i m
    obtain ⟨u,v,w,_⟩ := exacta (alarma h g (mem_range.mp m))
    exact (aparente l).mpr ⟨u,by dsimp only;rw [v];exact w⟩
  intro i _ j _ e
  exact Nat.succ.inj ((crece a).injective e)

theorem cabe (v : x<2^a*q) (w : q≤2^r) (e : a≤p) (g : z<2^(p-a)) :
    X x a q z<2^(p+r) := by
  calc
    _ < 2^a*q+2^a*q*z := Nat.add_lt_add_right v _
    _ = 2^a*q*(z+1) := by ring
    _ ≤ 2^a*q*2^(p-a) := Nat.mul_le_mul_left _ g
    _ = 2^p*q := by rw [mul_right_comm,←pow_add,Nat.add_sub_of_le e]
    _ ≤ 2^(p+r) := by rw [pow_add]; exact Nat.mul_le_mul_left _ w

theorem altura (n a r : ℕ) : nivel a (n+1)+r<(2*(a+1)+r)*2^n := by
  have b := formula a (n+1)
  rw [pow_succ] at b
  have l := Nat.le_mul_of_pos_right r (by positivity : 0<2^n)
  rw [add_mul,mul_assoc, mul_left_comm 2 (a+1) (2^n),mul_comm 2 (2^n)]
  omega

theorem necesaria (h : 0<a) (c : Nat.Coprime 2 q) (v : x<2^a*q) (w : q≤2^r) (n : ℕ) :
    ∃ z, X x a q z<2^((2*(a+1)+r)*2^n) ∧
      n≤#(aparentes (X x a q z) ((2*(a+1)+r)*2^n)) := by
  obtain ⟨z,b,f⟩ := unica_rama h c x (n+1)
  have l := lt_trans (cabe v w (base a (n+1)) b)
    (Nat.pow_lt_pow_right (by decide : 1<2) (altura n a r))
  exact ⟨z,l,todas h ((f z).mpr (Nat.mod_eq_of_lt b)) l⟩

theorem finita (h : 0<a) (x : ℕ) : ¬∀ n, Cadena x a n := by
  intro f
  have l := Nat.lt_two_pow_self (n:=x+1)
  have u := todas h (f (limite (x+1)+1+1)) (by omega : x<2^(x+1))
  exact (Nat.lt_succ_self _).not_ge (u.trans (cuenta x (x+1)))

end CodexBElLogaritmoEsNecesario
#print axioms CodexBElLogaritmoEsNecesario.alarma
#print axioms CodexBElLogaritmoEsNecesario.todas
#print axioms CodexBElLogaritmoEsNecesario.cabe
#print axioms CodexBElLogaritmoEsNecesario.altura
#print axioms CodexBElLogaritmoEsNecesario.necesaria
#print axioms CodexBElLogaritmoEsNecesario.finita
