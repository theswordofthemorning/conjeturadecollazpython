import CodexBUnaCoordenadaParaTodasLasUves

/- Codex B · R433. Los numeradores alineados de los viajeros que llegan al 2 dan el árbol completo de V por sus tritos finales. Cada paso quita un trito. -/
namespace CodexBElArbolDeLosNumeradores
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBCopiasEnProgresion (positivo)
open CodexBDosBloquesDeParidad (Iguales criterio)
open IgualdadIdentitaria (Identicos LlegaA1 Collatz llega_a_1_iff)
open CodexBUnDigitoEnTresFechas (tinta Lee Admite Siempre separa parte)
open CodexBLaEntradaPorElCuatro (Entrada)
open CodexBNumeradorDeLaPrimeraEntrada (extremo num)
open CodexBLosTritosLeenHaciaAtras (ultima atras prefijo sufijo)
open CodexBLaIgualdadIdentitariaSinHipotesis (cruce)
open CodexBElRelojDeDosViajeros (PrimeraV centro)
open CodexBElDenominadorExactoDeUnaUve (certificado)
open CodexBCuantosPasosSeCancelan (recta tritos misma cancela cola)
open CodexBUnaCoordenadaParaTodasLasUves (clave junta equivale misma_capa uve ramas cambio_escala)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000

def etiqueta (H x d : ℕ) : ℤ := 8^(H-d)*num x d

theorem forma (h : d≤H) (x : ℕ) :
    etiqueta H x d=8^H*extremo x d-55*clave H x d := by
  unfold etiqueta num clave
  rw [mul_sub,←mul_assoc,←pow_add,Nat.sub_add_cancel h,mul_left_comm (8^(H-d):ℤ) 55]

theorem numeradores (h : i≤H) (l : j≤H) (w : iterar i x = iterar j y) :
    etiqueta H x i ≡ etiqueta H y j [ZMOD 3^u] ↔ junta H x i y j u := by
  have v : extremo x i=extremo y j := by unfold extremo;rw [w]
  rw [forma h,forma l,v,Int.modEq_iff_dvd,sub_sub_sub_cancel_left,←mul_sub]
  have z : IsCoprime (3:ℤ) 55 := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  rw [junta,Int.modEq_iff_dvd,←neg_sub (clave H x i),dvd_neg]
  exact ⟨fun t=>z.pow_left.dvd_of_dvd_mul_left t,fun t=>dvd_mul_of_dvd_right t _⟩

theorem dos (h : i≤H) (l : j≤H) (a : u ≤ i) (b : u≤j)
    (p : iterar i x=2) (q : iterar j y=2) :
    etiqueta H x i ≡ etiqueta H y j [ZMOD 3^u] ↔
      iterar (i-u) x = iterar (j-u) y := by
  rw [numeradores h l (p.trans q.symm),uve h l a b (p.trans q.symm)]

theorem escribe (h : d+1≤H) (x : ℕ) :
    clave H x (d+1)=clave H (T x) d+3^d*(8^(H-(d+1))*↑(x%2)) := by
  unfold clave
  rw [tinta,show H-d=H-(d+1)+1 by omega,pow_succ 8]
  ring

theorem trunca (h : d+1≤H) (x : ℕ) :
    clave H x (d+1) ≡ clave H (T x) d [ZMOD 3^d] := by
  apply Int.ModEq.symm
  rw [escribe h,Int.modEq_iff_dvd,add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem retrocede (h : d+1≤H) (x : ℕ) :
    etiqueta H x (d+1)=etiqueta H (T x) d-3^d*(55*8^(H-(d+1))*↑(x%2)) := by
  have g : extremo x (d+1)=extremo (T x) d := by unfold extremo;rw [iterar]
  rw [forma h,forma (show d≤H by omega),escribe h,g]
  ring

end CodexBElArbolDeLosNumeradores
#print axioms CodexBElArbolDeLosNumeradores.forma
#print axioms CodexBElArbolDeLosNumeradores.numeradores
#print axioms CodexBElArbolDeLosNumeradores.dos
#print axioms CodexBElArbolDeLosNumeradores.escribe
#print axioms CodexBElArbolDeLosNumeradores.trunca
#print axioms CodexBElArbolDeLosNumeradores.retrocede
