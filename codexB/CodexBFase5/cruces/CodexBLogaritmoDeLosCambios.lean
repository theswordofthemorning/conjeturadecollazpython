import CodexBCuatroEnUnaFranjaDeCambios

/- Codex B · R358. Cada cuatro cambios el segundo índice crece por un factor de al menos 6/5 después de restar cuatro. Cota logarítmica para cualquier órbita. -/
namespace CodexBLogaritmoDeLosCambios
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b u v h g d N B : ℕ}
set_option maxHeartbeats 3200000

variable {S : Finset ℕ}

def avanza (n : ℕ) := n+n/5

theorem tramos (e : ∀ j∈S, Cambio x j ∧ N≤j ∧ j<avanza^[n] N) : #S≤4*n := by
  induction n generalizing S N with
  | zero =>
    have w : S=∅ := by
      apply eq_empty_of_forall_notMem
      intro i g
      exact (e i g).2.2.not_ge (e i g).2.1
    simp [w]
  | succ n ih =>
    let F := fun j=>j<avanza N
    have t : #(S.filter F)≤4 := by
      apply franja (x:=x) (N:=N) (B:=N/5) (by omega)
      intro j m
      obtain ⟨v,w⟩ := mem_filter.mp m
      exact ⟨(e j v).1,(e j v).2.1,w⟩
    have z : #(S.filter (fun j=>¬F j))≤4*n := by
      apply ih (N:=avanza N)
      intro j m
      obtain ⟨v,w⟩ := mem_filter.mp m
      obtain ⟨a,_,b⟩ := e j v
      rw [Function.iterate_succ_apply] at b
      exact ⟨a,le_of_not_gt w,b⟩
    have := card_filter_add_card_filter_not (s:=S) F
    omega

theorem dobla (N : ℕ) : 2*N≤avanza^[4] N+4 := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,avanza]
  omega

theorem veces (b : ℕ) : 4+2^b≤avanza^[4*b] 5 := by
  induction b with
  | zero => decide
  | succ b ih =>
    have := dobla (avanza^[4*b] 5)
    rw [Nat.mul_succ,add_comm (4*b),Function.iterate_add_apply,pow_succ]
    omega

theorem inicial (e : ∀ j∈S, Cambio x j ∧ j<5) : #S≤2 := by
  apply cardinal_dos
  intro j a t c v d r s
  have f := posicion (e j a).1
  have g := posicion (e t c).1
  have h := posicion (e v d).1
  have l := basico f g r
  have m := basico g h s
  have u := f.1
  have o := g.1
  have := (e v d).2
  have z := Nat.gcd_pos_of_pos_left (t-primer x t) (by omega : 0<j-primer x j)
  have w := Nat.gcd_pos_of_pos_left (v-primer x v) (by omega : 0<t-primer x t)
  omega

theorem logaritmo (e : ∀ j∈S, Cambio x j ∧ j<4+2^b) : #S≤2+16*b := by
  let F := fun j : ℕ=>j<5
  have u : #(S.filter F)≤2 := inicial (x:=x) (fun j v=>
    ⟨(e j (mem_filter.mp v).1).1,(mem_filter.mp v).2⟩)
  have w : #(S.filter (fun j=>¬F j))≤4*(4*b) := by
    apply tramos (x:=x) (N:=5)
    intro j z
    obtain ⟨s,t⟩ := mem_filter.mp z
    exact ⟨(e j s).1,le_of_not_gt t,(e j s).2.trans_le (veces b)⟩
  have := card_filter_add_card_filter_not (s:=S) F
  omega

end CodexBLogaritmoDeLosCambios
#print axioms CodexBLogaritmoDeLosCambios.tramos
#print axioms CodexBLogaritmoDeLosCambios.dobla
#print axioms CodexBLogaritmoDeLosCambios.veces
#print axioms CodexBLogaritmoDeLosCambios.inicial
#print axioms CodexBLogaritmoDeLosCambios.logaritmo
