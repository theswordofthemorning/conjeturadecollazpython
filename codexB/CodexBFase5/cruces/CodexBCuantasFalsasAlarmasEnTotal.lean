import CodexBLogaritmoDeLosCambios

/- Codex B · R359. A lo sumo doce más dieciséis por octava a partir de ocho bits. Se cuenta también la semilla que jamás repita un entero. -/
namespace CodexBCuantasFalsasAlarmasEnTotal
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b u v h g d N B : ℕ}
set_option maxHeartbeats 2150000

variable {S : Finset ℕ}

theorem separacion (a : Cambio x j) (c : Cambio x t) (g : j<t) : j+1<t := by
  have v := (posicion a).1
  have := basico (posicion a) (posicion c) g
  have w := Nat.gcd_pos_of_pos_left (t-primer x t) (by omega : 0<j-primer x j)
  omega

theorem cortos (e : ∀ j∈S, Cambio x j ∧ j<2*n+1) : #S≤n := by
  rw [←card_range n]
  apply card_le_card_of_injOn (fun j=>(j-1)/2)
  · intro j m
    obtain ⟨u,v⟩ := e j m
    have := (posicion u).1
    exact mem_range.mpr (show (j-1)/2<n by omega)
  intro j a t c h
  change (j-1)/2=(t-1)/2 at h
  have u := (e j a).1
  have v := (e t c).1
  have g := (posicion u).1
  have s := (posicion v).1
  rcases lt_trichotomy j t with l|l|l
  · have := separacion u v l
    omega
  · exact l
  have := separacion v u l
  omega

theorem veces (b : ℕ) : 4+20*2^b≤avanza^[4*b] 24 := by
  induction b with
  | zero => decide
  | succ b ih =>
    have := dobla (avanza^[4*b] 24)
    rw [Nat.mul_succ,add_comm (4*b),Function.iterate_add_apply,pow_succ]
    omega

theorem bloques (e : ∀ j∈S, Cambio x j ∧ j<4+20*2^b) : #S≤12+16*b := by
  let F := fun j : ℕ=>j<24
  have u : #(S.filter F)≤12 := by
    apply cortos (x:=x)
    intro j v
    obtain ⟨k,r⟩ := mem_filter.mp v
    exact ⟨(e j k).1,lt_trans (show j<24 from r) (by decide)⟩
  have w : #(S.filter (fun j=>¬F j))≤4*(4*b) := by
    apply tramos (x:=x) (N:=24)
    intro j z
    obtain ⟨s,t⟩ := mem_filter.mp z
    exact ⟨(e j s).1,le_of_not_gt t,(e j s).2.trans_le (veces b)⟩
  have := card_filter_add_card_filter_not (s:=S) F
  omega

def limite (h : ℕ) := 12+16*Nat.log 2 (h/4)

theorem cuenta (x h : ℕ) : #(aparentes x h)≤limite h := by
  apply bloques (x:=x)
  intro j m
  obtain ⟨w,_⟩ := mem_filter.mp m
  obtain ⟨a,c⟩ := mem_filter.mp w
  have t := mem_range.mp a
  have p := Nat.lt_pow_succ_log_self (by decide : 1<2) (h/4)
  rw [pow_succ] at p
  unfold tope at t
  exact ⟨c,by omega⟩

theorem total (l : x<2^h) (e : ∀ j∈S, Cambio x j) : #S≤limite h+1 := by
  let F := fun j =>iterar (primer x j) x ≠ iterar j x
  have w : #(S.filter F)≤limite h := by
    refine (card_le_card ?_).trans (cuenta x h)
    intro j m
    obtain ⟨v,a⟩ := mem_filter.mp m
    exact (aparente l).mpr ⟨e j v,a⟩
  have u : #(S.filter (fun j=>¬ F j))≤1 := by
    apply card_le_one.mpr
    intro j a t c
    have g : ∀ y∈S.filter (fun j=>¬ F j), finReal x y := by
      intro y b
      obtain ⟨p,q⟩ := mem_filter.mp b
      exact ⟨e y p,not_not.mp q⟩
    exact le_antisymm (final (g t c) (g j a).1) (final (g j a) (g t c).1)
  have := card_filter_add_card_filter_not (s:=S) F
  omega

end CodexBCuantasFalsasAlarmasEnTotal
#print axioms CodexBCuantasFalsasAlarmasEnTotal.separacion
#print axioms CodexBCuantasFalsasAlarmasEnTotal.cortos
#print axioms CodexBCuantasFalsasAlarmasEnTotal.veces
#print axioms CodexBCuantasFalsasAlarmasEnTotal.bloques
#print axioms CodexBCuantasFalsasAlarmasEnTotal.cuenta
#print axioms CodexBCuantasFalsasAlarmasEnTotal.total
