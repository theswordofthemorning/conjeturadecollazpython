import CodexBUnComienzoEnCualquierSubfamilia

/- Codex B · R362. Escalera con segundo índice (a+1)2^n menos uno. El prefijo exigido en cada peldaño es una sola clase de índices, incluso bajo restricciones impares. -/
namespace CodexBEscaleraDeFalsasAlarmas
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b u v h g d N B : ℕ}
set_option maxHeartbeats 2150000

def nivel (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => 2*nivel a n+1

def Cadena (x a n : ℕ) := ∀ k<n, Rotura x (nivel a k)

theorem formula (a n : ℕ) : nivel a n + 1=(a+1)*2^n := by
  induction n with
  | zero => rw [nivel,pow_zero,mul_one]
  | succ n ih => rw [nivel,pow_succ,←mul_assoc,←ih];omega

theorem crece (a : ℕ) : StrictMono (nivel a) :=
  strictMono_nat_of_lt_succ (fun i=>by rw [nivel];omega)

theorem base (a n : ℕ) : a≤nivel a n :=
  (crece a).monotone (Nat.zero_le n)

theorem avanza : Cadena x a (n+1) ↔ Cadena x a n ∧ Rotura x (nivel a n) := by
  unfold Cadena
  exact ⟨fun g=>⟨fun k l=>g k (by omega),g n (by omega)⟩,fun ⟨g,t⟩ k v=>
    (lt_or_eq_of_le (Nat.le_of_lt_succ v)).elim (g k) (fun e=>e.symm ▸ t)⟩

theorem identidad (h : 0<a) (b : x ≡ y [MOD 2^a]) (g : Cadena x a n) :
    Cadena y a n ↔ x ≡ y [MOD 2^nivel a n] := by
  induction n with
  | zero => exact ⟨fun _=>b,fun _ k l=>by omega⟩
  | succ n ih =>
    obtain ⟨t,r⟩ := avanza.mp g
    have v := base a n
    rw [avanza,ih t,nivel]
    refine ⟨fun ⟨e,f⟩=>?_,fun u=>?_⟩
    · have z := (juntos (by omega : 0<nivel a n) r e).mp f
      rwa [two_mul]
    have e := u.of_dvd (pow_dvd_pow 2 (by omega : nivel a n≤2*nivel a n+1))
    refine ⟨e,(juntos (by omega : 0<nivel a n) r e).mpr ?_⟩
    rwa [two_mul] at u

theorem existe (h : 0<a) (c : Nat.Coprime 2 q) (x n : ℕ) :
    ∃ z, Cadena (X x a q z) a n := by
  induction n with
  | zero => exact ⟨0,fun _ l=>by omega⟩
  | succ n ih =>
    obtain ⟨z,g⟩ := ih
    have v := base a n
    obtain ⟨u,b,e⟩ := elige (h.trans_le v) c (X x a q z)
    let t := X (X x a q z) (nivel a n) q u
    have p := conserva (X x a q z) (nivel a n) q u
    have f : Cadena t a n := (identidad h (p.of_dvd (pow_dvd_pow 2 v)) g).mpr p
    have s : Cadena t a (n+1) := avanza.mpr ⟨f,(e u).mpr (Nat.mod_eq_of_lt b)⟩
    obtain ⟨d,w⟩ := Nat.exists_eq_add_of_le v
    refine ⟨z+2^d*u,?_⟩
    have k : X x a q (z+2^d*u)=t := by unfold t X;rw [w,pow_add];ring
    rwa [k]

theorem unica_rama (h : 0<a) (c : Nat.Coprime 2 q) (x n : ℕ) :
    ∃ z<2^(nivel a n-a), ∀ t, Cadena (X x a q t) a n ↔ t%2^(nivel a n-a)=z := by
  obtain ⟨z,g⟩ := existe h c x n
  let d := nivel a n-a
  refine ⟨z%2^d,Nat.mod_lt _ (by positivity),fun t=>?_⟩
  have b := (conserva x a q z).symm.trans (conserva x a q t)
  rw [identidad h b g]
  have v := base a n
  have f : nivel a n=a+d := by unfold d;omega
  exact Iff.trans (by rw [←f] : X x a q z ≡ X x a q t [MOD 2^nivel a n] ↔
    X x a q z ≡ X x a q t [MOD 2^(a+d)]) ((compara x a c).trans eq_comm)

end CodexBEscaleraDeFalsasAlarmas
#print axioms CodexBEscaleraDeFalsasAlarmas.formula
#print axioms CodexBEscaleraDeFalsasAlarmas.crece
#print axioms CodexBEscaleraDeFalsasAlarmas.base
#print axioms CodexBEscaleraDeFalsasAlarmas.avanza
#print axioms CodexBEscaleraDeFalsasAlarmas.identidad
#print axioms CodexBEscaleraDeFalsasAlarmas.existe
#print axioms CodexBEscaleraDeFalsasAlarmas.unica_rama
