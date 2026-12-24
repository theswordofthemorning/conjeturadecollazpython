import CodexBUnaUnidadDeErrorEnElDestino
import CodexBUnaCopiaEnCadaFranja

/- Codex B · R376. El error de una unidad sitúa la copia estrictamente entre dos potencias consecutivas de dos para toda altura a partir del umbral. -/
namespace CodexBEnLaAlturaBinariaExacta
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
open CodexBTresMarcasEnLaPalabra (Hueco Marcas cual central derecha)
open CodexBLosDosRelojesDeLasMarcas (Reloj exacto corto largo lectura)
open CodexBDosHuecosConLaMismaLongitud (mapa bandas dos_cambios)
open CodexBElMapaDeLosHuecos (Serie marcas tramo recuento)
open CodexBCopiaSimultanea (D alza cabecera)
open CodexBCincoFechasDeAjuste (cambia)
open CodexBEscribirTodosLosBits (Escribe solo_uno alguno)
open CodexBUnCalendarioAMedida (Plan trama completa genera determina empieza)
open CodexBDosBloquesDeParidad (suma)
open CodexBElPesoDeUnaSerie (iguales)
open CodexBEncuentroDieciseis (viajero)
open CodexBAlcanzaCadaViajero (clase)
open CodexBCincoFechasDeAjuste (reducido baja)
open CodexBCopiaSimultanea (apto sincroniza dentro)
open CodexBLaSubfamiliaDeLasMarcas (Dentro Copia caben interna mantiene)
open CodexBCartografia (Coordenadas ventana)
open CodexBFijarElDestinoConUnImpar (umbral)
open CodexBCopiaSimultanea (Q A)
open CodexBVentanaTernaria (largo)
open CodexBUnaUnidadDeErrorEnElDestino (acota coloca)
open CodexBUnaCopiaEnCadaFranja (Codigo decodifica)
open CodexBOchoEtiquetasEnLaBanda (Guarda guarda)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b c u v h g d N B m w : ℕ}
set_option maxHeartbeats 2150000

variable {f : ℕ → ℕ} {L K P M H e : ℕ}

theorem escala (p : 0<z) (g : z≤w) : ∃ i, w<2^i*z ∧ 2^i*z≤2*w := by
  have h : ∃ i, w<2^i*z := ⟨w,lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ p)⟩
  let i := Nat.find h
  have l : w<2^i*z := Nat.find_spec h
  refine ⟨i,l,?_⟩
  have r : 0 < i := by
    by_contra! a
    rw [show i=0 by omega,pow_zero,one_mul] at l
    omega
  have t : 2^(i-1)*z≤w := le_of_not_gt (Nat.find_min h (by change i-1 < i;omega))
  have e := Nat.mul_le_mul_left 2 t
  rwa [←mul_assoc,←pow_succ',Nat.sub_add_cancel r] at e

theorem altura (g : acota N K x z) (e : 3^K*2^r<z) (w : z≤2*(3^K*2^r)) :
    2^(N+r)<x ∧ x<2^(N+r+1) := by
  obtain ⟨a,b⟩ := g
  have t := Nat.mul_le_mul_left (2^N) (show 3^K*2^r+1≤z from e)
  have y := Nat.mul_le_mul_left (2^N) w
  rw [mul_add,mul_one,mul_left_comm (2^N) (3^K),←pow_add] at t
  rw [show 2^N*(2*(3^K*2^r))=3^K*2^(N+r+1) by rw [pow_succ,pow_add];ring] at y
  exact ⟨Nat.lt_of_mul_lt_mul_left (show 3^K*2^(N+r)<3^K*x by omega),
         Nat.lt_of_mul_lt_mul_left (a.trans_le y)⟩

def EscribeTodo (N K : ℕ) (F : ℕ → Prop) :=
  ∀ t<8, ∀ z, z%3≠0 → ∃ x, F x ∧ iterar N x=z ∧ peso N x=K+t ∧ acota N (K+t) x z

theorem punto {F : ℕ → Prop} (f : EscribeTodo N K F) (l : 3≤K) (g : 0<x) (p : x≤2^r) :
    ∃ y, F y ∧ 2^(N+r)<y ∧ y<2^(N+r+1) ∧ Codigo K N x y := by
  obtain ⟨z,t,h,v,d⟩ := guarda g
  have u : z≤3^(K+t)*2^r := le_trans d (Nat.mul_le_mul
    (show 3^3≤3^(K+t) from Nat.pow_le_pow_right (by decide) (by omega)) p)
  have b := h.1.2
  obtain ⟨i,a,e⟩ := escala (by omega : 0<z) u
  obtain ⟨y,w,s,q,m⟩ := f t v (2^i*z) (CodexBPasoTernario.unidad _ b _)
  have c := altura m a e
  exact ⟨y,w,c.1,c.2,t,z,i,0,h,v,q,s⟩

theorem inyecta {F : ℕ → Prop} (f : EscribeTodo N K F) (l : 3≤K) (r : ℕ) :
    ∃ R : ℕ → ℕ, Set.InjOn R (Set.Icc 1 (2^r)) ∧ ∀ x, 0<x → x≤2^r →
      F (R x) ∧ 2^(N+r)<R x ∧ R x<2^(N+r+1) ∧ Codigo K N x (R x) ∧ Identicos x (R x) := by
  have h (x : ℕ) : ∃ y, 0<x → x≤2^r →
      F y ∧ 2^(N+r)<y ∧ y<2^(N+r+1) ∧ Codigo K N x y := by
    by_cases e : 0<x ∧ x≤2^r
    · obtain ⟨y,t⟩ := punto f l e.1 e.2
      exact ⟨y,fun _ _=>t⟩
    exact ⟨0,fun u v=>False.elim (e ⟨u,v⟩)⟩
  choose R d using h
  refine ⟨R,?_,fun x a b=>?_⟩
  · intro x a y b p
    have t := (d x a.1 a.2).2.2.2
    rw [p] at t
    exact decodifica t (d y b.1 b.2).2.2.2
  obtain ⟨e,u,w,t⟩ := d x a b
  exact ⟨e,u,w,t,CodexBUnaCopiaEnCadaFranja.clase t⟩

end CodexBEnLaAlturaBinariaExacta
#print axioms CodexBEnLaAlturaBinariaExacta.escala
#print axioms CodexBEnLaAlturaBinariaExacta.altura
#print axioms CodexBEnLaAlturaBinariaExacta.punto
#print axioms CodexBEnLaAlturaBinariaExacta.inyecta
