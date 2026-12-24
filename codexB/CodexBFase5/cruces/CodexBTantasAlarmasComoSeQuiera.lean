import CodexBOchoPesosTrasLasMarcas

/- Codex B · R378. Cota inferior simultánea para todos los destinos pequeños en cada altura binaria de cada subfamilia. El mapa de las marcas ocupa exactamente dos cambios por tramo. -/
namespace CodexBTantasAlarmasComoSeQuiera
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
open CodexBEnLaAlturaBinariaExacta (EscribeTodo inyecta)
open CodexBOchoPesosTrasLasMarcas (inicio gasto llega demora)
open CodexBUnaListaDeTodosLosCambios (aparentes aparente)
open CodexBCuantasFalsasAlarmasEnTotal (limite cuenta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b c u v h g d N B m w : ℕ}
set_option maxHeartbeats 3100000

variable {f : ℕ → ℕ} {L K P M H e : ℕ}

theorem falsas (g : Serie (bits x) u v f n) (e : x<2^H) :
    2*n≤#(aparentes x H) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [←CodexBElMapaDeLosHuecos.total g]
    apply card_le_card
    intro j l
    obtain ⟨r,t⟩ := mem_filter.mp l
    have p := marcas g (by omega : n<n+1)
    have a := p.izq.pos
    have b := p.izq.dist
    have c := p.der.dist
    have z := (bandas p (by omega : f (n+1)+1≤f (n+2)) le_rfl).mpr (by omega)
    refine (aparente e).mpr ⟨t,fun d=>?_⟩
    exact z _ _ (posicion t).1 (mem_Ioc.mp r).2 (by rw [d])

def rapido (d : ℕ) : ℕ → ℕ
  | 0 => d+1
  | i+1 => 2*rapido d i+3

theorem plan (d : ℕ) : Plan d (rapido d) :=
  ⟨rfl,fun _=>le_rfl⟩

theorem formula (d n : ℕ) : rapido d n+3=(d+4)*2^n := by
  induction n with
  | zero => rw [rapido,pow_zero,mul_one]
  | succ n ih => rw [rapido,pow_succ,←mul_assoc,←ih];omega

def coste (a b h : ℕ) := 4*(D b+4)+7+2*3^(peso (D b) a+h+12)

theorem geometrica (a b h n : ℕ) : gasto a b h n (rapido (D b))≤coste a b h*3^n := by
  have u := formula (D b) (n+2)
  rw [pow_add,←mul_assoc] at u
  have t := Nat.mul_le_mul_left (D b+4) (Nat.pow_le_pow_left (by decide : 2≤3) n)
  have r : 1≤3^n := Nat.one_le_pow n _ (by decide)
  unfold gasto coste demora inicio
  rw [show peso (D b) a+(n+3)+7+(h+2)=peso (D b) a+h+12+n by omega,
    pow_add 3 _ n,add_mul,add_mul,mul_assoc 4,mul_assoc 2]
  omega

theorem todos (p : viajero a) (q : reducido a b h) (n r : ℕ) (l : coste a b h*3^n≤N) :
    ∃ R : ℕ → ℕ, Set.InjOn R (Set.Icc 1 (2^r)) ∧ ∀ x, 0<x → x≤2^r →
      Dentro a b h 1 0 (rapido (D b)) n (R x) ∧
      2^(N+r)<R x ∧ R x<2^(N+r+1) ∧ Codigo (inicio a b n+1) N x (R x) ∧
      Identicos x (R x) ∧ 2*n≤#(aparentes (R x) (N+r+1)) ∧
      #(aparentes (R x) (N+r+1))≤limite (N+r+1) := by
  have u := llega (plan (D b)) p q ((geometrica a b h n).trans l)
  obtain ⟨R,t,y⟩ := inyecta u (by unfold inicio;omega) r
  refine ⟨R,t,fun x z v=>?_⟩
  obtain ⟨d,s,e,c,k⟩ := y x z v
  exact ⟨d,s,e,c,k,falsas d.serie e,cuenta _ _⟩

end CodexBTantasAlarmasComoSeQuiera
#print axioms CodexBTantasAlarmasComoSeQuiera.falsas
#print axioms CodexBTantasAlarmasComoSeQuiera.plan
#print axioms CodexBTantasAlarmasComoSeQuiera.formula
#print axioms CodexBTantasAlarmasComoSeQuiera.geometrica
#print axioms CodexBTantasAlarmasComoSeQuiera.todos
