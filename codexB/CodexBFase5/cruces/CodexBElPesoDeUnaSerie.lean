import CodexBUnCalendarioAMedida

/- Codex B · R371. Una misma cartografía de fechas admite dos pesos opuestos. Con n tramos hay exactamente n+3 marcas y cabe intercambiar ceros y unos. -/
namespace CodexBElPesoDeUnaSerie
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b c u v h g d N B m w : ℕ}
set_option maxHeartbeats 2150000

variable {f : ℕ → ℕ}

theorem paso (x i : ℕ) : peso (i+1) x=peso i x+bits x i :=
  CodexBDosBloquesDeParidad.suma x i

theorem liso (l : a≤b) (e : ∀ i, a ≤ i → i<b → bits x i=v) :
    peso b x+a*v=peso a x+b*v := by
  induction b, l using Nat.le_induction with
  | base => rfl
  | succ b h ih =>
    have t := ih (fun i r s=>e i r (by omega))
    rw [paso,e _ h (by omega),Nat.succ_mul]
    omega

theorem hueco (h : Hueco (bits x) u v a b) :
    peso b x+a*v+v=peso a x+b*v+u := by
  have w := h.dist
  have e := liso (show a≤b-1 by omega) h.fondo
  have t := paso x (b-1)
  have z := Nat.succ_mul (b-1) v
  rw [h.final,Nat.sub_add_cancel (by omega : 1≤b)] at t
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤b)] at z
  omega

theorem reloj (p : Plan d f) (h : Serie (bits x) u v f n) (e : k≤n+2) :
    peso (f k) x+d*v+(k+1)*v=peso d x+f k*v+(k+1)*u := by
  induction k with
  | zero =>
    have w := (h 0 (by omega)).inicio
    rw [p.inicial,Nat.add_sub_cancel] at w
    rw [p.inicial,paso,w,Nat.succ_mul d v,zero_add,one_mul,one_mul]
    omega
  | succ k ih =>
    have z := hueco (h k (by omega))
    have := ih (by omega)
    rw [Nat.succ_mul (k+1) v,Nat.succ_mul (k+1) u]
    omega

theorem par (p : Plan d f) (h : Serie (bits x) 1 0 f n) :
    peso (f (n+2)) x=peso d x+(n+3) := by
  simpa only [mul_zero,mul_one,add_zero] using reloj p h le_rfl

theorem impar (p : Plan d f) (h : Serie (bits x) 0 1 f n) :
    peso (f (n+2)) x+d+(n+3)=peso d x+f (n+2) := by
  simpa only [mul_zero,mul_one,add_zero] using reloj p h le_rfl

theorem iguales (g : Serie (bits x) u v f n) {u' v' : ℕ} (g' : Serie (bits y) u' v' f n)
    (l : k<n) (a : f (k+1)+1≤w) (b : w≤f (k+2)) :
    (Separa x w ↔ Separa y w) ∧ (∀ i j, Primera x w i j ↔ Primera y w i j) := by
  exact ⟨(bandas (marcas g l) a b).trans (bandas (marcas g' l) a b).symm,
    fun _ _=>(mapa (marcas g l) a b).trans (mapa (marcas g' l) a b).symm⟩

end CodexBElPesoDeUnaSerie
#print axioms CodexBElPesoDeUnaSerie.paso
#print axioms CodexBElPesoDeUnaSerie.liso
#print axioms CodexBElPesoDeUnaSerie.hueco
#print axioms CodexBElPesoDeUnaSerie.reloj
#print axioms CodexBElPesoDeUnaSerie.par
#print axioms CodexBElPesoDeUnaSerie.impar
#print axioms CodexBElPesoDeUnaSerie.iguales
