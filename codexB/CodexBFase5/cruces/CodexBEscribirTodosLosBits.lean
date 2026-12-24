import CodexBElMapaDeLosHuecos
import CodexBCincoFechasDeAjuste
import CodexBRamificacionDeUnaFecha

/- Codex B · R369. Una sola subfamilia realiza una prescripción entera de paridades. Se permiten tritos prefijados. -/
namespace CodexBEscribirTodosLosBits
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
open CodexBRamificacionDeUnaFecha (X compara conserva)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b c u v h g d N B m w : ℕ}
set_option maxHeartbeats 2150000

def Escribe (x d j : ℕ) (s : ℕ → ℕ) :=
  ∀ i<j, bits x (d+i)=s (d+i)

theorem alzada (a b h n : ℕ) : alza a b h n=X a (D b) (3^(h+2)) n := by
  unfold X alza D
  rw [pow_add,pow_add]
  ring

theorem misma (a b h : ℕ) :
    alza a b h u ≡ alza a b h v [MOD 2^(D b+j)] ↔ u ≡ v [MOD 2^j] := by
  rw [alzada,alzada]
  exact compara _ _ ((by decide : Nat.Coprime 2 3).pow_right _)

theorem texto (r : Escribe (alza a b h u) (D b) j s) :
    Escribe (alza a b h v) (D b) j s ↔ u ≡ v [MOD 2^j] := by
  rw [←misma a b h,←criterio]
  constructor
  · intro t
    have g : alza a b h u ≡ alza a b h v [MOD 2^D b] := by
      rw [alzada,alzada]
      exact (conserva ..).symm.trans (conserva ..)
    intro i l
    by_cases q : i<D b
    · exact criterio.mpr g i q
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt q)
    exact (r e (by omega)).trans (t e (by omega)).symm
  intro g i l
  exact (g (D b+i) (by omega)).symm.trans (r i l)

theorem alguno (e : ∀ i, s i<2) (a b h j : ℕ) :
    ∃ u<2^j, Escribe (alza a b h u) (D b) j s := by
  induction j with
  | zero => exact ⟨0,by decide,fun i g=>by omega⟩
  | succ j ih =>
    obtain ⟨u,w,p⟩ := ih
    rw [pow_succ]
    by_cases q : bits (alza a b h u) (D b+j)=s (D b+j)
    · exact ⟨u,by omega,fun i l=>(lt_or_eq_of_le (Nat.le_of_lt_succ l)).elim (p i)
        (fun t=>t.symm ▸ q)⟩
    have f : Escribe (alza a b h (u+2^j)) (D b) j s :=
      (texto p).mpr ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
        (by rw [Nat.add_sub_cancel_left]))
    refine ⟨u+2^j,by omega,fun i l=>?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with t|t
    · exact f i t
    subst i
    have := (cambia a b h u j).1
    have := e (D b+j)
    unfold bits at *
    omega

theorem solo_uno (e : ∀ i, s i<2) (a b h j : ℕ) :
    ∃ u<2^j, ∀ v, Escribe (alza a b h v) (D b) j s ↔ v%2^j=u := by
  obtain ⟨u,t,r⟩ := alguno e a b h j
  refine ⟨u,t,fun v=>?_⟩
  rw [texto r,Nat.ModEq,Nat.mod_eq_of_lt t,eq_comm]

end CodexBEscribirTodosLosBits
#print axioms CodexBEscribirTodosLosBits.alzada
#print axioms CodexBEscribirTodosLosBits.misma
#print axioms CodexBEscribirTodosLosBits.texto
#print axioms CodexBEscribirTodosLosBits.alguno
#print axioms CodexBEscribirTodosLosBits.solo_uno
