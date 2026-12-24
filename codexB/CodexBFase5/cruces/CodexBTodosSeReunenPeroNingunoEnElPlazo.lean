import CodexBLasVentanasCompletasDeUnaProgresion

/- Codex B · R594. Sin hipótesis sobre Collatz, en cada clase hay V y ventanas inferiores íntegramente de esa clase cuyos dos relojes exceden cualquier presupuesto conjunto prefijado en al menos un lado. -/
namespace CodexBTodosSeReunenPeroNingunoEnElPlazo
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBElMenorYLasDosCabeceras (llegada avanza paso_uno duplica)
open CodexBIdentidad (shortcut)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas)
open CodexBElMargenQueSeMantieneAlDuplicar (Cerca)
open CodexBTodaEntradaAUnaEsUnaUveReal (genuina)
open CodexBUnaUveSinVecinosDeSuClaseEnNingunaEscala (Viva)
open CodexBElSaldoDeImparesAlLlegarAUno (altura valor saldo traza cruce)
open CodexBUnaMarcaQueBajaAlDuplicar (marca dos impar reloj duplica_marca)
open CodexBUnTritoEsUnCaminoReal (vert retorna recorre)
open CodexBLosTresAumentosDeLaMarca (compara grande positivo aumenta peso_real)
open CodexBRecordsDeLaClaseDeUno (Unidad Record lejos natural paridad)
open CodexBUnRecordDaUnaUve (uve techo)
open CodexBUnaFranjaEnteraBajoCadaEscalaDelRecord (Franja estricta)
open CodexBNingunPlazoBastaParaEsasFusiones (Limite arbitrarias sincrona)
open CodexBLaProgresionNoPuedeAcompanarAlRecord (pendientes)
open CodexBLaObstruccionAlcanzaCualquierRadioFijo (borde centro)
open CodexBUnCilindroSinCrucesCortos (bloqueo)
open CodexBElMismoResiduoContraTodosLosVecinos (Desierto impide)
open CodexBElMargenQueSeMantieneAlDuplicar (Radio central)
open CodexBElPrefijoQueAdmiteMultiplosDeTres (Sala)
open CodexBLasVentanasCompletasDeUnaProgresion (Comparten eleva)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem libre (l : 0<a) (v : 2≤W) (R D N : ℕ) :
    ∃ y>N, Viva y ∧ Comparten a W R y ∧ Desierto W R D y := by
  obtain ⟨B,u⟩ := CodexBCadaClaseAcotaSusPropiosPuntosPeriodicos.cota a
  obtain ⟨y,t,b,_,g⟩ := arbitrarias (13*(3^W*(R+1)))
  obtain ⟨m,h,q⟩ := eleva l (by positivity : 0<2^D) y W R (2^D*y+B+N)
  let z := y+2^D*m*3^W
  have s : m≤z :=
    ((Nat.le_mul_of_pos_left _ (by positivity : 0<2^D)).trans
      (Nat.le_mul_of_pos_right _ (by positivity : 0<3^W))).trans (Nat.le_add_left _ _)
  have f : Identicos a z := q 0 (by omega) z (by rw [pow_zero,Nat.div_one];unfold Cerca;omega)
  have r := u z (by omega) f
  have c : DosRamas z := by
    have p : 9∣2^D*m*3^W := dvd_mul_of_dvd_right (pow_dvd_pow 3 v) _
    obtain ⟨i,e⟩ := p
    have k := b.1
    unfold z DosRamas
    unfold DosRamas at k
    rw [e,Nat.add_mul_mod_self_left]
    exact k
  exact ⟨z,by omega,⟨c,r,fun _ i _ _=>(CodexBTodasLasPrimerasUvesDeUnaSubfamilia.dos
    i c).mpr r⟩,q,impide g v t.le (by omega : 2^D*y<m)⟩

theorem nueve (R D N : ℕ) :
    ∃ y>N, Viva y ∧ LlegaA1 y ∧
      ∀ x, Cerca R (y/9) x →
        LlegaA1 x ∧ Identicos x y ∧ ∀ d≤D, ∀ k≤D, iterar d x≠iterar k y := by
  obtain ⟨y,u,v,t,g⟩ := libre (by decide : 0<1) (by decide : 2≤2) R D N
  have h := t 0 (by decide) y (by rw [pow_zero,Nat.div_one];unfold Cerca;omega)
  refine ⟨y,u,v,(llega_a_1_iff _).mpr (identicos_symm h),fun x r=>?_⟩
  have e := identicos_symm (t 2 le_rfl x r)
  exact ⟨(llega_a_1_iff _).mpr e,identicos_trans e h,g 2 (by decide) le_rfl x r (by omega)⟩

end CodexBTodosSeReunenPeroNingunoEnElPlazo
#print axioms CodexBTodosSeReunenPeroNingunoEnElPlazo.libre
#print axioms CodexBTodosSeReunenPeroNingunoEnElPlazo.nueve
