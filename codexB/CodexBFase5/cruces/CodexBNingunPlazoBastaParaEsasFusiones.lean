import CodexBUnaFranjaEnteraBajoCadaEscalaDelRecord

/- Codex B · R588. Hay V arbitrariamente grandes de la clase de uno que excluyen todas las fusiones equilibradas en franjas relativas simultáneas. -/
namespace CodexBNingunPlazoBastaParaEsasFusiones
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Limite (y : ℕ) := ∀ j, 1≤j → ∀ x, Franja y j x →
  ∀ d k, iterar d x = iterar k y → saldo d x-saldo k y<2*(j:ℤ)

theorem controla (t : Record n) (h : 1<n) : Limite (T n) := by
  intro j v x f d k e
  obtain ⟨u,z⟩ := cruce (uve t h).2.2.1 e
  rw [←z]
  exact estricta t h v f u

theorem arbitrarias (N : ℕ) :
    ∃ y>N, Viva y ∧ LlegaA1 y ∧ Limite y := by
  obtain ⟨n,l,t⟩ := lejos (N+1)
  obtain ⟨a,v,g,_⟩ := uve t (by omega)
  exact ⟨_,by omega,v,g,controla t (by omega)⟩

theorem sincrona (t : Limite y) (v : 1≤j) (f : Franja y j x)
    (e : iterar d x = iterar d y) : peso d x<peso d y+j := by
  have b := t j v x f d d e
  unfold saldo at b
  omega

theorem nueve (N : ℕ) :
    ∃ y>N, Viva y ∧ LlegaA1 y ∧ ∀ x, 4*y≤39*x → 6*x≤y →
      ∀ d, iterar d x = iterar d y → peso d x≤peso d y+1 := by
  obtain ⟨y,l,v,g,t⟩ := arbitrarias N
  refine ⟨y,l,v,g,fun x a b d e=>?_⟩
  have r := sincrona t (by decide : 1≤2)
    (by unfold Franja;omega : Franja y 2 x) e
  omega

end CodexBNingunPlazoBastaParaEsasFusiones
#print axioms CodexBNingunPlazoBastaParaEsasFusiones.controla
#print axioms CodexBNingunPlazoBastaParaEsasFusiones.arbitrarias
#print axioms CodexBNingunPlazoBastaParaEsasFusiones.sincrona
#print axioms CodexBNingunPlazoBastaParaEsasFusiones.nueve
