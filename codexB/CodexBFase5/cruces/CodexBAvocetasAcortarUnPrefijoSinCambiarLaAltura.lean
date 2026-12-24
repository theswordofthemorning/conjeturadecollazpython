import CodexBAvocetasUnPeriodoParaLaEntradaYLaSalida

/- Codex B · R1201 · Avocetas. Un bloque completo de anchura al menos 2^(4^N) obliga a otro de tamaño relativo al menos 2^(-4^N) en la misma palabra de respuestas. -/
namespace CodexBAvocetasAcortarUnPrefijoSinCambiarLaAltura
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasLaFirmaDelSufijo (Firma)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas todas existen)
open CodexBAvocetasQueParidadPermiteLaLlegada (tres)
open CodexBAvocetasTrasladarLaParejaAlta (Alta baja)
open CodexBAvocetasTransportarLosCuatroRelojes (traslada)
open CodexBAvocetasCopias (amplia)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasParejas (Empareja falla)
open CodexBAvocetasLaParteBajaDeUnSoloTablero (forma)
open CodexBAvocetasDecision (encuentro)
open CodexBAvocetasUnaParejaEnLugarDeDos (Superior reloj)
open IgualdadIdentitaria (Identicos Collatz)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnBloqueAlineadoEnCadaAltura (Lleno dentro alineado)
open CodexBAvocetasEnCadaPrefijoHayExcepciones (Juntas acotado)
open CodexBUnSoloColorQueSeProlongue (todos)
open CodexBAvocetasTrasladarLaParejaAlta (columna)
open CodexBAvocetasUnSoloPrefijoDeLongitudAcotada (Bloque ninguno)
open CodexBAvocetasLaLecturaDeLasColumnas (Lector lee Pasa ultimo junta primero)
variable (A₀ : Lector N)
open CodexBAvocetasDosConjuntosDeEstados (entrada salida llega segura completo)
open CodexBAvocetasUnPeriodoParaLaEntradaYLaSalida (periodo)

theorem acorta {x : Fin N} (t : 4^N≤k)
    (e : x∈entrada A₀ r) (s : x∈salida A₀ k) :
    ∃m≤4^N, ∃n, r+k=m+n ∧ x∈entrada A₀ m ∧ x∈salida A₀ n := by
  obtain ⟨a,c,p,b,f⟩ := periodo A₀
  induction r using Nat.strong_induction_on generalizing k with
  | h r ih =>
    by_cases v : r≤4^N
    · exact ⟨r,v,k,rfl,e,s⟩
    have l := (f (r-c) (by omega)).1
    rw [Nat.sub_add_cancel (by omega : c≤r)] at l
    have w := (f k (by omega)).2
    rw [l] at e
    rw [←w] at s
    obtain ⟨m,u,n,g,h,y⟩ := ih (r-c) (by omega) (k:=k+c) (by omega) e s
    exact ⟨m,u,n,by omega,h,y⟩

theorem ensancha (t : 4^N≤k) (h : Lleno (Pasa A₀ (r+k)) r k) :
    ∃m≤4^N, ∃n, r+k=m+n ∧ Lleno (Pasa A₀ (r+k)) m n := by
  obtain ⟨x,a,b⟩ := (completo A₀ r k).mp h
  obtain ⟨m,u,n,g,c,e⟩ := acorta A₀ t a b
  refine ⟨m,u,n,g,?_⟩
  rw [g]
  exact (completo A₀ m n).mpr ⟨x,c,e⟩

theorem obliga (h : Lleno (Pasa A₀ (r+4^N)) r (4^N)) {P : ℕ → Prop}
    (g : ∀i, 0< i → i<2^(r+4^N) → Pasa A₀ (r+4^N) i → P i) :
    Bloque P (r+4^N) (4^N) := by
  obtain ⟨m,b,n,e,u,l,f⟩ := ensancha A₀ le_rfl h
  exact ⟨m,b,n,e,u,l,fun j v w=>g _ w (by rw [e];exact dentro l v) (f j v)⟩

end CodexBAvocetasAcortarUnPrefijoSinCambiarLaAltura
#print axioms CodexBAvocetasAcortarUnPrefijoSinCambiarLaAltura.acorta
#print axioms CodexBAvocetasAcortarUnPrefijoSinCambiarLaAltura.ensancha
#print axioms CodexBAvocetasAcortarUnPrefijoSinCambiarLaAltura.obliga
