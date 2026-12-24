import CodexBAvocetasLaLecturaDeLasColumnas

/- Codex B · R1199 · Avocetas. El conjunto de estados alcanzables avanza por el último bit. El de estados seguros avanza por el primero. -/
namespace CodexBAvocetasDosConjuntosDeEstados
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

def entrada (t : ℕ) : Set (Fin N) :=
  {x | ∃i<2^t, lee A₀ A₀.inicio t i=x}

def salida (t : ℕ) : Set (Fin N) :=
  {x | ∀j<2^t, A₀.acepta (lee A₀ x t j)=true}

theorem llega (x : Fin N) (t : ℕ) :
    x∈entrada A₀ (t+1) ↔ ∃y∈entrada A₀ t, ∃b<2, A₀.paso y b=x := by
  constructor
  · rintro ⟨i,v,rfl⟩
    rw [pow_succ] at v
    refine ⟨_,⟨i/2,by omega,rfl⟩,i%2,by omega,?_⟩
    simp only [lee]
  rintro ⟨y,⟨i,l,rfl⟩,b,h,rfl⟩
  exact ⟨i*2+b,by rw [pow_succ];omega,ultimo A₀ _ h t i⟩

theorem segura (x : Fin N) (t : ℕ) :
    x∈salida A₀ (t+1) ↔ ∀b<2, A₀.paso x b∈salida A₀ t := by
  constructor
  · intro v b l i h
    have c := dentro (r:=1) (u:=b) (by simpa using l) h
    rw [add_comm 1 t] at c
    rw [←primero A₀ x l h]
    exact v _ c
  intro v i h
  rw [pow_succ,mul_comm] at h
  have p : 0<2^t := by positivity
  have c : i/2^t<2 := (Nat.div_lt_iff_lt_mul p).mpr h
  have m := Nat.mod_lt i p
  have a := primero A₀ x c m
  rw [mul_comm (i/2^t),Nat.div_add_mod] at a
  rw [a]
  exact v _ c _ m

theorem completo (r k : ℕ) :
    Lleno (Pasa A₀ (r+k)) r k ↔ ∃x∈entrada A₀ r, x∈salida A₀ k := by
  constructor
  · rintro ⟨u,v,f⟩
    refine ⟨_,⟨u,v,rfl⟩,fun j h=>?_⟩
    rw [←junta A₀ _ r u h]
    exact f j h
  rintro ⟨x,⟨u,v,rfl⟩,a⟩
  exact ⟨u,v,fun j h=>by unfold Pasa;rw [junta A₀ _ r u h];exact a j h⟩

end CodexBAvocetasDosConjuntosDeEstados
#print axioms CodexBAvocetasDosConjuntosDeEstados.llega
#print axioms CodexBAvocetasDosConjuntosDeEstados.segura
#print axioms CodexBAvocetasDosConjuntosDeEstados.completo
