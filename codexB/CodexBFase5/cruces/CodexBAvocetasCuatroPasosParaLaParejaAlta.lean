import CodexBAvocetasLaPruebaFinitaDeLaLista

/- Codex B · R1194 · Avocetas. La salida a distancia uno con peso par reúne a las dos ramas altas en dos y cuatro pasos. Hay rachas de longitud arbitraria con ese plazo en todo piso suficientemente alto. -/
namespace CodexBAvocetasCuatroPasosParaLaParejaAlta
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

theorem cuatro (g : M%4=1) :
    iterar 2 (M-1+M*2)=iterar 4 (M-1+M*3) := by
  simp only [iterar]
  have uno : T (M-1+M*2)=6*(M/4)+1 := by unfold T; split <;> omega
  have dos : T (6*(M/4)+1)=9*(M/4)+2 := by unfold T; split <;> omega
  have tres' : T (M-1+M*3)=24*(M/4)+5 := by unfold T; split <;> omega
  have cuatro' : T (24*(M/4)+5)=36*(M/4)+8 := by unfold T; split <;> omega
  have cinco : T (36*(M/4)+8)=18*(M/4)+4 := by unfold T; split <;> omega
  rw [uno,dos,tres',cuatro',cinco]
  unfold T
  split <;> omega

theorem potencia (v : w%2=0) : 3^w%4=1 := by
  obtain ⟨b,rfl⟩ := Nat.dvd_of_mod_eq_zero v
  clear v
  induction b with
  | zero => decide
  | succ b ih =>
    rw [Nat.mul_succ,pow_add,Nat.mul_mod,ih]
    rfl

theorem alta (v : w%2=0) (f : Firma d i w (3^w-1)) : Alta d i (d+4) := by
  refine ⟨d+2,by omega,d+4,le_rfl,?_⟩
  rw [sumar,sumar d,baja f,baja f]
  exact cuatro (potencia v)

theorem semillas (L : ℕ) : ∃W H, 2≤W ∧ W%2=0 ∧ Semillas L W H := by
  obtain ⟨W,p,H,a,b⟩ := existen L
  rcases Nat.mod_two_eq_zero_or_one W with l|l
  · exact ⟨W,H,p,l,a⟩
  exact ⟨W+1,H,by omega,by omega,b⟩

theorem racha (L : ℕ) : ∃H, ∀d≥H, ∃i, 0< i ∧ i+L<2^d ∧ ∀j≤L, Alta d (i+j) (d+4) := by
  obtain ⟨W,H,p,v,a⟩ := semillas L
  refine ⟨H,fun d h=>?_⟩
  have z : 0<3^W := by positivity
  have b := tres (by omega : 1≤W)
  obtain ⟨i,u,t⟩ := todas (by omega) a h (3^W-1) (by omega) (by omega)
  exact ⟨i,u,(t L le_rfl).bajo,fun j l=>alta v (t j l)⟩

end CodexBAvocetasCuatroPasosParaLaParejaAlta
#print axioms CodexBAvocetasCuatroPasosParaLaParejaAlta.cuatro
#print axioms CodexBAvocetasCuatroPasosParaLaParejaAlta.potencia
#print axioms CodexBAvocetasCuatroPasosParaLaParejaAlta.alta
#print axioms CodexBAvocetasCuatroPasosParaLaParejaAlta.semillas
#print axioms CodexBAvocetasCuatroPasosParaLaParejaAlta.racha
