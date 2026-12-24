import CodexBAvocetasCuatroPasosParaLaParejaAlta

/- Codex B · R1195 · Avocetas. Para cada anchura potencia de dos, todo piso grande tiene un bloque completo de esa anchura que ya pasa a cuatro pasos del corte. -/
namespace CodexBAvocetasUnBloqueAlineadoEnCadaAltura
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
open CodexBAvocetasCuatroPasosParaLaParejaAlta (racha)

def Lleno (P : ℕ → Prop) (r k : ℕ) := ∃u<2^r, ∀j<2^k, P (u*2^k+j)

theorem desplaza (e : i+2*B<D) (h : 0<B) :
    ∃u, 0<u ∧ i≤u*B ∧ u*B+B≤ i+2*B ∧ u*B+B<D := by
  refine ⟨i/B+1,Nat.succ_pos _,?_⟩
  have l := Nat.mod_add_div i B
  have s := Nat.mod_lt i h
  rw [add_mul,one_mul,mul_comm (i/B) B]
  omega

theorem acota (h : u*2^k<2^(r+k)) : u<2^r := by
  rw [pow_add] at h
  exact Nat.lt_of_mul_lt_mul_right h

theorem dentro (h : u<2^r) (v : j<2^k) : u*2^k+j<2^(r+k) := by
  rw [pow_add]
  have s := Nat.mul_le_mul_right (2^k) h
  rw [Nat.succ_mul] at s
  omega

theorem alineado (k : ℕ) : ∃H, ∀d≥H, ∃r, d=r+k ∧
    Lleno (fun i=>0< i ∧ i<2^d ∧ Alta d i (d+4)) r k := by
  obtain ⟨H,t⟩ := racha (2*2^k)
  refine ⟨H+k,fun d h=>?_⟩
  obtain ⟨i,l,b,f⟩ := t d (by omega)
  obtain ⟨u,_,m,n,s⟩ := desplaza b (by positivity)
  have w : d=d-k+k := by omega
  refine ⟨d-k,w,u,acota (k:=k) ?_,fun j v=>⟨by omega,by omega,?_⟩⟩
  · rw [←w]
    omega
  have a := f (u*2^k+j-i) (by omega)
  rwa [Nat.add_sub_of_le (by omega : i≤u*2^k+j)] at a

end CodexBAvocetasUnBloqueAlineadoEnCadaAltura
#print axioms CodexBAvocetasUnBloqueAlineadoEnCadaAltura.desplaza
#print axioms CodexBAvocetasUnBloqueAlineadoEnCadaAltura.acota
#print axioms CodexBAvocetasUnBloqueAlineadoEnCadaAltura.dentro
#print axioms CodexBAvocetasUnBloqueAlineadoEnCadaAltura.alineado
