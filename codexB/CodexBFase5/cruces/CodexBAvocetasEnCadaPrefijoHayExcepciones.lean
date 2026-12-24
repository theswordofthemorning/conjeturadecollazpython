import CodexBAvocetasUnBloqueAlineadoEnCadaAltura

/- Codex B · R1196 · Avocetas. Si Collatz falla, en todo prefijo binario fijo hay tramos arbitrarios de separaciones definitivas entre las ramas altas, en cada altura grande. -/
namespace CodexBAvocetasEnCadaPrefijoHayExcepciones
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

def Juntas (d i : ℕ) := Identicos (i+2^d*2) (i+2^d*3)

def Hueco (p b k L : ℕ) := ∃j, 0<j ∧ j+L<2^k ∧
    ∀i≤L, ¬Identicos (j+i+p*2^k) (j+i+b*2^k)

theorem separa (h : ¬Collatz) (v : p<b) (L : ℕ) :
    ∃H, ∀k≥H, Hueco p b k L := by
  obtain ⟨H,a⟩ := falla h (by decide : 0<1)
    (by simp : (insert p (insert b (∅ : Finset ℕ))).Nonempty) 0 L
  refine ⟨H,fun k g=>?_⟩
  obtain ⟨j,s,t,f⟩ := a k g
  refine ⟨j,s,t,fun i e u=>f i e (.par v.ne (by simp) (by simp) ?_ .vacia)⟩
  simpa only [forma] using u

theorem uniforme {P : ℕ → ℕ → Prop} (f : ∀x, ∃H, ∀k≥H, P x k) (n : ℕ) :
    ∃H, ∀k≥H, ∀x≤n, P x k := by
  induction n with
  | zero =>
    obtain ⟨H,g⟩ := f 0
    exact ⟨H,fun k h x v=>by rw [show x=0 by omega];exact g k h⟩
  | succ n ih =>
    obtain ⟨H,g⟩ := f (n+1)
    obtain ⟨J,t⟩ := ih
    refine ⟨H+J,fun k h x v=>?_⟩
    rcases Nat.eq_or_lt_of_le v with rfl|w
    · exact g k (by omega)
    exact t k (by omega) x (by omega)

theorem falla_prefijo (h : ¬Collatz) (r u L : ℕ) :
    ∃H, ∀k≥H, ∃j, 0<j ∧ j+L<2^k ∧ ∀i≤L, ¬Juntas (r+k) (u*2^k+(j+i)) := by
  have v : u+2^r*2<u+2^r*3 := by
    have : 0<2^r := by positivity
    omega
  obtain ⟨H,a⟩ := separa h v L
  refine ⟨H,fun k g=>?_⟩
  obtain ⟨j,p,b,t⟩ := a k g
  refine ⟨j,p,b,fun i e=>?_⟩
  unfold Juntas
  rw [pow_add,show u*2^k+(j+i)+2^r*2^k*2=j+i+(u+2^r*2)*2^k by ring,
    show u*2^k+(j+i)+2^r*2^k*3=j+i+(u+2^r*3)*2^k by ring]
  exact t i e

theorem acotado (h : ¬Collatz) (B L : ℕ) :
    ∃H, ∀d≥H, ∀r≤B, ∀k, d=r+k → ∀u<2^r,
      ∃j, 0<j ∧ j+L<2^k ∧ ∀i≤L, ¬Juntas d (u*2^k+(j+i)) := by
  obtain ⟨H,g⟩ := uniforme (fun r=>uniforme (fun u=>falla_prefijo h r u L) (2^r)) B
  refine ⟨H+B,fun d t r s k e u b=>?_⟩
  subst d
  exact g k (by omega) r s u b.le

end CodexBAvocetasEnCadaPrefijoHayExcepciones
#print axioms CodexBAvocetasEnCadaPrefijoHayExcepciones.separa
#print axioms CodexBAvocetasEnCadaPrefijoHayExcepciones.uniforme
#print axioms CodexBAvocetasEnCadaPrefijoHayExcepciones.falla_prefijo
#print axioms CodexBAvocetasEnCadaPrefijoHayExcepciones.acotado
