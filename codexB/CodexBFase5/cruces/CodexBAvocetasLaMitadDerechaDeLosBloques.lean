import CodexBAvocetasLasSeisParejasAisladas

/- Codex B · R1152 · Avocetas. Como mínimo un cuarto de los bloques tiene las seis parejas separadas en toda columna de peso suficiente. -/
namespace CodexBAvocetasLaMitadDerechaDeLosBloques
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasReflejo (retro simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLasDosEscalasDelReflejo (escala cae pos suelo tope)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (extra adicion)
open CodexBAvocetasUnSextoDelFactor (seis)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H I J K L M N P Q R U V W X Y Z : ℕ}
open CodexBAvocetasCadaRelojConErrorDeUnaUnidad (Entre Reloj reloj)
open CodexBAvocetasLaRazonEnUnaEscalaComun (Razon causa)
open CodexBAvocetasLosLimitesDeCadaRazon (Rango Ajuste minimo maximo)
open CodexBAvocetasDiecinuevePosicionesPorPendiente (una)
open Finset
variable {S : Finset ℕ}
open CodexBAvocetasContarLosBloques (Posible claves cantidad excepciones)
open CodexBAvocetasLaMismaEscalaParaTodaLaRacha (Aislada falla)
open CodexBAvocetasUnTramoSinParejaParaElCero (Hueco impide retrocede)

open CodexBAvocetasLasSeisParejasAisladas (Separadas cero comunes)

theorem mitad (h : 16≤B) (v : m∈Ioc (B/2) B) : Rango B 3 m := by
  obtain ⟨p,q⟩ := mem_Ioc.mp v
  exact ⟨h,by omega,q,by omega⟩

theorem muchos (b : ℕ) (h : 8192*(Q+1)≤2^s) :
    ∃ G : Finset ℕ, 2^s≤4*G.card ∧ ∀m∈G, 2≤m ∧ m≤2^s ∧
      ∀e≤2^b, 2^Q≤2^b*escala b e → Separadas (b+s) (2^b*m-e) Q := by
  have l : ∀ {m}, m∈Ioc (2^s/2) (2^s:ℕ) → Rango (2^s) 3 m := fun z => mitad (B:=2^s) (by omega) z
  obtain ⟨F,u,v,k⟩ := comunes b Q (by decide : 0<3) (fun m=>l (m:=m))
  refine ⟨Ioc (2^s/2) (2^s) \ F,?_,fun m g=>?_⟩
  · rw [card_sdiff_of_subset u,Nat.card_Ioc]
    unfold claves at v
    omega
  obtain ⟨z,f⟩ := mem_sdiff.mp g
  exact ⟨(l z).2.1,(l z).2.2.1,k m z f⟩

theorem elige (Q : ℕ) : ∃s, 8192*(Q+1)≤2^s ∧ 2^s≤16384*(Q+1) := by
  let n := 8192*(Q+1)
  refine ⟨Nat.log 2 n+1,(Nat.lt_pow_succ_log_self (by decide) n).le,?_⟩
  have h : 2^Nat.log 2 n≤n := Nat.pow_log_le_self _ (by unfold n;omega)
  rw [pow_succ]
  unfold n at *
  omega

end CodexBAvocetasLaMitadDerechaDeLosBloques
#print axioms CodexBAvocetasLaMitadDerechaDeLosBloques.mitad
#print axioms CodexBAvocetasLaMitadDerechaDeLosBloques.muchos
#print axioms CodexBAvocetasLaMitadDerechaDeLosBloques.elige
