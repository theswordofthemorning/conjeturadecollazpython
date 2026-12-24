import CodexBAvocetasDiecinuevePosicionesPorPendiente

/- Codex B · R1150 · Avocetas. En cualquier conjunto de posiciones de la franja sólo una cantidad lineal en el plazo y en el rango de ternarios puede admitir algún encuentro de cualquier pareja. -/
namespace CodexBAvocetasContarLosBloques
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

def Posible (B Q m : ℕ) :=
  ∃ p q i a, p<q ∧ q≤3 ∧ i≤2*Q ∧ Ajuste B m p q (2^i*3^a) (2^Q*3^Q)

def claves (Q K : ℕ) := 4*4*(2*Q+1)*K*19

theorem cantidad (z : 0<K) (l : ∀m∈S, Rango B K m) (h : ∀m∈S, Posible B Q m) :
    S.card≤claves Q K := by
  unfold Posible at h
  choose! p q i a v using h
  let T := range 4 ×ˢ range 4 ×ˢ range (2*Q+1) ×ˢ range K ×ˢ range 19
  have b : S.card≤T.card := by
    apply card_le_card_of_injOn (fun m=>(p m,q m,i m,a m%K,m%19))
    · intro m u
      obtain ⟨r,f,c,_⟩ := v m u
      change (p m,q m,i m,a m%K,m%19)∈T
      simp only [T,mem_product,mem_range]
      exact ⟨by omega,by omega,by omega,Nat.mod_lt _ z,Nat.mod_lt _ (by decide)⟩
    intro m u n w e
    simp only [Prod.mk.injEq] at e
    obtain ⟨r,f,_,c⟩ := v m u
    have d := (v n w).2.2.2
    rw [←e.1,←e.2.1,←e.2.2.1] at d
    exact una (l m u) (l n w) r f (by positivity) c d e.2.2.2.1 e.2.2.2.2
  simpa only [T,claves,card_product,card_range,mul_assoc] using b

theorem excepciones (z : 0<K) (l : ∀m∈S, Rango B K m) :
    ∃ F : Finset ℕ, F⊆S ∧ F.card≤claves Q K ∧ ∀m∈S, m∉F → ¬Posible B Q m := by
  classical
  let F := S.filter (Posible B Q)
  have w : F⊆S := filter_subset ..
  exact ⟨F,w,cantidad z (fun _ u=>l _ (w u)) (fun _ u=>(mem_filter.mp u).2),
    fun _ u v e=>v (mem_filter.mpr ⟨u,e⟩)⟩

end CodexBAvocetasContarLosBloques
#print axioms CodexBAvocetasContarLosBloques.cantidad
#print axioms CodexBAvocetasContarLosBloques.excepciones
