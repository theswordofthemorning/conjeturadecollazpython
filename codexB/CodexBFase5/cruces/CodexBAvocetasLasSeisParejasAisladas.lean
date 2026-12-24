import CodexBAvocetasContarLosBloques

/- Codex B · R1151 · Avocetas. Cada posición que queda fuera del recuento separa las seis parejas en todas sus columnas de peso suficiente. -/
namespace CodexBAvocetasLasSeisParejasAisladas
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

def Separadas (d i Q : ℕ) :=
  ∀ p q, p<q → q≤3 → ¬Cita Q (numero 0 1 d i p) (numero 0 1 d i q)

theorem cero (g : Separadas d i Q) : Aislada d i Q := fun p h l=>g 0 p h l

theorem inicio (h : 0<m) (u : e≤2^b) (p s : ℕ) :
    numero 0 1 (b+s) (2^b*m-e) p+e=2^b*(2^s*p+m) := by
  have g := u.trans (Nat.le_mul_of_pos_right _ h)
  simp only [numero,CodexBTodasLasClasesEnCadaLinea.linea,one_mul,zero_add,pow_add]
  rw [add_assoc,Nat.sub_add_cancel g]
  ring

theorem bloque (h : 0<m) (l : ¬Posible (2^s) Q m) (u : e≤2^b)
    (z : 2^Q≤2^b*escala b e) : Separadas (b+s) (2^b*m-e) Q := by
  intro p q r v f
  obtain ⟨i,c,j,d,g⟩ := f
  obtain ⟨a,k,x,_,y⟩ := causa c d g
    (reloj u (inicio h u p s) z c) (reloj u (inicio h u q s) z d)
  exact l ⟨p,q,a,x,r,v,k,y⟩

theorem comunes (b Q : ℕ) (z : 0<K) (h : ∀m∈S, Rango (2^s) K m) :
    ∃ F : Finset ℕ, F⊆S ∧ F.card≤claves Q K ∧
      ∀m∈S, m∉F → ∀e≤2^b, 2^Q≤2^b*escala b e →
        Separadas (b+s) (2^b*m-e) Q := by
  obtain ⟨F,c,d,a⟩ := excepciones (Q:=Q) z h
  refine ⟨F,c,d,fun m l r _ u v=>?_⟩
  have f := (h m l).2.1
  exact bloque (by omega) (a m l r) u v

end CodexBAvocetasLasSeisParejasAisladas
#print axioms CodexBAvocetasLasSeisParejasAisladas.cero
#print axioms CodexBAvocetasLasSeisParejasAisladas.inicio
#print axioms CodexBAvocetasLasSeisParejasAisladas.bloque
#print axioms CodexBAvocetasLasSeisParejasAisladas.comunes
