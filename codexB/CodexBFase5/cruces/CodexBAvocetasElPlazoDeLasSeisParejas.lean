import CodexBAvocetasLaCorreccionLogaritmica

/- Codex B · R1157 · Avocetas. Para cubrir todos los tramos con al menos una reunión se necesita un plazo mayor que el de R1145, con la corrección reducida a logaritmo en base dos de seis por el logaritmo de la altura más una constante. -/
namespace CodexBAvocetasElPlazoDeLasSeisParejas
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
open CodexBAvocetasLaMitadDerechaDeLosBloques (muchos elige)
open CodexBAvocetasUnaAlturaDeSemillas (Racha)
open CodexBAvocetasElegirLaFaseEnCadaAltura (Preparada prepara)
open CodexBAvocetasLosUnosDetrasDelHueco (lista)
open CodexBAvocetasUnTramoEnCadaBloque (Desierto Paquetes paquete impiden acorta)
open CodexBAvocetasUnCuartoDeLosBloques (varios)
open CodexBAvocetasElPolinomioFrenteAlExponencial (constante alto)
open CodexBAvocetasLaCorreccionLogaritmica (bits factor arriba temprano posterior)

def Alguna (d L Q : ℕ) :=
  ∀i, 0 < i → i+L<2^d → ∃j≤L, ¬Separadas d (i+j) Q

theorem debilita (g : tablero 0 1 L d Q=true) : Alguna d L Q := by
  intro i l v
  obtain ⟨j,c,k,u,r⟩ := (CodexBAvocetasDecision.exacto ..).mp g i l v
  exact ⟨j,c,fun z=>cero z (k+1) (by omega) (by omega) r.1⟩

theorem incompatible (h : Alguna d L Q) (g : Paquetes d s L Q) : False := by
  obtain ⟨b,e,_,_,_,G,u,k⟩ := g
  have y : 0<2^s := by positivity
  obtain ⟨m,r⟩ := card_pos.mp (by omega : 0<G.card)
  obtain ⟨_,_,p,f,o⟩ := k m r
  obtain ⟨j,l,v⟩ := h _ p f
  exact v (o j l)

theorem total (g : Racha H W (3^W-1) L) (b : 4*H+116≤d)
    (h : factor H d*2^Q≤6^d) : Paquetes d (bits d) L Q := by
  rcases le_total Q d with u|u
  · exact acorta (posterior g (by omega) le_rfl (temprano b)) u
  exact posterior g (by omega) u h

theorem exige (g : Racha H W (3^W-1) L) (b : 4*H+116≤d) (h : Alguna d L Q) :
    d<Q ∧ 6^d<3^H*6^(16+Nat.log 2 d)*2^Q ∧ 6^d<2^48*3^H*d^3*2^Q := by
  have a : 6^d<factor H d*2^Q :=
    lt_of_not_ge fun v=>incompatible h (total g b v)
  exact ⟨lt_of_not_ge fun v=>incompatible h (acorta (total g b (temprano b)) v),
    a,lt_of_lt_of_le a (Nat.mul_le_mul_right _ (arriba (by omega)))⟩

theorem uniforme (L : ℕ) : ∃ H, ∀ d Q, 4*H+116≤d →
    (3^H*6^(16+Nat.log 2 d)*2^Q≤6^d → Paquetes d (16+Nat.log 2 d) L Q) ∧
    (Alguna d L Q → d<Q ∧ 6^d<3^H*6^(16+Nat.log 2 d)*2^Q ∧ 6^d<2^48*3^H*d^3*2^Q) := by
  obtain ⟨W,H,c⟩ := prepara L
  have g := c.inicia H le_rfl
  exact ⟨H,fun _ _ v=>⟨total g v,exige g v⟩⟩

end CodexBAvocetasElPlazoDeLasSeisParejas
#print axioms CodexBAvocetasElPlazoDeLasSeisParejas.debilita
#print axioms CodexBAvocetasElPlazoDeLasSeisParejas.incompatible
#print axioms CodexBAvocetasElPlazoDeLasSeisParejas.total
#print axioms CodexBAvocetasElPlazoDeLasSeisParejas.exige
#print axioms CodexBAvocetasElPlazoDeLasSeisParejas.uniforme
