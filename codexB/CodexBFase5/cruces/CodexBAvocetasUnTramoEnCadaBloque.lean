import CodexBAvocetasLaMitadDerechaDeLosBloques

/- Codex B · R1153 · Avocetas. La misma posición dentro de cada bloque recoge un tramo sin reuniones. Los tramos son disjuntos. -/
namespace CodexBAvocetasUnTramoEnCadaBloque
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

def Desierto (d L Q i : ℕ) :=
  0 < i ∧ i+L<2^d ∧ ∀j≤L, Separadas d (i+j) Q

def Paquetes (d s L Q : ℕ) :=
  ∃ b e, d=b+s ∧ L<e ∧ e≤2^b ∧ ∃ G : Finset ℕ, 2^s≤4*G.card ∧
    ∀m∈G, 2≤m ∧ m≤2^s ∧ Desierto d L Q (2^b*m-e)

theorem disjuntos (l : L<e) (v : e≤2^b) (p : 2≤m) (r : m<n) :
    2^b*m-e+L<2^b*n-e := by
  have h := Nat.le_mul_of_pos_right (2^b) (by omega : 0<m)
  have z : 2^b*(m+1)≤2^b*n := Nat.mul_le_mul_left _ r
  rw [Nat.mul_succ] at z
  omega

theorem indice (p : 2≤m) (r : m≤2^s) (l : L<e) (v : e≤2^b)
    (h : ∀j≤L, Separadas (b+s) (2^b*m-(e-j)) Q) :
    Desierto (b+s) L Q (2^b*m-e) := by
  have u := Nat.mul_le_mul_left (2^b) p
  have w := Nat.mul_le_mul_left (2^b) r
  rw [←pow_add] at w
  refine ⟨by omega,by omega,fun j z=>?_⟩
  rw [show 2^b*m-e+j=2^b*m-(e-j) by omega]
  exact h j z

theorem paquete (h : 8192*(Q+1)≤2^s) (l : L<e) (v : e≤2^b)
    (z : ∀j≤L, 2^Q≤2^b*escala b (e-j)) : Paquetes (b+s) s L Q := by
  obtain ⟨G,u,k⟩ := muchos b h
  refine ⟨b,e,rfl,l,v,G,u,fun m r=>?_⟩
  obtain ⟨p,f,o⟩ := k m r
  exact ⟨p,f,indice p f l v (fun j g=>o _ (by omega) (z j g))⟩

theorem impiden (g : Paquetes d s L Q) : Hueco d L Q := by
  obtain ⟨b,e,_,_,_,G,u,k⟩ := g
  have y : 0<2^s := by positivity
  obtain ⟨m,h⟩ := card_pos.mp (by omega : 0<G.card)
  obtain ⟨_,_,p,f,o⟩ := k m h
  exact ⟨_,p,f,fun _ r=>cero (o _ r)⟩

theorem acorta (g : Paquetes d s L Q) (l : q≤Q) : Paquetes d s L q := by
  obtain ⟨b,e,h,f,v,G,u,k⟩ := g
  refine ⟨b,e,h,f,v,G,u,fun m z=>?_⟩
  obtain ⟨p,w,i,r,o⟩ := k m z
  exact ⟨p,w,i,r,fun j a x y c d t=>o j a x y c d (CodexBAvocetasCopias.amplia t l)⟩

end CodexBAvocetasUnTramoEnCadaBloque
#print axioms CodexBAvocetasUnTramoEnCadaBloque.disjuntos
#print axioms CodexBAvocetasUnTramoEnCadaBloque.indice
#print axioms CodexBAvocetasUnTramoEnCadaBloque.paquete
#print axioms CodexBAvocetasUnTramoEnCadaBloque.impiden
#print axioms CodexBAvocetasUnTramoEnCadaBloque.acorta
