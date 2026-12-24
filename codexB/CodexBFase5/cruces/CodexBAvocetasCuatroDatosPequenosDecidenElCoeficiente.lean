import CodexBAvocetasLeerLosExponentesBitABit

/- Codex B · R1657 · Avocetas. Dos lecturas con sesenta y cuatro cifras binarias de exponente y cincuenta cifras decimales de escala bastan en las parejas del mapa. -/
namespace CodexBAvocetasCuatroDatosPequenosDecidenElCoeficiente
open CodexBAvocetasDosFraccionesConsecutivas (Par)
open CodexBAvocetasLosDosBordesEnUnaSolaLectura (cociente division exacto exacto_sup)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde)
open CodexBAvocetasElBordeReducidoDeLasDosPreguntas (reducido)
open CodexBAvocetasLaTasaQueImponeElTamanoDelOrigen (cuota divisor tramo)
open CodexBAvocetasElBordeQueAprovechaLaFaltaDeCiclosCortos (borde_nuevo)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasUnIntervaloParaUnaRazonDePotenciasEnormes (Encierra paso sube doble)
open CodexBAvocetasLeerLosExponentesBitABit (caja encierra lee)

def escala := 10^50

def prueba (x y a b q : ℕ) :=
  let I := caja escala x y 64 a b
  decide (a<2^64 ∧ b<2^64 ∧ escala<I.1 ∧ (q+1)*escala≤q*I.1 ∧ (q-1)*I.2<q*escala)

theorem lectura (g : 0<y) (h : prueba x y a b q=true) :
    y^b<x^a ∧ cociente (x^a) (y^b)=q := by
  unfold prueba at h
  obtain ⟨l,t,e,u,v⟩ := of_decide_eq_true h
  have s : 0<escala := by decide
  exact lee (encierra s g l t x) s (by positivity) e u v

theorem pareja (p : 0<a) (g : 0<b) (e : a*s=b*r+1)
    (l : prueba 2 3 a r q=true) (u : prueba 3 2 s b t=true)
    (v : a≤H) (w : b≤H) (z : H<a+b) :
    tope H=q ∧ techo H=t := by
  have f := lectura (by decide) l
  have c := lectura (by decide) u
  have h : Par a r b s := ⟨p,g,e,f.1,c.1⟩
  exact ⟨(exacto h v z).trans f.2,(exacto_sup h w z).trans c.2⟩

theorem pequeno : tope 108=87 ∧ techo 108=479 :=
  pareja (by decide : 0<65) (by decide : 0<84) (by decide : 65*53=84*41+1)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)

end CodexBAvocetasCuatroDatosPequenosDecidenElCoeficiente
#print axioms CodexBAvocetasCuatroDatosPequenosDecidenElCoeficiente.lectura
#print axioms CodexBAvocetasCuatroDatosPequenosDecidenElCoeficiente.pareja
#print axioms CodexBAvocetasCuatroDatosPequenosDecidenElCoeficiente.pequeno
