/- Comparaciones exactas para los márgenes de la construcción.
   El paso de potencias enteras a entropía se explica en la nota. -/
import MarcaAscendente
namespace MargenesMarca

set_option exponentiation.threshold 20000

theorem pendiente : 3^6309<2^10000 ∧ 2^1000<3^631 ∧ 3^5<2^8 ∧ 3^1000<2^1591 := by
  decide +kernel

theorem entropiaSuperior :
    10000^10000 < 2^9500*6309^6309*3691^3691 := by
  decide +kernel

theorem entropiaInferior :
    2^6507*833^8330*167^1670 < 1000^10000 ∧
    2^9709*2^4000*3^6000 < 5^10000 := by
  decide +kernel

theorem mayorante :
    19^10000*7^6309 < 2^9500*7^10000*12^6309 ∧
    5^3 < 2*4^3 ∧ 6*4*25=24*5*5 ∧ 96*2^12<3^12 := by
  decide +kernel

theorem margenes :
    33*631<25*833 ∧ 3*6507+5*9709=8*8500+66 ∧
    495*4+1591<893*4 ∧ 893*950<850*1000 ∧
    2*893<1120+850 ∧ 1120*950<1000*(850+215) := by
  decide +kernel

theorem desde {h : Nat} (u : 131072≤h) :
    66*2400*h>80000*(h+2400*50) ∧ 893*4*h>(495*4+1591)*h+4000*10 ∧
    850*1000*7200*h>893*950*7200*h+1000000*(h+7200*5) ∧
    7200*h>1000*(h+7200*15) ∧ 215*7200*h>1000*(2*h+7200*12) := by
  omega

end MargenesMarca
#print axioms MargenesMarca.pendiente
#print axioms MargenesMarca.entropiaSuperior
#print axioms MargenesMarca.entropiaInferior
#print axioms MargenesMarca.mayorante
#print axioms MargenesMarca.margenes
#print axioms MargenesMarca.desde
