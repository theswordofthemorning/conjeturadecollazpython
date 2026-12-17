/- Comparaciones enteras para un único corte situado en 39h/100. -/
import CaidaMarcas
namespace MargenesCaida
set_option exponentiation.threshold 200000
set_option maxHeartbeats 1000000

theorem pendiente :
    3^971<2^1539 ∧ 2^1054<3^665 ∧
    630928*1539<971*1000000 ∧ 665*100000<63093*1054 ∧
    1000000*100000<630928*158497 := by decide +kernel

theorem costo :
    19^125000*7^78866 < 2^118745*7^125000*12^78866 := by decide +kernel

theorem sube :
    2^133774*165013^165013*34987^34987 < 200000^200000 := by decide +kernel

theorem baja :
    2^48611*2011^20110*2989^29890 < 5000^50000 := by decide +kernel

theorem corte {h i k r l : Nat} (g : 8388608≤h) (f : i=39*h/100)
    (e : i+3+k=h) (u : 630928*(100*i+100+12*h)≤100000000*r)
    (b : 10000000*r≤63093*(100*i+400+12*h)+10000000)
    (a : l=(2011*k+4999)/5000) :
    84<i ∧ 3*(i-84)≤4*(r-84) ∧ 200000*(r-84)≤165013*(i-84) ∧
    2011*k≤5000*l ∧ 2*l≤k ∧
    600000+112000*(h+1)+158497*l<100000*k+100000*(89887*h/100000) := by
  omega

theorem cuenta {h i k H : Nat} (g : 8388608≤h) (f : i=39*h/100)
    (e : i+3+k=h) (u : 8388608*H≤24*h) :
    10*(66887*(i-84)+97222*k)>853900*h+1000000*(2*H+4) := by
  omega

theorem perdidas {h H W : Nat} (g : 8388608≤h) (u : 8388608*H≤24*h)
    (b : 25*W≤28*h+150) :
    94996*(89887*h/100000)+100000*(H+2)<85390*h ∧
    2*(89887*h/100000)+2<112*h/100+85390*h/100000 ∧
    94996*W+100000*(H+6)<85390*h+100000*(2101*h/10000-1) ∧
    2*H+6<2101*h/10000-1 ∧ W≤2*h := by
  omega

end MargenesCaida
#print axioms MargenesCaida.pendiente
#print axioms MargenesCaida.costo
#print axioms MargenesCaida.sube
#print axioms MargenesCaida.baja
#print axioms MargenesCaida.corte
#print axioms MargenesCaida.cuenta
#print axioms MargenesCaida.perdidas
