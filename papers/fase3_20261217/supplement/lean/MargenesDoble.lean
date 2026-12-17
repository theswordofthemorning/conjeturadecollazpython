/- El centro libre empieza tras cuatro impares. Dos entropías
   más precisas permiten bajar a h=2^22. -/
import CaidaDoble
namespace MargenesDoble
set_option exponentiation.threshold 200000
set_option maxHeartbeats 1000000

theorem sube :
    2^10702*13201^13201*2799^2799 < 16000^16000 := by decide +kernel

theorem baja :
    2^194445*80441^80441*119559^119559 < 200000^200000 := by decide +kernel

theorem corte {h i k r l : Nat} (g : 4194304≤h) (f : i=39*h/100)
    (e : i+3+k=h) (u : 630928*(100*i+100+12*h)≤100000000*r)
    (b : 105400*r≤665*(100*i+312+12*h)+105400)
    (a : l=(80441*k+199999)/200000) :
    16<i ∧ 16<r ∧ 32*(i-16)≤39*(r-16)+7 ∧ 16000*(r-16)≤13201*(i-16) ∧
    80441*k≤200000*l ∧ 2*l≤k ∧
    600000+112000*(h+1)+158497*l<100000*k+100000*(89887*h/100000) := by
  omega

theorem cuenta {h i k H : Nat} (g : 4194304≤h) (f : i=39*h/100)
    (e : i+3+k=h) (u : 4194304*H≤23*h) :
    668875*(i-16)+972225*k>853900*h+1000000*(2*H+6) := by
  omega

theorem perdidas {h H W : Nat} (g : 4194304≤h) (u : 4194304*H≤23*h)
    (b : 25*W≤28*h+150) :
    94996*(89887*h/100000)+100000*(H+2)<85390*h ∧
    2*(89887*h/100000)+2<112*h/100+85390*h/100000 ∧
    94996*W+100000*(H+6)<85390*h+100000*(2101*h/10000-1) ∧
    2*H+6<2101*h/10000-1 ∧ W≤2*h := by
  omega

end MargenesDoble
#print axioms MargenesDoble.sube
#print axioms MargenesDoble.baja
#print axioms MargenesDoble.corte
#print axioms MargenesDoble.cuenta
#print axioms MargenesDoble.perdidas
