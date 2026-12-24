import CodexBAvocetasElFinalVistoDesdeElOtroExtremo

/- Codex B · R1106 · Avocetas. Dos términos principales distintos y múltiplos del mismo entero se separan por lo menos por ese entero. El reloj que termina antes del corte queda acotado por la distancia y el plazo. -/
namespace CodexBAvocetasElPrecioDeUnRelojAnterior
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasReflejo (menos retro vivo simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLevantarElReflejo (partir)
open CodexBAvocetasDosRazones (pocos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta
variable {a b c d e h i j k l m n p q r s t u v w x y z H W L M N P : ℕ}
open CodexBAvocetasLasDosEscalasDelReflejo (escala pos tope sube techo cae suelo mitad)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (ramas lista prefijo corte valor extra adicion)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
variable {A B D E F G J K Q R U V X : ℕ}

theorem separa (x : G∣U) (y : G∣V) (z : U≠V) (e : U+J=V+K) :
    G≤J+K := by
  rcases lt_or_gt_of_ne z with a|a
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt a) (Nat.dvd_sub y x)
    omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt a) (Nat.dvd_sub x y)
  omega

theorem grande (c : 2*J≤F) (l : x+J=F*(p+1)) (r : X+K=G*(N*(q+1)))
    (e : H*X=A*x+R) (u : q≤3) : A*F≤8*H*G*N := by
  have a : F≤F*(p+1) := Nat.le_mul_of_pos_right F (Nat.succ_pos p)
  have b : F≤2*x := by omega
  calc
    _ ≤ A*(2*x) := Nat.mul_le_mul_left _ b
    _ ≤ 2*(H*X) := by rw [e];nlinarith
    _ ≤ 2*(H*(G*(N*(q+1)))) := by gcongr;omega
    _ ≤ 2*(H*(G*(N*4))) := by gcongr;omega
    _ = _ := by ring

theorem gasto (b : G∣F) (l : x+J=F*(p+1)) (r : X+K=G*(N*(q+1)))
    (e : H*X=A*x+R)
    (f : Nat.Coprime H (A*F)) (u : p+1<H) :
    G≤A*J+(R+H*K) := by
  have h : H*(G*(N*(q+1)))≠A*F*(p+1) := by
    intro z
    have t := f.dvd_of_dvd_mul_left (show H∣A*F*(p+1) from ⟨_,z.symm⟩)
    exact u.not_ge (Nat.le_of_dvd (Nat.succ_pos p) t)
  apply separa (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right b _) _) h
  rw [←r,mul_assoc A F,←l]
  rw [mul_add,e]
  ring

end CodexBAvocetasElPrecioDeUnRelojAnterior
#print axioms CodexBAvocetasElPrecioDeUnRelojAnterior.separa
#print axioms CodexBAvocetasElPrecioDeUnRelojAnterior.grande
#print axioms CodexBAvocetasElPrecioDeUnRelojAnterior.gasto
