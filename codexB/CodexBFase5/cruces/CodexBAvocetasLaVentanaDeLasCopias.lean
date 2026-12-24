import CodexBAvocetasElAhorroDelPrimerImpar

/- Codex B · R1216 · Avocetas. Toda copia resistente de una firma positiva se encuentra en las w posiciones anteriores a un centro computable que incluye el extremo derecho. -/
namespace CodexBAvocetasLaVentanaDeLasCopias
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista primera_impar testigo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElMayorSaltoEnCadaPeso (avanza salto cargo tramo antes)
open CodexBAvocetasDoceCargosConsecutivos (bloque suma doce)
open CodexBAvocetasUnaUnidadPorPasoImpar (total)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad minimo maximo cero)
open CodexBAvocetasElAhorroDelPrimerImpar (bajo ahorro mas_de_medio afina)

def centro (d w y : ℕ) := (2^d*y)/3^w

theorem valor (f : Firma d i w y) : 2^d*y=3^w*i+extra d i := by
  have h := identidad d i
  rwa [f.valor,f.cuenta] at h

theorem indice (f : Firma d i w y) : centro d w y=i+extra d i/3^w := by
  rw [centro,valor f,Nat.mul_add_div (by positivity)]

theorem cerca (f : Firma d i w y) (v : Resiste d i) (p : 0<w) :
    i≤centro d w y ∧ centro d w y< i+w := by
  rw [indice f]
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (afina f v p).1 i⟩

theorem menor (f : Firma d i w y) (g : Firma d j w y) (v : Resiste d i) (p : 0<w) :
    j< i+w := by
  have h := (cerca f v p).2
  rw [indice g] at h
  exact (Nat.le_add_right _ _).trans_lt h

theorem corta (f : Firma d i w y) (g : Firma d j w y) (v : Resiste d i)
    (t : i%2=1) (p : 2≤w) : j+1< i+w := by
  have b := ahorro f v t (by omega)
  have c := mas_de_medio g p
  have h := (valor f).symm.trans (valor g)
  have r : 3^w*(j+1)<3^w*(i+w) := by
    rw [mul_add,mul_one,mul_add,mul_comm (3^w) w]
    omega
  exact Nat.lt_of_mul_lt_mul_left r

theorem dificil (h : Dificil d w y) (f : Firma d i w y) (g : Firma d j w y) :
    i=j ∨ (2≤w ∧ j+1< i+w ∧ i+1<j+w) := by
  have p := h.1
  by_cases l : 2≤w
  · exact Or.inr ⟨l,corta f g (h.2.2 i f) (primera_impar h.2.1 p f) l,
      corta g f (h.2.2 j g) (primera_impar h.2.1 p g) l⟩
  have a := menor f g (h.2.2 i f) p
  have b := menor g f (h.2.2 j g) p
  omega

end CodexBAvocetasLaVentanaDeLasCopias
#print axioms CodexBAvocetasLaVentanaDeLasCopias.valor
#print axioms CodexBAvocetasLaVentanaDeLasCopias.indice
#print axioms CodexBAvocetasLaVentanaDeLasCopias.cerca
#print axioms CodexBAvocetasLaVentanaDeLasCopias.menor
#print axioms CodexBAvocetasLaVentanaDeLasCopias.corta
#print axioms CodexBAvocetasLaVentanaDeLasCopias.dificil
