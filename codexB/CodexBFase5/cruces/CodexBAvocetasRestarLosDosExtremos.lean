import CodexBAvocetasElIntervaloAntesDeLaMediante

/- Codex B · R1412 · Avocetas. Cada exponente admisible es una diferencia entera de múltiplos de los dos extremos. -/
namespace CodexBAvocetasRestarLosDosExtremos
open CodexBAvocetasElCocienteDeUnaDiferencia (Razon)
open CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos (Superior)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope valida crece)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo valida_sup crece_sup)
open CodexBAvocetasUnMaximoSinEmpates (unidad)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasDosFraccionesConsecutivas (Par inicio paso)
open CodexBAvocetasElIntervaloAntesDeLaMediante (lado_menor lado_mayor entre)

theorem resta_izq (h : Par a r b s) (l : m<a+b) (g : 3^v<2^m) :
    ∃A B, m+b*B=a*(A+1) ∧ v+s*B=r*(A+1) := by
  have f := lado_menor h g
  have t : a*v≤r*m := le_of_not_gt fun u=>l.not_ge (entre h f u)
  obtain ⟨A,p⟩ := Nat.exists_eq_add_of_le (show b*v+1≤s*m from f)
  obtain ⟨B,q⟩ := Nat.exists_eq_add_of_le t
  have w : s*m=b*v+(A+1) := by omega
  have c := congrArg (a*·) w
  have e := congrArg (b*·) q
  have u := congrArg (r*·) w
  have z := congrArg (s*·) q
  rw [←mul_assoc a s,h.unidad,add_mul,one_mul,mul_add] at c
  rw [←mul_assoc b r,mul_add,mul_left_comm b a] at e
  rw [mul_add,←mul_assoc r b,mul_comm r b] at u
  rw [mul_left_comm s r,mul_add,←mul_assoc s a,mul_comm s a,h.unidad,add_mul,one_mul] at z
  exact ⟨A,B,by omega,by omega⟩

theorem resta_der (h : Par a r b s) (l : m<a+b) (g : 2^m<3^v) :
    ∃A B, m+a*B=b*(A+1) ∧ v+r*B=s*(A+1) := by
  have f := lado_mayor h g
  have t : s*m≤b*v := le_of_not_gt fun u=>l.not_ge (entre h u f)
  obtain ⟨A,p⟩ := Nat.exists_eq_add_of_le (show r*m+1≤a*v from f)
  obtain ⟨B,q⟩ := Nat.exists_eq_add_of_le t
  have w : a*v=r*m+(A+1) := by omega
  have c := congrArg (b*·) w
  have e := congrArg (a*·) q
  have u := congrArg (s*·) w
  have z := congrArg (r*·) q
  rw [mul_left_comm b a,mul_add,←mul_assoc b r] at c
  rw [mul_add,←mul_assoc a s,h.unidad,add_mul,one_mul] at e
  rw [←mul_assoc s a,mul_comm s a,h.unidad,add_mul,one_mul,mul_add,mul_left_comm s r] at u
  rw [←mul_assoc r b,mul_comm r b,mul_add] at z
  exact ⟨A,B,by omega,by omega⟩

end CodexBAvocetasRestarLosDosExtremos
#print axioms CodexBAvocetasRestarLosDosExtremos.resta_izq
#print axioms CodexBAvocetasRestarLosDosExtremos.resta_der
