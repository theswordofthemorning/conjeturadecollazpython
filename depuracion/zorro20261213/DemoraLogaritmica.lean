/- Un plazo igual a la altura más cualquier constante fija falla
   para índices derechos arbitrariamente altos. -/
import ColaImparCodigo
import LevantarCola
namespace DemoraLogaritmica
open Salidas TerminalesHuella EntrarBloques InduccionImpares PrimerCodigo BloquesCodigo

def exponente (m : Nat) := 3+18*m
def indice (k : Nat) := (16*(8^k*17)-25)/81
def altura (k : Nat) := 3*k+1

variable {k p v m j u : Nat}

theorem franja (k : Nat) :
    2^(altura k)≤indice k ∧ indice k<2^(altura k+1) := by
  have a : 2^(altura k)=2*8^k := by
    unfold altura
    rw [Nat.pow_succ',Nat.pow_mul]
  have t : 0<8^k := Nat.pow_pos (by decide)
  unfold indice
  rw [Nat.pow_succ',a]
  omega

theorem datos (m : Nat) : ∃ v, Datos (indice (exponente m)) 1 v (8^(exponente m)*17) := by
  have e : 8^(exponente m)*17%81=37 := by
    unfold exponente
    rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.mul_mod (8^3),
      Nat.pow_mod (8^18),show 8^18%81=1 by decide +kernel,Nat.one_pow]
  have g : 0<8^(exponente m) := Nat.pow_pos (by decide)
  refine ⟨(4*(8^(exponente m)*17)-1)/3,?_⟩
  unfold Datos indice
  omega

theorem ganancia (g : 18≤k) : 8*(8^k*17)≤9^k*17 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [Nat.pow_add 8,Nat.pow_add 9,← Nat.mul_assoc 8,← Nat.mul_assoc 8]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide +kernel)
    (Nat.pow_le_pow_left (by decide) r))

theorem retraso (d : Datos p 1 v (8^k*17)) (g : 18≤k)
    (e : 9*(9^k*17)=32*(2^j*u)+1) : ¬BajaPropia (2*p+1) (altura k+5+j) := by
  rintro ⟨s,l,⟨i,f,b⟩,q,y⟩
  by_cases a : i<1+3*k
  · exact FechaElegida.inferior d (by decide) a ⟨s,l,⟨i,Nat.le_refl _,b⟩,q,y⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1+3*k≤i)
  rw [sumar,sumar 1,entrada d,
    (recorrer (by decide : 0<17) (rangos d).2.1 (inicial d)).1] at b
  have r : 9^k*17%3=0 := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.pow_succ',Nat.mul_assoc]; omega
  unfold altura at f
  have := ColaImparCodigo.extremo e r (by omega) b
  have := ganancia g
  have := (rangos d).2.1
  exact Nat.not_lt_of_ge (marca q (by omega)) y

theorem escala (j : Nat) :
    ∃ h p, 54*2^j≤h ∧ h<2^(j+10) ∧ 2^h≤p ∧ p<2^(h+1) ∧
      Elegido (2*p+1) ∧ ¬BajaPropia (2*p+1) (h+8+j) := by
  obtain ⟨m,u,y,z,e⟩ := LevantarCola.ajustar j
  have a : 0<2^j := Nat.two_pow_pos _
  have c : 18≤exponente m := by unfold exponente; omega
  obtain ⟨v,d⟩ := datos m
  obtain ⟨b,t⟩ := franja (exponente m)
  refine ⟨altura (exponente m),indice (exponente m),?_,?_,b,t,elegido d,?_⟩
  · unfold altura exponente; omega
  · unfold altura exponente; rw [Nat.pow_add]; omega
  rw [show altura (exponente m)+8+j=altura (exponente m)+5+(j+3) by omega]
  exact retraso d c e

theorem logaritmo (M : Nat) : ∃ h p, M≤h ∧ 2^h≤p ∧ p<2^(h+1) ∧
    Elegido (2*p+1) ∧ ¬BajaPropia (2*p+1) (h+h.log2-1) := by
  obtain ⟨h,p,a,b,c,d,e,z⟩ := escala M
  have u : M<2^M := Nat.lt_two_pow_self
  have y := (Nat.log2_lt (show h≠0 by omega)).mpr b
  refine ⟨h,p,by omega,c,d,e,?_⟩
  rintro ⟨s,l,⟨i,f,w⟩,q,t⟩
  exact z ⟨s,l,⟨i,by omega,w⟩,q,t⟩

theorem sinMargen (M C : Nat) : ∃ h p, M≤h ∧ 2^h≤p ∧ p<2^(h+1) ∧
    Elegido (2*p+1) ∧ ¬BajaPropia (2*p+1) (h+C) := by
  obtain ⟨h,p,a,_,c,d,e,z⟩ := escala (M+C)
  have u : M+C<2^(M+C) := Nat.lt_two_pow_self
  refine ⟨h,p,by omega,c,d,e,?_⟩
  rintro ⟨s,l,⟨i,f,w⟩,q,t⟩
  exact z ⟨s,l,⟨i,by omega,w⟩,q,t⟩

end DemoraLogaritmica
#print axioms DemoraLogaritmica.franja
#print axioms DemoraLogaritmica.datos
#print axioms DemoraLogaritmica.ganancia
#print axioms DemoraLogaritmica.retraso
#print axioms DemoraLogaritmica.escala
#print axioms DemoraLogaritmica.logaritmo
#print axioms DemoraLogaritmica.sinMargen
