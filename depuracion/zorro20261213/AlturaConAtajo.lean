/- En una subfamilia con cola larga, el origen menor aporta a tiempo
   uno la hoja que permite descender en la red al índice mayor. -/
import DemoraLogaritmica
import FechaConAtajo
namespace AlturaConAtajo
open LevantarCola DemoraLogaritmica InduccionImpares PrimerCodigo

set_option exponentiation.threshold 512 in
theorem residuo (m : Nat) : indice (exponente (12+27*m))%27=12 := by
  have h : 8^(exponente (12+27*m))*17%2187=199 := by
    rw [show exponente (12+27*m)=219+486*m by unfold exponente; omega,
      Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.mul_mod (8^219),
      Nat.pow_mod (8^486),show 8^486%2187=1 by decide +kernel,Nat.one_pow]
  unfold indice
  omega

theorem elegir (j : Nat) : ∃ m u, 2^j≤m ∧ m<17*2^j ∧
    9*(9^(exponente (12+27*m))*17)=32*(2^(j+3)*u)+1 := by
  have a : (A*B^12)%16=1 := by decide +kernel
  have b : B^27%32=17 := by decide +kernel
  obtain ⟨m,u,h,g,q⟩ := ampliar a b (2^j) (j+4)
  rw [Nat.pow_add 2 j 4] at g
  refine ⟨m,u,h,by omega,?_⟩
  have w : 9*(9^(exponente (12+27*m))*17)=A*B^12*(B^27)^m := by
    unfold exponente A B
    rw [Nat.pow_add 9 3,Nat.pow_mul 9 18,Nat.pow_add (9^18),
      Nat.pow_mul (9^18) 27,show 9^4=9*9^3 by decide]
    ac_rfl
  rw [w,q,Nat.pow_succ 2 (j+3),← Nat.mul_assoc 16,Nat.mul_right_comm 16,Nat.mul_assoc 32]

theorem escala (j : Nat) : ∃ h p, 1458*2^j≤h ∧ h<2^(j+15) ∧
    2^h≤p ∧ p<2^(h+1) ∧ Elegido (2*p+1) ∧ (∀ H, Menor (2*p+1) (p+1) H ↔ 1≤H) ∧
    ¬BajaPropia (2*p+1) (h+8+j) := by
  obtain ⟨m,u,b,c,e⟩ := elegir j
  have g : 0<2^j := Nat.two_pow_pos _
  have k : 18≤exponente (12+27*m) := by unfold exponente; omega
  obtain ⟨v,d⟩ := datos (12+27*m)
  obtain ⟨w,t⟩ := franja (exponente (12+27*m))
  refine ⟨altura (exponente (12+27*m)),indice (exponente (12+27*m)),?_,?_,w,t,
    EntrarBloques.elegido d,AislamientoCero.exacto
      (AislamientoCero.alto d (by decide) (by omega)) (residuo m),?_⟩
  · unfold altura exponente; omega
  · unfold altura exponente; rw [Nat.pow_add]; omega
  rw [show altura (exponente (12+27*m))+8+j=altura (exponente (12+27*m))+5+(j+3) by omega]
  exact retraso d k e

theorem separacion (M : Nat) : ∃ h p, M≤h ∧ 2^h≤p ∧ p<2^(h+1) ∧
    Elegido (2*p+1) ∧ (∀ H, Menor (2*p+1) (p+1) H ↔ 1≤H) ∧
    ¬BajaPropia (2*p+1) (h+h.log2-6) := by
  obtain ⟨h,p,a,b,c,d,e,r,z⟩ := escala M
  have u : M<2^M := Nat.lt_two_pow_self
  have y := (Nat.log2_lt (show h≠0 by omega)).mpr b
  refine ⟨h,p,by omega,c,d,e,r,?_⟩
  rintro ⟨s,l,⟨i,f,w⟩,q,t⟩
  exact z ⟨s,l,⟨i,by omega,w⟩,q,t⟩

end AlturaConAtajo
#print axioms AlturaConAtajo.residuo
#print axioms AlturaConAtajo.elegir
#print axioms AlturaConAtajo.escala
#print axioms AlturaConAtajo.separacion
