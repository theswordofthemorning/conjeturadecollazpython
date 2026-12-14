/- Dos aproximaciones suficientemente buenas tienen la misma pendiente.
   Se retiene el menor denominador y el menor error en tiempo. -/
import LocalizarGiro
namespace Camaleonas
open Salidas Copa
variable {n x y h a S U L : ℕ}

theorem determinante_nulo {t k v w B C : ℕ}
    (ht : CercaMultiplo n h t k B) (hv : CercaMultiplo n h v w C)
    (he : v*B+t*C<n) : v*k=t*w := by
  obtain ⟨h1,h2⟩ := ht
  obtain ⟨h3,h4⟩ := hv
  have hl := Nat.mul_le_mul_left v h1.le
  have hu := Nat.mul_le_mul_left v h2.le
  have hl' := Nat.mul_le_mul_left t h3.le
  have hu' := Nat.mul_le_mul_left t h4.le
  simp only [mul_add,←mul_assoc,mul_comm t v] at hl hu hl' hu'
  rcases lt_trichotomy (v*k) (t*w) with h|h|h
  · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    omega
  · exact h
  have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this
  omega

theorem reducir_error {t k v w C : ℕ} (hv : CercaMultiplo n h v w C)
    (he : v*k=t*w) (ht : 0<t) (htv : t≤v) : CercaMultiplo n h t k C := by
  have h1 := Nat.mul_lt_mul_of_pos_left hv.1 ht
  have h2 := Nat.mul_lt_mul_of_pos_left hv.2 ht
  have h3 := Nat.mul_le_mul_right C htv
  simp only [mul_add,←mul_assoc,mul_comm t v,←he] at h1 h2
  constructor
  · apply lt_of_mul_lt_mul_left' (a:=v)
    rw [mul_add,←mul_assoc,←mul_assoc]
    omega
  · apply lt_of_mul_lt_mul_left' (a:=v)
    rw [mul_add,←mul_assoc,←mul_assoc]
    omega

def Retorno (n h S a : ℕ) := ∃ t k, 0<t ∧ t<a ∧ CercaMultiplo n h t k (anchoGiro n (S+1) S)

set_option maxRecDepth 4096 in
theorem localizar (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (hr : Rotacion n x y) (hh : iterar h x=y)
    (he : EscalaGiro L U) (hs : desacuerdos n x y≤S)
    (hS : 0<S) (hsu : S≤U) (ha : 2≤a)
    (hb : 2*S*plazoD (15*(L+1)+(a+1)/2*siguienteAncho (S/2)) (S/a)<2^L)
    (hd : 2*a*(15*(L+1)+(S+2)/2*siguienteAncho (S/2))<2^L) :
    Retorno n h S a := by
  have h1 := radio_escalado he hV hr hc.positivo hc.fuera hs hsu hb
  have h2 : 2*a*radioGiro n (S+1) S<n := by
    apply radio_escalado he hV hr hc.positivo hc.fuera hs hsu
    rw [Nat.div_eq_of_lt (by omega : S<S+1),plazoD]
    exact hd
  rw [radioGiro,Nat.div_eq_of_lt (by omega : S<S+1),plazoD] at h2
  obtain ⟨t,k,ht,hta,htk⟩ := aproximar_giro hR hc.largo hc.positivo hr hh hs ha
  obtain ⟨v,w,hv,hvs,hvw⟩ := retorno_corto hR hc.largo hc.positivo hr hh hs hS
  by_cases hva : v<a
  · exact ⟨v,w,hv,hva,hvw⟩
  have hv' := Nat.mul_le_mul_right (radioGiro n a S) hvs
  have ht' := Nat.mul_le_mul_right (anchoGiro n (S+1) S) hta.le
  rw [mul_assoc] at h1 h2
  have eq := determinante_nulo htk hvw (by omega)
  exact ⟨t,k,ht,hta,reducir_error hvw eq ht (by omega)⟩

#print axioms determinante_nulo
#print axioms reducir_error
#print axioms localizar
end Camaleonas
